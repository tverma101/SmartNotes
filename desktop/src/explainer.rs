//! Desktop transport for online explanations.
//!
//! One worker thread performs the bounded HTTPS call off the UI thread and
//! brings the reply bytes back; core built the request and parses the reply.
//! The API key comes from SMARTNOTES_EXPLAIN_KEY or, on macOS, the login
//! keychain through the Security framework API (generic password, service
//! "SmartNotes explainer") — never through a child process, so the key is
//! never in any process arguments. An environment key is never persisted
//! or removed by a save; it follows whatever provider address is
//! configured. The key is never written to a note file or a backup. The
//! provider address and model sit in a small settings file beside the
//! notes folder, outside it, so a backup of the notes never carries them
//! either.

use smartnotes::app::ExplainerSave;
use smartnotes::explainer::{
    ExplainerReply, ExplainerRequest, ExplainerSettings, ExplainerSink, HttpMethod, Transport,
};
#[cfg(test)]
use smartnotes::explainer::MAX_RESPONSE_BYTES;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::mpsc::sync_channel;
use std::time::{Duration, Instant};
use winit::event_loop::EventLoopProxy;

use crate::Event;

pub(crate) struct Explainer {
    tx: std::sync::mpsc::SyncSender<ExplainerRequest>,
}

impl ExplainerSink for Explainer {
    fn send(&self, request: ExplainerRequest) -> bool {
        self.tx.try_send(request).is_ok()
    }
}

pub(crate) fn start(proxy: EventLoopProxy<Event>, dir: PathBuf) -> Explainer {
    let (tx, rx) = sync_channel::<ExplainerRequest>(1);
    std::thread::spawn(move || {
        let store = platform_store();
        // One client for the worker's life, rebuilt only if the call budget
        // itself changes (core sends one budget, so in practice never).
        // Building an agent per request would throw the connection pool and
        // TLS setup away every time; the retry inside one call may still
        // build a short-lived agent for the time left, which is rare.
        let mut cached: Option<(u64, ureq::Agent)> = None;
        while let Ok(request) = rx.recv() {
            let budget = request.timeout_secs.max(1);
            let agent = match &cached {
                Some((secs, agent)) if *secs == budget => agent.clone(),
                _ => {
                    let agent = agent_for(Duration::from_secs(budget));
                    cached = Some((budget, agent.clone()));
                    agent
                }
            };
            // Core says whether this call may carry the key at all. The
            // store holds one key with no address of its own, so, like
            // Android's keyForUrl, the worker also checks it goes only to
            // the address saved beside it now: a save can land while a
            // request waits for this worker, after core decided.
            let key = if request.with_key && key_belongs(&dir, &request.url) { resolve_key(&*store) } else { None };
            let reply = perform_on(&agent, &request, key.as_deref());
            let _ = proxy.send_event(Event::ExplainDone(request.id, reply));
        }
    });
    Explainer { tx }
}

/// The one client shape every call uses: a global timeout, no redirects
/// (so the key can never be forwarded), and error statuses returned as
/// replies for core to map.
fn agent_for(timeout: Duration) -> ureq::Agent {
    ureq::Agent::new_with_config(
        ureq::Agent::config_builder()
            .timeout_global(Some(timeout))
            .max_redirects(0)
            .http_status_as_error(false)
            .build(),
    )
}

#[cfg(target_os = "macos")]
const SERVICE: &str = "SmartNotes explainer";
const RETRYABLE: &[u16] = &[408, 429, 500, 502, 503, 504];

/// One bounded call, with a single retry on a retryable status inside the
/// request's whole time budget. Redirects are never followed, so the key
/// cannot be forwarded to another host.
#[cfg(test)]
fn perform(request: &ExplainerRequest, key: Option<&str>) -> ExplainerReply {
    let agent = agent_for(Duration::from_secs(request.timeout_secs.max(1)));
    perform_on(&agent, request, key)
}

fn perform_on(agent: &ureq::Agent, request: &ExplainerRequest, key: Option<&str>) -> ExplainerReply {
    let key = key.filter(|key| !key.trim().is_empty());
    if key.is_none() && !request.key_optional {
        return ExplainerReply::failed(Transport::NoKey);
    }
    // A key carrying whitespace or controls (an environment value can)
    // would make an invalid header; fail safe here instead.
    if key.is_some_and(|k| k.chars().any(|c| c.is_whitespace() || c.is_control())) {
        return ExplainerReply::failed(Transport::Offline);
    }
    let max_bytes = request.max_bytes.max(1024);
    let deadline = Instant::now() + Duration::from_secs(request.timeout_secs.max(1));
    let mut attempt = 0;
    loop {
        attempt += 1;
        let remaining = deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return ExplainerReply::failed(Transport::Timeout);
        }
        // The first attempt rides the worker's reused client; a retry gets a
        // client bound to the time actually left, so the whole call stays
        // inside its budget.
        let agent = if attempt == 1 { agent.clone() } else { agent_for(remaining) };
        let result = match request.method {
            HttpMethod::Get => {
                let mut req = agent.get(&request.url).header("Accept", "application/json");
                if let Some(key) = key {
                    req = req.header("Authorization", format!("Bearer {key}"));
                }
                req.call()
            }
            HttpMethod::Post => {
                let mut req = agent
                    .post(&request.url)
                    .header("Content-Type", "application/json")
                    .header("Accept", "application/json");
                if let Some(key) = key {
                    req = req.header("Authorization", format!("Bearer {key}"));
                }
                req.send(request.body.as_str())
            }
        };
        match result {
            Ok(mut response) => {
                let status = response.status().as_u16();
                let retry_after = parse_retry_after(response.headers());
                let mut body = Vec::new();
                let read = response
                    .body_mut()
                    .as_reader()
                    .take((max_bytes + 1) as u64)
                    .read_to_end(&mut body);
                // Any read error is an error, never a partial reply: a
                // body cut off mid-flight (the global timeout included)
                // must not reach core as a complete HTTP answer.
                if let Err(error) = read {
                    let transport = if matches!(error.kind(), std::io::ErrorKind::TimedOut | std::io::ErrorKind::WouldBlock) {
                        Transport::Timeout
                    } else {
                        Transport::Offline
                    };
                    return ExplainerReply::failed(transport);
                }
                let reply = ExplainerReply {
                    status,
                    retry_after,
                    body,
                    transport: Transport::None,
                };
                if attempt < 2 && RETRYABLE.contains(&status) {
                    let delay = retry_after
                        .map(Duration::from_secs)
                        .unwrap_or(Duration::from_millis(500));
                    if Instant::now() + delay < deadline {
                        std::thread::sleep(delay);
                        continue;
                    }
                }
                return reply;
            }
            Err(ureq::Error::Timeout(_)) => return ExplainerReply::failed(Transport::Timeout),
            Err(_) => {
                if attempt < 2 {
                    let delay = Duration::from_millis(500);
                    if Instant::now() + delay < deadline {
                        std::thread::sleep(delay);
                        continue;
                    }
                }
                return ExplainerReply::failed(Transport::Offline);
            }
        }
    }
}

fn parse_retry_after(headers: &ureq::http::HeaderMap) -> Option<u64> {
    headers
        .get("retry-after")?
        .to_str()
        .ok()?
        .trim()
        .parse::<u64>()
        .ok()
        .map(|seconds| seconds.min(2))
}

/// Where a saved key lives. On macOS this is the login keychain through
/// the Security framework API, in-process: no child process ever carries
/// the key in its arguments or environment. Tests use a fake store and
/// never touch the real keychain.
trait KeyStore {
    fn find(&self) -> Option<String>;
    fn store(&self, key: &str) -> bool;
    fn delete(&self) -> bool;
}

#[cfg(target_os = "macos")]
struct FrameworkKeychain {
    service: String,
    account: String,
}

#[cfg(target_os = "macos")]
impl KeyStore for FrameworkKeychain {
    fn find(&self) -> Option<String> {
        use security_framework::passwords::get_generic_password;
        match get_generic_password(&self.service, &self.account) {
            Ok(bytes) => {
                let key = String::from_utf8_lossy(&bytes).trim().to_string();
                (!key.is_empty()).then_some(key)
            }
            Err(_) => None,
        }
    }

    fn store(&self, key: &str) -> bool {
        use security_framework::passwords::set_generic_password;
        if set_generic_password(&self.service, &self.account, key.as_bytes()).is_ok() {
            return true;
        }
        // An existing item may refuse an add; replace it, then set again.
        let _ = self.delete();
        set_generic_password(&self.service, &self.account, key.as_bytes()).is_ok()
    }

    fn delete(&self) -> bool {
        use security_framework::passwords::delete_generic_password;
        let _ = delete_generic_password(&self.service, &self.account);
        // "No such item" is the wanted end state either way.
        self.find().is_none()
    }
}

#[cfg(target_os = "macos")]
fn account() -> String {
    std::env::var("USER").unwrap_or_else(|_| "smartnotes".into())
}

/// No secure store on this system: the environment variable is the way.
#[cfg(not(target_os = "macos"))]
struct NoKeychain;

#[cfg(not(target_os = "macos"))]
impl KeyStore for NoKeychain {
    fn find(&self) -> Option<String> {
        None
    }

    fn store(&self, _key: &str) -> bool {
        false
    }

    fn delete(&self) -> bool {
        true
    }
}

fn platform_store() -> Box<dyn KeyStore + Send> {
    #[cfg(target_os = "macos")]
    {
        Box::new(FrameworkKeychain {
            service: SERVICE.to_string(),
            account: account(),
        })
    }
    #[cfg(not(target_os = "macos"))]
    {
        Box::new(NoKeychain)
    }
}

const ENV_KEY: &str = "SMARTNOTES_EXPLAIN_KEY";

fn env_key() -> Option<String> {
    std::env::var(ENV_KEY).ok()
}

fn env_key_present() -> bool {
    pick_key(env_key(), None).is_some()
}

/// The key for the next call: a non-blank environment value wins, then the
/// stored key. Pure, so the precedence is testable without the environment.
fn pick_key(env: Option<String>, stored: Option<String>) -> Option<String> {
    if let Some(key) = env {
        let key = key.trim().to_string();
        if !key.is_empty() {
            return Some(key);
        }
    }
    stored.filter(|key| !key.trim().is_empty())
}

/// The key for the next call from this toolchain's environment and store.
fn resolve_key(store: &dyn KeyStore) -> Option<String> {
    pick_key(env_key(), store.find())
}

// ---- provider settings, beside the notes folder and outside backups ----

/// What the settings file beside the notes folder may hold: the address
/// and model only. Whether a key is saved is never trusted from this file;
/// it is re-verified against the store on every load. (Files written by
/// older builds carried a `key_saved` flag; serde ignores it now.)
#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
struct FileSettings {
    base_url: String,
    model: String,
}

/// `~/.smartnotes` keeps its settings in `~/.smartnotes-explainer.json`, a
/// sibling of the notes folder rather than part of it.
fn settings_path(dir: &Path) -> PathBuf {
    let name = dir
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "smartnotes".into());
    match dir.parent() {
        Some(parent) => parent.join(format!("{name}-explainer.json")),
        None => dir.join("..").join(format!("{name}-explainer.json")),
    }
}

fn read_file_settings(dir: &Path) -> FileSettings {
    let Ok(text) = std::fs::read_to_string(settings_path(dir)) else {
        return FileSettings::default();
    };
    serde_json::from_str::<FileSettings>(&text).unwrap_or_default()
}

/// Settings for core, with `key_saved` re-verified from the store and the
/// environment flag read fresh. Nothing in the file is trusted for either.
fn settings_from(file: FileSettings, stored_present: bool, env_present: bool) -> ExplainerSettings {
    ExplainerSettings {
        base_url: file.base_url,
        model: file.model,
        key_saved: stored_present,
        key_from_environment: env_present,
    }
}

fn load_settings_with(dir: &Path, store: &dyn KeyStore, env_present: bool) -> ExplainerSettings {
    settings_from(read_file_settings(dir), store.find().is_some(), env_present)
}

pub(crate) fn load_settings(dir: &Path) -> ExplainerSettings {
    load_settings_with(dir, &*platform_store(), env_key_present())
}

/// The same whole-file replace the note store uses: write `path.new`,
/// fsync it, then rename over `path`, so a crash cannot leave half a settings
/// file and a failed write leaves the old one standing.
fn atomic_write(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let fresh = path.with_extension("new");
    let mut file = std::fs::File::create(&fresh)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    drop(file);
    std::fs::rename(fresh, path)?;
    if let Some(dir) = path.parent() {
        let _ = std::fs::File::open(dir).and_then(|d| d.sync_all());
    }
    Ok(())
}

/// Writes the settings file and reports whether it persisted. Callers
/// fold this into the save's answer, so success is only ever reported
/// after the write is durable.
fn store_settings(dir: &Path, settings: &FileSettings) -> bool {
    let Ok(text) = serde_json::to_string(settings) else { return false };
    let path = settings_path(dir);
    if let Some(parent) = path.parent() {
        if std::fs::create_dir_all(parent).is_err() {
            return false;
        }
    }
    atomic_write(&path, text.as_bytes()).is_ok()
}

/// Apply one core save: persist the address and model, and put the key in
/// (or take it out of) the secure store. True only when everything took.
/// Removal touches only the store; an environment key is never removed.
pub(crate) fn apply_save(dir: &Path, save: &ExplainerSave) -> bool {
    apply_save_with(dir, save, &*platform_store())
}

/// Whether `url` is on the saved provider's origin, so the one stored key
/// (which is not tied to an address) may go there.
fn key_belongs(dir: &Path, url: &str) -> bool {
    same_origin(&read_file_settings(dir).base_url, url)
}

fn same_origin(a: &str, b: &str) -> bool {
    let a = smartnotes::explainer::parse_endpoint(a).ok().map(|e| e.origin());
    let b = smartnotes::explainer::parse_endpoint(b).ok().map(|e| e.origin());
    a.is_some() && a == b
}

fn apply_save_with(dir: &Path, save: &ExplainerSave, store: &dyn KeyStore) -> bool {
    let before = read_file_settings(dir);
    let mut settings = before.clone();
    settings.base_url = save.base_url.clone();
    settings.model = save.model.clone();
    // When removing the key or switching away from an existing origin, clear
    // the old key from the secure store BEFORE writing the new URL to disk.
    // That way a crash between the two operations can never leave `new_url`
    // paired with `old_key` (at worst `new_url` starts with no saved key).
    let must_clear_first =
        save.remove_key || (!before.base_url.is_empty() && !same_origin(&before.base_url, &save.base_url));
    if must_clear_first && !store.delete() {
        return false;
    }
    // Persist the address and model before storing any new key: if the write
    // fails, report failure without writing a new key against the old address.
    if !store_settings(dir, &settings) {
        return false;
    }
    let mut key_ok = true;
    if let Some(key) = &save.key {
        key_ok = store.store(key);
    }
    if !key_ok {
        // Put the old address back so a failed key update never leaves the new
        // address standing; if even that fails, clear any stored key.
        if !store_settings(dir, &before) {
            let _ = store.delete();
        }
    }
    key_ok
}

enum SaveJob {
    Save(PathBuf, ExplainerSave, EventLoopProxy<Event>),
    Flush(std::sync::mpsc::SyncSender<()>),
}

static SAVES: std::sync::OnceLock<std::sync::mpsc::Sender<SaveJob>> = std::sync::OnceLock::new();

/// Saves run one at a time, in the order they were asked for, on a single
/// worker: core keeps one pending slot, so unordered saves could leave
/// the older one last on disk and in the store.
pub(crate) fn apply_save_queued(dir: PathBuf, save: ExplainerSave, proxy: EventLoopProxy<Event>) {
    let tx = SAVES.get_or_init(|| {
        let (tx, rx) = std::sync::mpsc::channel::<SaveJob>();
        std::thread::spawn(move || {
            while let Ok(job) = rx.recv() {
                match job {
                    SaveJob::Save(dir, save, proxy) => {
                        let ok = apply_save(&dir, &save);
                        let _ = proxy.send_event(Event::ExplainerSaved(ok));
                    }
                    SaveJob::Flush(done) => {
                        let _ = done.send(());
                    }
                }
            }
        });
        tx
    });
    if tx.send(SaveJob::Save(dir, save, proxy.clone())).is_err() {
        let _ = proxy.send_event(Event::ExplainerSaved(false));
    }
}

/// Waits briefly for any queued explainer save to finish before process exit
/// so closing the window right after Save cannot split a settings/key write.
pub(crate) fn flush_saves() {
    let Some(tx) = SAVES.get() else { return };
    let (done_tx, done_rx) = std::sync::mpsc::sync_channel(0);
    if tx.send(SaveJob::Flush(done_tx)).is_ok() {
        let _ = done_rx.recv_timeout(Duration::from_secs(2));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::net::TcpListener;

    struct Answer {
        status: u16,
        retry_after: Option<&'static str>,
        body: Vec<u8>,
        delay_ms: u64,
    }

    /// A one-shot local HTTP server answering from a script, recording each
    /// request's head and body. Plain HTTP on loopback, no real provider.
    fn serve(answers: Vec<Answer>) -> (String, std::sync::mpsc::Receiver<String>) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for answer in &answers {
                let Ok((mut stream, _)) = listener.accept() else { return };
                let mut buf = Vec::new();
                let mut chunk = [0u8; 4096];
                // Read headers, then the body by Content-Length.
                while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
                    match stream.read(&mut chunk) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => buf.extend_from_slice(&chunk[..n]),
                    }
                }
                let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(buf.len());
                let head = String::from_utf8_lossy(&buf[..head_end]).into_owned();
                let len: usize = head
                    .lines()
                    .find_map(|l| l.to_ascii_lowercase().strip_prefix("content-length:").and_then(|v| v.trim().parse().ok()))
                    .unwrap_or(0);
                while buf.len() < head_end + 4 + len {
                    match stream.read(&mut chunk) {
                        Ok(0) | Err(_) => break,
                        Ok(n) => buf.extend_from_slice(&chunk[..n]),
                    }
                }
                let _ = tx.send(format!("{head}\n---\n{}", String::from_utf8_lossy(&buf[head_end + 4..])));
                if answer.delay_ms > 0 {
                    std::thread::sleep(Duration::from_millis(answer.delay_ms));
                }
                let retry = answer
                    .retry_after
                    .map(|v| format!("Retry-After: {v}\r\n"))
                    .unwrap_or_default();
                let _ = write!(
                    stream,
                    "HTTP/1.1 {} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\n{retry}Connection: close\r\n\r\n",
                    answer.status,
                    answer.body.len()
                );
                let _ = stream.write_all(&answer.body);
                let _ = stream.flush();
            }
        });
        (format!("http://127.0.0.1:{port}"), rx)
    }

    fn request(base: &str, timeout_secs: u64) -> ExplainerRequest {
        ExplainerRequest {
            timeout_secs,
            ..ExplainerRequest::completion(
                7,
                format!("{base}/v1/chat/completions"),
                "{\"model\":\"demo\"}".into(),
                false,
            )
        }
    }

    fn ok_body() -> Vec<u8> {
        br#"{"choices":[{"message":{"content":"Because 2x=8."}}]}"#.to_vec()
    }

    #[test]
    fn a_success_sends_the_bearer_key_and_returns_the_bytes() {
        let (base, seen) = serve(vec![Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 0 }]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, ok_body());
        let got = seen.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(got.contains("POST /v1/chat/completions"), "{got}");
        assert!(got.to_ascii_lowercase().contains("authorization: bearer test-key-123"), "{got}");
    }

    #[test]
    fn a_retryable_status_is_retried_once_within_budget() {
        let (base, _seen) = serve(vec![
            Answer { status: 500, retry_after: None, body: b"bad".to_vec(), delay_ms: 0 },
            Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 0 },
        ]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, ok_body());
    }

    #[test]
    fn rate_limit_honours_bounded_retry_after() {
        let (base, _seen) = serve(vec![
            Answer { status: 429, retry_after: Some("0"), body: b"slow".to_vec(), delay_ms: 0 },
            Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 0 },
        ]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.status, 200);
    }

    #[test]
    fn a_refusal_is_not_retried() {
        let (base, seen) = serve(vec![Answer { status: 401, retry_after: None, body: b"no".to_vec(), delay_ms: 0 }]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.status, 401);
        let _ = seen.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(seen.recv_timeout(Duration::from_millis(300)).is_err(), "no second request");
    }

    #[test]
    fn no_key_never_touches_the_network() {
        let reply = perform(&request("http://127.0.0.1:1", 8), None);
        assert_eq!(reply.transport, Transport::NoKey);
        assert_eq!(reply.status, 0);
    }

    #[test]
    fn keyless_completion_omits_authorization_header() {
        let (base, seen) = serve(vec![Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 0 }]);
        let req = ExplainerRequest::completion(
            8,
            format!("{base}/v1/chat/completions"),
            "{\"model\":\"kilo-auto/free\"}".into(),
            true,
        );
        let reply = perform(&req, None);
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, ok_body());
        let got = seen.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(got.contains("POST /v1/chat/completions"), "{got}");
        assert!(!got.to_ascii_lowercase().contains("authorization:"), "no auth header when keyless: {got}");
    }

    #[test]
    fn catalog_get_sends_no_body_and_honors_catalog_cap() {
        let body = br#"{"data":[{"id":"openrouter/free"},{"id":"demo/model"}]}"#.to_vec();
        let (base, seen) = serve(vec![Answer { status: 200, retry_after: None, body: body.clone(), delay_ms: 0 }]);
        let req = ExplainerRequest::catalog(9, format!("{base}/v1/models"), true);
        let reply = perform(&req, None);
        assert_eq!(reply.status, 200);
        assert_eq!(reply.body, body);
        let got = seen.recv_timeout(Duration::from_secs(5)).unwrap();
        assert!(got.contains("GET /v1/models"), "{got}");
        assert!(!got.to_ascii_lowercase().contains("authorization:"), "{got}");
    }

    #[test]
    fn a_slow_provider_times_out() {
        let (base, _seen) = serve(vec![Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 2500 }]);
        let reply = perform(&request(&base, 1), Some("test-key-123"));
        assert_eq!(reply.transport, Transport::Timeout);
    }

    /// A store that holds a key but refuses to change it, like a locked
    /// keychain.
    struct StuckStore {
        key: Option<String>,
    }

    impl KeyStore for StuckStore {
        fn find(&self) -> Option<String> {
            self.key.clone()
        }
        fn store(&self, _key: &str) -> bool {
            false
        }
        fn delete(&self) -> bool {
            false
        }
    }

    #[test]
    fn a_key_failure_puts_the_old_address_back() {
        let dir = std::env::temp_dir().join(format!("smartnotes-explainer-keyfail-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = settings_path(&dir);
        std::fs::write(&path, r#"{"base_url":"https://old.example.com","model":"old-model"}"#).unwrap();
        let store = StuckStore { key: Some("old-key".into()) };

        // A new key the store refuses: the old key must stay with the old address.
        let save = ExplainerSave {
            base_url: "https://new.example.com".into(),
            model: "new-model".into(),
            key: Some("new-key".into()),
            remove_key: false,
        };
        assert!(!apply_save_with(&dir, &save, &store));
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains("old.example.com") && text.contains("old-model"), "old address restored: {text}");
        assert!(!text.contains("new.example.com"), "the new address never pairs with the old key: {text}");

        // A removal the store refuses is the same: no new address on disk.
        let remove = ExplainerSave { key: None, remove_key: true, ..save.clone() };
        assert!(!apply_save_with(&dir, &remove, &store));
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains("old.example.com"), "old address restored: {text}");

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// An in-memory stand-in: these tests never touch the real keychain.
    struct FakeStore {
        key: std::sync::Mutex<Option<String>>,
    }

    impl KeyStore for FakeStore {
        fn find(&self) -> Option<String> {
            self.key.lock().unwrap().clone()
        }
        fn store(&self, key: &str) -> bool {
            *self.key.lock().unwrap() = Some(key.to_string());
            true
        }
        fn delete(&self) -> bool {
            *self.key.lock().unwrap() = None;
            true
        }
    }

    #[test]
    fn environment_key_wins_over_the_saved_one() {
        let stored = || Some("saved-key".to_string());
        assert_eq!(pick_key(Some("env-key".into()), stored()).as_deref(), Some("env-key"));
        assert_eq!(pick_key(Some("  ".into()), stored()).as_deref(), Some("saved-key"));
        assert_eq!(pick_key(None, stored()).as_deref(), Some("saved-key"));
        assert_eq!(pick_key(Some("env-key".into()), None).as_deref(), Some("env-key"));
        assert_eq!(pick_key(None, None), None);
        assert_eq!(pick_key(Some(" ".into()), Some(" ".into())), None);
        // Trimming matches what a saved key means.
        assert_eq!(pick_key(Some(" env-key ".into()), None).as_deref(), Some("env-key"));
    }

    #[test]
    fn a_save_round_trips_through_the_store_and_never_the_file() {
        let dir = std::env::temp_dir().join(format!("smartnotes-explainer-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let store = FakeStore { key: std::sync::Mutex::new(None) };

        // A hand-edited flag file must not invent a saved key.
        let path = settings_path(&dir);
        std::fs::write(&path, r#"{"base_url":"https://api.example.com","model":"demo-model","key_saved":true}"#).unwrap();
        let loaded = load_settings_with(&dir, &store, false);
        assert!(!loaded.key_saved, "key_saved is re-verified, not trusted");
        assert!(!loaded.key_from_environment);

        let save = ExplainerSave {
            base_url: "https://api.example.com".into(),
            model: "demo-model".into(),
            key: Some("test-key-123".into()),
            remove_key: false,
        };
        assert!(apply_save_with(&dir, &save, &store));
        assert_eq!(store.find().as_deref(), Some("test-key-123"));
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains("api.example.com"));
        assert!(!text.contains("test-key-123"), "the key never lands in the settings file: {text}");
        assert!(!text.contains("key_saved"), "no trusted flag is written: {text}");

        let loaded = load_settings_with(&dir, &store, true);
        assert!(loaded.key_saved);
        assert!(loaded.key_from_environment);

        // Removal takes the saved key out; the environment flag is untouched.
        let remove = ExplainerSave { key: None, remove_key: true, ..save.clone() };
        assert!(apply_save_with(&dir, &remove, &store));
        assert_eq!(store.find(), None);
        let loaded = load_settings_with(&dir, &store, true);
        assert!(!loaded.key_saved);
        assert!(loaded.key_from_environment, "an environment key is never removed by a save");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn an_oversize_reply_is_capped() {
        let big = vec![b'x'; MAX_RESPONSE_BYTES + 4096];
        let (base, _seen) = serve(vec![Answer { status: 200, retry_after: None, body: big, delay_ms: 0 }]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.body.len(), MAX_RESPONSE_BYTES + 1);
    }

    /// Reads one request head and body off a mock socket.
    fn read_request(stream: &mut std::net::TcpStream) {
        let mut buf = Vec::new();
        let mut chunk = [0u8; 4096];
        while !buf.windows(4).any(|w| w == b"\r\n\r\n") {
            match stream.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
            }
        }
        let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(buf.len());
        let head = String::from_utf8_lossy(&buf[..head_end]).into_owned();
        let len: usize = head
            .lines()
            .find_map(|l| l.to_ascii_lowercase().strip_prefix("content-length:").and_then(|v| v.trim().parse().ok()))
            .unwrap_or(0);
        while buf.len() < head_end + 4 + len {
            match stream.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(n) => buf.extend_from_slice(&chunk[..n]),
            }
        }
    }

    /// A server that promises a huge body, sends a valid prefix, then
    /// either stalls or trickles one byte at a time.
    fn serve_partial(trickle: bool) -> String {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = listener.local_addr().unwrap().port();
        std::thread::spawn(move || {
            let Ok((mut stream, _)) = listener.accept() else { return };
            read_request(&mut stream);
            let _ = write!(
                stream,
                "HTTP/1.1 200 X\r\nContent-Type: application/json\r\nContent-Length: 100000\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.write_all(b"{\"choices\":[{\"message\":{");
            let _ = stream.flush();
            if trickle {
                for _ in 0..60 {
                    std::thread::sleep(Duration::from_millis(50));
                    if stream.write_all(b"x").is_err() {
                        break;
                    }
                    let _ = stream.flush();
                }
            } else {
                std::thread::sleep(Duration::from_millis(2500));
            }
        });
        format!("http://127.0.0.1:{port}")
    }

    #[test]
    fn a_body_cut_off_mid_flight_is_an_error_not_a_partial_reply() {
        let base = serve_partial(false);
        let reply = perform(&request(&base, 1), Some("test-key-123"));
        assert_eq!(reply.status, 0);
        assert!(reply.body.is_empty(), "no partial body is handed back");
        assert_ne!(reply.transport, Transport::None, "a stalled body is a failure");
    }

    #[test]
    fn a_trickling_body_stops_at_the_deadline_and_is_an_error() {
        let base = serve_partial(true);
        let started = Instant::now();
        let reply = perform(&request(&base, 1), Some("test-key-123"));
        assert!(started.elapsed() < Duration::from_millis(2500), "the global budget covers the body read: {:?}", started.elapsed());
        assert_eq!(reply.status, 0);
        assert!(reply.body.is_empty(), "no trickled partial body is handed back");
        assert_ne!(reply.transport, Transport::None);
    }

    #[test]
    fn a_redirect_is_surfaced_and_never_followed() {
        let second = TcpListener::bind("127.0.0.1:0").unwrap();
        let second_port = second.local_addr().unwrap().port();
        let (hit_tx, hit_rx) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            if let Ok((mut stream, _)) = second.accept() {
                read_request(&mut stream);
                let _ = hit_tx.send(());
            }
        });
        let first = TcpListener::bind("127.0.0.1:0").unwrap();
        let first_port = first.local_addr().unwrap().port();
        std::thread::spawn(move || {
            let Ok((mut stream, _)) = first.accept() else { return };
            read_request(&mut stream);
            let _ = write!(
                stream,
                "HTTP/1.1 302 X\r\nLocation: http://127.0.0.1:{second_port}/v1/chat/completions\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
            );
            let _ = stream.flush();
        });
        let reply = perform(&request(&format!("http://127.0.0.1:{first_port}"), 8), Some("test-key-123"));
        assert_eq!(reply.status, 302);
        assert_eq!(reply.transport, Transport::None);
        assert!(hit_rx.recv_timeout(Duration::from_millis(300)).is_err(), "the redirect target is never contacted, so the key cannot be forwarded");
    }

    #[test]
    fn a_key_with_a_newline_fails_safe() {
        let reply = perform(&request("http://127.0.0.1:1", 1), Some("bad\nkey"));
        assert_eq!(reply.transport, Transport::Offline);
        assert_eq!(reply.status, 0);
    }

    #[test]
    fn a_settings_write_failure_reports_false_and_keeps_the_old_key() {
        let base = std::env::temp_dir().join(format!("smartnotes-explainer-writefail-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        // A regular file where the settings folder must go: every write
        // under it fails, like a full or read-only disk.
        let blocker = base.join("blocker");
        std::fs::write(&blocker, b"not a directory").unwrap();
        let dir = blocker.join("notes");
        let store = FakeStore { key: std::sync::Mutex::new(Some("old-key".into())) };
        let save = ExplainerSave {
            base_url: "https://api.example.com".into(),
            model: "demo-model".into(),
            key: Some("new-key".into()),
            remove_key: false,
        };
        assert!(!apply_save_with(&dir, &save, &store), "success is reported only once the settings persisted");
        assert_eq!(store.find().as_deref(), Some("old-key"), "the old key pairing still stands");

        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn origin_change_deletes_old_key_before_writing_new_address() {
        struct OrderingStore {
            path: PathBuf,
            key: std::sync::Mutex<Option<String>>,
            saw_old_url_on_delete: std::sync::atomic::AtomicBool,
        }
        impl KeyStore for OrderingStore {
            fn find(&self) -> Option<String> {
                self.key.lock().unwrap().clone()
            }
            fn store(&self, key: &str) -> bool {
                *self.key.lock().unwrap() = Some(key.to_string());
                true
            }
            fn delete(&self) -> bool {
                let text = std::fs::read_to_string(&self.path).unwrap_or_default();
                if text.contains("old.example.com") && !text.contains("new.example.com") {
                    self.saw_old_url_on_delete.store(true, std::sync::atomic::Ordering::SeqCst);
                }
                *self.key.lock().unwrap() = None;
                true
            }
        }

        let dir = std::env::temp_dir().join(format!("smartnotes-explainer-order-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let path = settings_path(&dir);
        std::fs::write(&path, r#"{"base_url":"https://old.example.com","model":"old-model"}"#).unwrap();

        let store = OrderingStore {
            path: path.clone(),
            key: std::sync::Mutex::new(Some("old-key".into())),
            saw_old_url_on_delete: std::sync::atomic::AtomicBool::new(false),
        };
        let save = ExplainerSave {
            base_url: "https://new.example.com".into(),
            model: "new-model".into(),
            key: Some("new-key".into()),
            remove_key: true,
        };
        assert!(apply_save_with(&dir, &save, &store));
        assert!(
            store.saw_old_url_on_delete.load(std::sync::atomic::Ordering::SeqCst),
            "old key must be deleted while old URL is still on disk so a crash cannot pair old key with new URL"
        );
        assert_eq!(store.find().as_deref(), Some("new-key"));
        assert!(std::fs::read_to_string(&path).unwrap().contains("new.example.com"));
        let _ = std::fs::remove_dir_all(&dir);
    }
}

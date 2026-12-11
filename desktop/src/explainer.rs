//! Desktop transport for online explanations.
//!
//! One worker thread performs the bounded HTTPS call off the UI thread and
//! brings the reply bytes back; core built the request and parses the reply.
//! The API key comes from SMARTNOTES_EXPLAIN_KEY or, on macOS, the login
//! keychain (generic password, service "SmartNotes explainer"). It is never
//! written to a note file or a backup. The provider address and model sit in
//! a small settings file beside the notes folder, outside it, so a backup of
//! the notes never carries them either.

use smartnotes::app::ExplainerSave;
use smartnotes::explainer::{
    ExplainerReply, ExplainerRequest, ExplainerSettings, ExplainerSink, Transport,
    MAX_RESPONSE_BYTES,
};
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

pub(crate) fn start(proxy: EventLoopProxy<Event>) -> Explainer {
    let (tx, rx) = sync_channel::<ExplainerRequest>(1);
    std::thread::spawn(move || {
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
            let reply = perform_on(&agent, &request, resolve_key().as_deref());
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
    let Some(key) = key.filter(|key| !key.trim().is_empty()) else {
        return ExplainerReply::failed(Transport::NoKey);
    };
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
        let result = agent
            .post(&request.url)
            .header("Authorization", format!("Bearer {key}"))
            .header("Content-Type", "application/json")
            .send(request.body.as_str());
        match result {
            Ok(mut response) => {
                let status = response.status().as_u16();
                let retry_after = parse_retry_after(response.headers());
                let mut body = Vec::new();
                let read = response
                    .body_mut()
                    .as_reader()
                    .take((MAX_RESPONSE_BYTES + 1) as u64)
                    .read_to_end(&mut body);
                if read.is_err() && body.is_empty() {
                    return ExplainerReply::failed(Transport::Offline);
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

/// The key for the next call: the environment wins, then the macOS keychain.
fn resolve_key() -> Option<String> {
    if let Ok(key) = std::env::var("SMARTNOTES_EXPLAIN_KEY") {
        let key = key.trim();
        if !key.is_empty() {
            return Some(key.to_string());
        }
    }
    keychain_find()
}

#[cfg(target_os = "macos")]
fn account() -> String {
    std::env::var("USER").unwrap_or_else(|_| "smartnotes".into())
}

#[cfg(target_os = "macos")]
fn keychain_find() -> Option<String> {
    let out = std::process::Command::new("/usr/bin/security")
        .args(["find-generic-password", "-a", &account(), "-s", SERVICE, "-w"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let key = String::from_utf8_lossy(&out.stdout).trim().to_string();
    (!key.is_empty()).then_some(key)
}

#[cfg(not(target_os = "macos"))]
fn keychain_find() -> Option<String> {
    None
}

#[cfg(target_os = "macos")]
fn store_key(key: &str) -> bool {
    std::process::Command::new("/usr/bin/security")
        .args(["add-generic-password", "-U", "-a", &account(), "-s", SERVICE, "-w", key])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

#[cfg(not(target_os = "macos"))]
fn store_key(_key: &str) -> bool {
    // No secure store on this system: the environment variable is the way.
    false
}

#[cfg(target_os = "macos")]
fn delete_key() -> bool {
    let status = std::process::Command::new("/usr/bin/security")
        .args(["delete-generic-password", "-a", &account(), "-s", SERVICE])
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status();
    // Exit 44 means there was no such item, which is the wanted end state.
    matches!(status, Ok(s) if s.success() || s.code() == Some(44))
}

#[cfg(not(target_os = "macos"))]
fn delete_key() -> bool {
    true
}

// ---- provider settings, beside the notes folder and outside backups ----

#[derive(serde::Serialize, serde::Deserialize, Default)]
struct FileSettings {
    base_url: String,
    model: String,
    key_saved: bool,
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

pub(crate) fn load_settings(dir: &Path) -> ExplainerSettings {
    let Ok(text) = std::fs::read_to_string(settings_path(dir)) else {
        return ExplainerSettings::default();
    };
    let Ok(file) = serde_json::from_str::<FileSettings>(&text) else {
        return ExplainerSettings::default();
    };
    ExplainerSettings {
        base_url: file.base_url,
        model: file.model,
        key_saved: file.key_saved,
    }
}

fn store_settings(dir: &Path, settings: &ExplainerSettings) {
    let file = FileSettings {
        base_url: settings.base_url.clone(),
        model: settings.model.clone(),
        key_saved: settings.key_saved,
    };
    if let Ok(text) = serde_json::to_string(&file) {
        let path = settings_path(dir);
        if let Some(parent) = path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let _ = std::fs::write(path, text);
    }
}

/// Apply one core save: persist the address and model, and put the key in
/// (or take it out of) the secure store. True only when everything took.
pub(crate) fn apply_save(dir: &Path, save: &ExplainerSave) -> bool {
    let mut settings = load_settings(dir);
    settings.base_url = save.base_url.clone();
    settings.model = save.model.clone();
    let mut ok = true;
    if save.remove_key {
        ok = delete_key();
        if ok {
            settings.key_saved = false;
        }
    }
    if let Some(key) = &save.key {
        let stored = store_key(key);
        ok = stored && ok;
        settings.key_saved = stored;
    }
    store_settings(dir, &settings);
    ok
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
            id: 7,
            url: format!("{base}/v1/chat/completions"),
            body: "{\"model\":\"demo\"}".into(),
            timeout_secs,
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
    fn a_slow_provider_times_out() {
        let (base, _seen) = serve(vec![Answer { status: 200, retry_after: None, body: ok_body(), delay_ms: 2500 }]);
        let reply = perform(&request(&base, 1), Some("test-key-123"));
        assert_eq!(reply.transport, Transport::Timeout);
    }

    #[test]
    fn an_oversize_reply_is_capped() {
        let big = vec![b'x'; MAX_RESPONSE_BYTES + 4096];
        let (base, _seen) = serve(vec![Answer { status: 200, retry_after: None, body: big, delay_ms: 0 }]);
        let reply = perform(&request(&base, 8), Some("test-key-123"));
        assert_eq!(reply.body.len(), MAX_RESPONSE_BYTES + 1);
    }
}

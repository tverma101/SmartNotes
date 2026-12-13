//! Optional online explanations of a step the exact checker has already
//! proved wrong.
//!
//! Everything here is decoration. The checker owns every verdict, recognition
//! and checking never call this module's transport, and no reply can set or
//! change a line state. Core builds the request from checker output only and
//! parses the reply; the shell performs the HTTPS call with the key it keeps
//! in its own secure store, so the key never enters notes, exports or this
//! module's settings.

use crate::math::Counterexample;

/// Whole-call budget handed to the shell, in seconds.
pub const TIMEOUT_SECS: u64 = 8;
/// Slack past that budget before core gives up on a flight the shell never
/// answered, in seconds. The shell's own deadline is the budget; this only
/// covers a shell thread that died without replying.
pub const EXPIRY_SLACK_SECS: f64 = 2.0;
/// Largest reply body the shell may hand back, in bytes.
pub const MAX_RESPONSE_BYTES: usize = 256 * 1024;
/// Longest explanation text shown, in characters.
pub const MAX_COMPLETION_CHARS: usize = 2000;
/// Per-field cap for one transcript or witness line, in characters.
pub const MAX_LINE_CHARS: usize = 512;
/// Largest request body core will build, in bytes.
pub const MAX_REQUEST_BYTES: usize = 8192;
/// Longest base URL, model name or key core will accept.
pub const MAX_SETTING_CHARS: usize = 512;
const MAX_CACHE: usize = 32;
const SYSTEM_PROMPT: &str = "You explain one already-proved mathematical mistake to a student. \
The checker has proved the step wrong with the exact witness given; never dispute the verdict. \
Reply with one short sentence, in plain words, saying why the step does not follow. \
Do not solve the whole question and do not invent numbers.";

/// A provider with a free tier, offered on the AI page so the writer does
/// not have to look up an address and model. Picking one only fills the
/// address and model fields; the writer still brings their own free key
/// from the provider and saves, and the consent card still names the host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Preset {
    pub name: &'static str,
    pub base_url: &'static str,
    pub model: &'static str,
}

/// Free-tier presets, Kilo first. Router models (`.../free`) are used
/// where the provider has one, because individual free models come and go.
pub const FREE_PRESETS: [Preset; 4] = [
    Preset { name: "Kilo", base_url: "https://api.kilo.ai/api/gateway", model: "kilo-auto/free" },
    Preset { name: "OpenRouter", base_url: "https://openrouter.ai/api/v1", model: "openrouter/free" },
    Preset {
        name: "Gemini",
        base_url: "https://generativelanguage.googleapis.com/v1beta/openai",
        model: "gemini-flash-latest",
    },
    Preset { name: "Groq", base_url: "https://api.groq.com/openai/v1", model: "openai/gpt-oss-20b" },
];

/// Provider settings as core may know them: where to send, which model, and
/// whether the shell holds a key. The key itself is never stored here.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ExplainerSettings {
    pub base_url: String,
    pub model: String,
    pub key_saved: bool,
    /// The shell found its key in the environment instead of its store.
    /// Such a key is never persisted or removed by a settings save; it
    /// follows whatever provider address is configured.
    pub key_from_environment: bool,
}

impl ExplainerSettings {
    pub fn configured(&self) -> bool {
        !self.base_url.trim().is_empty() && !self.model.trim().is_empty()
    }

    /// Whether any key may be used: one saved in the shell's store, or one
    /// the shell takes from the environment.
    pub fn has_key(&self) -> bool {
        self.key_saved || self.key_from_environment
    }

    /// The endpoint origin, when the saved address still validates.
    pub fn origin(&self) -> Option<String> {
        parse_endpoint(&self.base_url).ok().map(|e| e.origin())
    }
}

/// One validated provider address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Endpoint {
    scheme: String,
    host: String,
    port: Option<u16>,
    prefix: String,
}

impl Endpoint {
    /// `scheme://host[:port]`, the identity a saved key is bound to.
    pub fn origin(&self) -> String {
        let host = if self.host.contains(':') {
            format!("[{}]", self.host)
        } else {
            self.host.clone()
        };
        match self.port {
            Some(port) => format!("{}://{}:{}", self.scheme, host, port),
            None => format!("{}://{}", self.scheme, host),
        }
    }

    /// Human label for consent text, such as `api.example.com:8443`.
    pub fn host_label(&self) -> String {
        let host = if self.host.contains(':') {
            format!("[{}]", self.host)
        } else {
            self.host.clone()
        };
        match self.port {
            Some(port) => format!("{host}:{port}"),
            None => host,
        }
    }

    /// The OpenAI-compatible completions URL for this base address.
    ///
    /// A bare host gets the usual `/v1`. Any other path is a base URL in
    /// the OpenAI client sense and only gains `/chat/completions`, so
    /// gateways whose base is not `/v1` (such as `/api/gateway` or
    /// `/v1beta/openai`) are reached at the right place. A full
    /// completions URL is used as given.
    pub fn completions_url(&self) -> String {
        if self.prefix.ends_with("/chat/completions") {
            format!("{}{}", self.origin(), self.prefix)
        } else if self.prefix.is_empty() {
            format!("{}/v1/chat/completions", self.origin())
        } else {
            format!("{}{}/chat/completions", self.origin(), self.prefix)
        }
    }
}

fn loopback_host(host: &str) -> bool {
    matches!(host, "127.0.0.1" | "::1" | "localhost")
}

/// Validate a user-entered provider base URL.
///
/// HTTPS is allowed anywhere; plain HTTP only to a loopback host, so a local
/// proxy or `adb reverse` works. Credentials, fragments, queries and every
/// other scheme are refused. The error is a short sentence for the settings
/// page.
pub fn parse_endpoint(raw: &str) -> Result<Endpoint, String> {
    let raw = raw.trim();
    if raw.is_empty() {
        return Err("Enter the provider address.".into());
    }
    if raw.chars().count() > MAX_SETTING_CHARS {
        return Err("That address is too long.".into());
    }
    if raw.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err("The address has a space in it.".into());
    }
    if raw.contains('#') {
        return Err("Remove the # part from the address.".into());
    }
    if raw.contains('\\') {
        return Err("That address is not valid.".into());
    }
    let Some((scheme, rest)) = raw.split_once("://") else {
        return Err("Start the address with https://".into());
    };
    let scheme = scheme.to_ascii_lowercase();
    if scheme != "https" && scheme != "http" {
        return Err("Use an https address.".into());
    }
    let (authority, path) = match rest.find('/') {
        Some(i) => (&rest[..i], &rest[i..]),
        None => (rest, ""),
    };
    if authority.is_empty() {
        return Err("That address has no host.".into());
    }
    if authority.contains('@') {
        return Err("Remove the login part from the address.".into());
    }
    if path.contains('?') {
        return Err("Remove the ? part from the address.".into());
    }
    let (host, port) = split_host_port(authority)?;
    if scheme == "http" && !loopback_host(&host) {
        return Err("Use https, except on this device.".into());
    }
    let prefix = path.trim_end_matches('/').to_string();
    if !prefix
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || matches!(c, '/' | '.' | '_' | '-' | '~'))
    {
        return Err("That address path is not valid.".into());
    }
    Ok(Endpoint {
        scheme,
        host,
        port,
        prefix,
    })
}

fn split_host_port(authority: &str) -> Result<(String, Option<u16>), String> {
    let bad = || "That address is not valid.".to_string();
    let (host_raw, port_raw) = if let Some(inner) = authority.strip_prefix('[') {
        let Some((addr, after)) = inner.split_once(']') else {
            return Err(bad());
        };
        let port = match after.strip_prefix(':') {
            Some(p) => Some(parse_port(p)?),
            None if after.is_empty() => None,
            None => return Err(bad()),
        };
        (addr.to_string(), port)
    } else {
        match authority.rsplit_once(':') {
            Some((h, p)) if !h.contains(':') => (h.to_string(), Some(parse_port(p)?)),
            Some(_) => return Err(bad()),
            None => (authority.to_string(), None),
        }
    };
    if host_raw.is_empty() || host_raw.contains('%') {
        return Err(bad());
    }
    let host = host_raw.to_ascii_lowercase();
    let valid = if host.contains(':') {
        // IPv6 inside brackets: hex digits, colons and dots only.
        host.chars()
            .all(|c| c.is_ascii_hexdigit() || matches!(c, ':' | '.' | '%'))
            && host.contains(':')
    } else {
        host.chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-'))
            && !host.starts_with(['.', '-'])
            && !host.ends_with(['.', '-'])
            && !host.contains("..")
    };
    if !valid {
        return Err(bad());
    }
    Ok((host, port_raw))
}

fn parse_port(raw: &str) -> Result<u16, String> {
    match raw.parse::<u16>() {
        Ok(port) if port > 0 => Ok(port),
        _ => Err("That port is not valid.".into()),
    }
}

/// Validate a model name for the request.
pub fn validate_model(raw: &str) -> Result<String, String> {
    let model = raw.trim();
    if model.is_empty() {
        return Err("Enter a model name.".into());
    }
    if model.chars().count() > 128 {
        return Err("That model name is too long.".into());
    }
    if model.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err("The model name has a space in it.".into());
    }
    Ok(model.to_string())
}

/// Validate a freshly typed API key before it goes to the shell's store.
pub fn validate_key(raw: &str) -> Result<String, String> {
    let key = raw.trim();
    if key.is_empty() {
        return Err("Enter the API key, or leave the field empty to keep the saved one.".into());
    }
    if key.chars().count() > MAX_SETTING_CHARS {
        return Err("That key is too long.".into());
    }
    if key.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return Err("The key has a space in it.".into());
    }
    Ok(key.to_string())
}

/// Which checker lane proved the step wrong, as one short word.
pub fn lane_of(counterexample: &Counterexample) -> &'static str {
    if counterexample.limit_pair().is_some() {
        "limit"
    } else if matches!(
        counterexample.integral_evidence(),
        Some(crate::math::IntegralEvidence::Coord(_))
    ) {
        "coordinate geometry"
    } else if counterexample.integral_evidence().is_some() {
        "integral"
    } else if counterexample.series_evidence().is_some() {
        "series"
    } else if counterexample.application_evidence().is_some() {
        "application"
    } else if counterexample.derivative_evidence().is_some() {
        "derivative"
    } else if counterexample.trig_evidence().is_some() {
        "trigonometric"
    } else if counterexample.unit_evidence().is_some() {
        "units"
    } else if counterexample.is_identity() {
        "identity"
    } else {
        "equation"
    }
}

/// The exact checker output one explanation may be built from. Nothing else
/// about the note is ever included: no ink, images, names or ids.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainContext {
    /// The last checked step before this one, when there is one.
    pub previous: Option<String>,
    /// The proven-wrong step's transcript.
    pub current: String,
    /// The checker's exact witness text for the step.
    pub witness: String,
    /// The lane that proved it wrong.
    pub lane: &'static str,
}

fn cap_line(text: &str) -> String {
    let flat: String = text
        .chars()
        .map(|c| if c.is_whitespace() { ' ' } else { c })
        .collect();
    let flat = flat.trim();
    flat.chars().take(MAX_LINE_CHARS).collect()
}

/// The user message exactly as it will be sent. Consent shows this verbatim.
pub fn user_message(ctx: &ExplainContext) -> String {
    let mut out = String::new();
    if let Some(previous) = &ctx.previous {
        let previous = cap_line(previous);
        if !previous.is_empty() {
            out.push_str(&format!("Previous step (already checked): {previous}\n"));
        }
    }
    out.push_str(&format!("This step: {}\n", cap_line(&ctx.current)));
    out.push_str(&format!("Exact witness: {}\n", cap_line(&ctx.witness)));
    out.push_str(&format!("Kind: {}\n", ctx.lane));
    out.push_str("Why does this step not follow? Explain in one short sentence.");
    out
}

/// A built request plus the preview consent must show.
#[derive(Clone, Debug)]
pub struct BuiltRequest {
    pub url: String,
    pub body: String,
    pub preview: String,
}

/// Build the chat-completions request body from settings and checker output.
pub fn build(settings: &ExplainerSettings, ctx: &ExplainContext) -> Result<BuiltRequest, String> {
    let endpoint = parse_endpoint(&settings.base_url)?;
    let model = validate_model(&settings.model)?;
    let preview = user_message(ctx);
    let body = serde_json::json!({
        "model": model,
        "messages": [
            { "role": "system", "content": SYSTEM_PROMPT },
            { "role": "user", "content": preview },
        ],
        "temperature": 0,
        "max_tokens": 320,
        "stream": false,
    })
    .to_string();
    if body.len() > MAX_REQUEST_BYTES {
        return Err("This step is too long to send.".into());
    }
    Ok(BuiltRequest {
        url: endpoint.completions_url(),
        body,
        preview: user_message(ctx),
    })
}

/// The full normalized destination for these settings: scheme, host, port
/// and path, with the completions suffix applied. An address that does not
/// validate falls back to its trimmed text so distinct strings stay
/// distinct. Changing only the path is a settings change.
fn endpoint_url(settings: &ExplainerSettings) -> String {
    parse_endpoint(&settings.base_url)
        .map(|e| e.completions_url())
        .unwrap_or_else(|_| settings.base_url.trim().to_string())
}

fn mix_hash(hash: &mut u64, text: &str) {
    for b in text.bytes() {
        *hash ^= b as u64;
        *hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    *hash ^= 0xff;
    *hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
}

/// Stable hash of everything a reply depends on: the full destination,
/// model and the checker context. A changed note, line, transcript or
/// settings value (including only the URL path) gives a different hash,
/// which is how late replies are recognised as stale.
pub fn fingerprint(settings: &ExplainerSettings, ctx: &ExplainContext) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    mix_hash(&mut hash, &endpoint_url(settings));
    mix_hash(&mut hash, settings.model.trim());
    mix_hash(&mut hash, ctx.previous.as_deref().unwrap_or(""));
    mix_hash(&mut hash, &ctx.current);
    mix_hash(&mut hash, &ctx.witness);
    mix_hash(&mut hash, ctx.lane);
    hash
}

/// The cache key for one explanation: everything that was sent — the
/// previous and current steps, the checker's verdict evidence, the lane,
/// the checker version that produced that evidence, the model and the
/// full destination. Asking again about the same proved step therefore
/// costs no call, while a checker change (new version), a changed step
/// or verdict, a changed context, or a different provider misses cleanly.
pub fn cache_key(settings: &ExplainerSettings, ctx: &ExplainContext) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    mix_hash(&mut hash, ctx.previous.as_deref().unwrap_or(""));
    mix_hash(&mut hash, &ctx.current);
    mix_hash(&mut hash, &ctx.witness);
    mix_hash(&mut hash, ctx.lane);
    mix_hash(&mut hash, &crate::reader::CHECKER_VERSION.to_string());
    mix_hash(&mut hash, &endpoint_url(settings));
    mix_hash(&mut hash, settings.model.trim());
    hash
}

/// One bounded call for the shell to perform. It carries no key: the shell
/// adds its stored key itself and never forwards it across a redirect.
#[derive(Clone, Debug)]
pub struct ExplainerRequest {
    pub id: u64,
    pub url: String,
    pub body: String,
    pub timeout_secs: u64,
}

/// The shell side of the transport, like the reader's batch sink. `send`
/// returns false when the request could not be taken at all.
pub trait ExplainerSink {
    fn send(&self, request: ExplainerRequest) -> bool;
}

/// How a call failed before any HTTP reply existed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transport {
    None,
    /// The shell holds no key for the configured provider.
    NoKey,
    Offline,
    Timeout,
}

/// What the shell brings back: a status, an optional bounded Retry-After in
/// seconds, the reply bytes (capped by the shell), or a transport failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplainerReply {
    pub status: u16,
    pub retry_after: Option<u64>,
    pub body: Vec<u8>,
    pub transport: Transport,
}

impl ExplainerReply {
    pub fn failed(transport: Transport) -> Self {
        ExplainerReply {
            status: 0,
            retry_after: None,
            body: Vec::new(),
            transport,
        }
    }
}

/// Why no explanation can be shown. Every case leaves local feedback and
/// every verdict exactly as they were.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExplainerError {
    NotSetUp,
    NoKey,
    Offline,
    Timeout,
    Unauthorized,
    RateLimited,
    Server,
    Http(u16),
    Malformed,
    Oversize,
}

impl ExplainerError {
    pub fn message(&self) -> String {
        match self {
            ExplainerError::NotSetUp => {
                "Set up online explanations in AI settings first.".to_string()
            }
            ExplainerError::NoKey => "No API key is saved for this provider.".to_string(),
            ExplainerError::Offline => {
                "Couldn't reach the explainer. Your work is unchanged.".into()
            }
            ExplainerError::Timeout => {
                "The explainer timed out. Your work is unchanged.".into()
            }
            ExplainerError::Unauthorized => "The explainer refused the API key.".into(),
            ExplainerError::RateLimited => "The explainer is rate limiting. Try again later.".into(),
            ExplainerError::Server => "The explainer failed. Try again later.".into(),
            ExplainerError::Http(status) => format!("The explainer returned HTTP {status}."),
            ExplainerError::Malformed => "The explainer sent a reply that could not be read.".into(),
            ExplainerError::Oversize => "The explainer reply was too large to show.".into(),
        }
    }
}

/// Parse a shell reply into display text, or the short failure to show.
pub fn parse_reply(reply: &ExplainerReply) -> Result<String, ExplainerError> {
    match reply.transport {
        Transport::NoKey => return Err(ExplainerError::NoKey),
        Transport::Timeout => return Err(ExplainerError::Timeout),
        Transport::Offline => return Err(ExplainerError::Offline),
        Transport::None => {}
    }
    if reply.body.len() > MAX_RESPONSE_BYTES {
        return Err(ExplainerError::Oversize);
    }
    match reply.status {
        200..=299 => {}
        401 | 403 => return Err(ExplainerError::Unauthorized),
        408 => return Err(ExplainerError::Server),
        429 => return Err(ExplainerError::RateLimited),
        500..=599 => return Err(ExplainerError::Server),
        other => return Err(ExplainerError::Http(other)),
    }
    let Ok(value) = serde_json::from_slice::<serde_json::Value>(&reply.body) else {
        return Err(ExplainerError::Malformed);
    };
    let Some(content) = completion_text(&value) else {
        return Err(ExplainerError::Malformed);
    };
    // Reasoning models may prepend hidden thinking ending in </think>;
    // only the text after the last close tag is the answer.
    let after_think = content.rsplit("</think>").next().unwrap_or("");
    // Defence in depth before drawing: drop C0 and C1 controls (newline
    // stays), the bidi marks, overrides and isolates, zero-width and tag
    // characters, so remote text cannot steer glyph order, hide content or
    // smuggle terminal-style escapes. Line and paragraph separators become
    // newlines.
    let cleaned = strip_controls(after_think);
    let text = cleaned.trim();
    if text.is_empty() {
        return Err(ExplainerError::Malformed);
    }
    Ok(text.chars().take(MAX_COMPLETION_CHARS).collect())
}

/// Remove C0 and C1 controls except newline, plus every character that
/// can steer glyph order or hide text: the bidi marks U+200E, U+200F and
/// U+061C, the overrides U+202A-U+202E, the isolates U+2066-U+2069, the
/// zero-width characters U+200B-U+200D, the byte-order mark U+FEFF and the
/// tag characters U+E0000-U+E007F. The line and paragraph separators
/// U+2028 and U+2029 become newlines.
fn strip_controls(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\n' | '\u{2028}' | '\u{2029}' => out.push('\n'),
            _ => {
                let v = c as u32;
                let strip = v < 0x20
                    || (0x7f..=0x9f).contains(&v)
                    || (0x200b..=0x200f).contains(&v)
                    || v == 0x061c
                    || v == 0xfeff
                    || (0x202a..=0x202e).contains(&v)
                    || (0x2066..=0x2069).contains(&v)
                    || (0xe0000..=0xe007f).contains(&v);
                if !strip {
                    out.push(c);
                }
            }
        }
    }
    out
}

fn completion_text(value: &serde_json::Value) -> Option<String> {
    let content = value
        .get("choices")?
        .as_array()?
        .first()?
        .get("message")?
        .get("content")?;
    match content {
        serde_json::Value::String(text) => Some(text.clone()),
        serde_json::Value::Array(parts) => {
            let mut out = String::new();
            for part in parts {
                if let Some(text) = part.get("text").and_then(|t| t.as_str()) {
                    out.push_str(text);
                }
            }
            Some(out)
        }
        _ => None,
    }
}

/// A tiny bounded cache of proven contexts to their shown text, so asking
/// again about the same step needs no second call.
#[derive(Default)]
pub(crate) struct Cache {
    entries: Vec<(u64, String)>,
}

impl Cache {
    pub(crate) fn get(&self, key: u64) -> Option<&str> {
        self.entries.iter().find(|(k, _)| *k == key).map(|(_, v)| v.as_str())
    }

    pub(crate) fn put(&mut self, key: u64, text: String) {
        self.entries.retain(|(k, _)| *k != key);
        self.entries.push((key, text));
        while self.entries.len() > MAX_CACHE {
            self.entries.remove(0);
        }
    }

    /// Forget everything. Removing the key, changing the destination or
    /// revoking consent turns online explaining off in fact, cached words
    /// included.
    pub(crate) fn clear(&mut self) {
        self.entries.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn settings() -> ExplainerSettings {
        ExplainerSettings {
            base_url: "https://api.example.com".into(),
            model: "demo-model".into(),
            key_saved: true,
            key_from_environment: false,
        }
    }

    fn context() -> ExplainContext {
        ExplainContext {
            previous: Some("2x+6=14".into()),
            current: "x=5".into(),
            witness: "x = 4 gives 2x+6 = 14, but the step says x = 5.".into(),
            lane: "equation",
        }
    }

    #[test]
    fn only_https_or_loopback_http_is_accepted() {
        for good in [
            "https://api.example.com",
            "https://api.example.com:8443/v1",
            "http://127.0.0.1:31415",
            "http://localhost:8080/v1",
            "http://[::1]:9000",
        ] {
            assert!(parse_endpoint(good).is_ok(), "{good}");
        }
        for bad in [
            "http://api.example.com",
            "ftp://api.example.com",
            "https://user:pass@api.example.com",
            "https://api.example.com/#frag",
            "https://api.example.com?key=1",
            "https://",
            "api.example.com",
            "https://api.example.com:0",
            "https://api.example.com:nope",
            "https://exa mple.com",
            "http://192.168.1.20:8000",
        ] {
            assert!(parse_endpoint(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn completions_url_joins_each_base_shape_once() {
        let url = |base: &str| parse_endpoint(base).unwrap().completions_url();
        assert_eq!(url("https://api.example.com"), "https://api.example.com/v1/chat/completions");
        assert_eq!(url("https://api.example.com/"), "https://api.example.com/v1/chat/completions");
        assert_eq!(url("https://api.example.com/v1"), "https://api.example.com/v1/chat/completions");
        assert_eq!(
            url("https://proxy.example.com/alt/v1/chat/completions"),
            "https://proxy.example.com/alt/v1/chat/completions"
        );
        assert_eq!(url("http://127.0.0.1:31415"), "http://127.0.0.1:31415/v1/chat/completions");
        assert_eq!(url("https://api.kilo.ai/api/gateway"), "https://api.kilo.ai/api/gateway/chat/completions");
        assert_eq!(
            url("https://generativelanguage.googleapis.com/v1beta/openai/"),
            "https://generativelanguage.googleapis.com/v1beta/openai/chat/completions"
        );
        assert_eq!(url("https://api.groq.com/openai/v1"), "https://api.groq.com/openai/v1/chat/completions");
    }

    #[test]
    fn every_free_preset_validates_and_reaches_https() {
        for p in FREE_PRESETS {
            let endpoint = parse_endpoint(p.base_url).unwrap_or_else(|e| panic!("{}: {e}", p.name));
            assert!(endpoint.completions_url().starts_with("https://"), "{}", p.name);
            assert!(endpoint.completions_url().ends_with("/chat/completions"), "{}", p.name);
            assert_eq!(validate_model(p.model).as_deref(), Ok(p.model), "{}", p.name);
        }
    }

    #[test]
    fn origin_changes_with_host_scheme_or_port_only() {
        let origin = |base: &str| parse_endpoint(base).unwrap().origin();
        assert_eq!(origin("https://api.example.com/v1"), origin("https://api.example.com/other"));
        assert_ne!(origin("https://api.example.com"), origin("https://api.example.com:8443"));
        assert_ne!(origin("https://api.example.com"), origin("http://127.0.0.1"));
    }

    #[test]
    fn request_is_capped_and_carries_only_the_context() {
        let mut ctx = context();
        ctx.previous = Some("p".repeat(900));
        ctx.current = "c".repeat(900);
        ctx.witness = "w".repeat(900);
        let built = build(&settings(), &ctx).unwrap();
        assert!(built.body.len() <= MAX_REQUEST_BYTES, "{}", built.body.len());
        let body: serde_json::Value = serde_json::from_str(&built.body).unwrap();
        assert_eq!(body["model"], "demo-model");
        assert_eq!(body["temperature"], 0);
        let user = body["messages"][1]["content"].as_str().unwrap();
        assert!(user.contains(&"p".repeat(MAX_LINE_CHARS)));
        assert!(!user.contains(&"p".repeat(MAX_LINE_CHARS + 1)));
        assert!(built.preview.starts_with("Previous step (already checked): ppp"));
        assert!(built.body.len() < 8192);
    }

    #[test]
    fn fingerprint_covers_the_full_url_path() {
        let ctx = context();
        let base = fingerprint(&settings(), &ctx);
        let mut alt_path = settings();
        alt_path.base_url = "https://api.example.com/alt/v1".into();
        assert_ne!(base, fingerprint(&alt_path, &ctx), "path-only change is a settings change");
        let mut alt_port = settings();
        alt_port.base_url = "https://api.example.com:8443".into();
        assert_ne!(base, fingerprint(&alt_port, &ctx));
        assert_eq!(base, fingerprint(&settings(), &ctx), "same settings, same hash");
    }

    #[test]
    fn reply_controls_and_bidi_are_stripped() {
        let reply = |content: &str| ExplainerReply {
            status: 200,
            retry_after: None,
            body: serde_json::json!({"choices":[{"message":{"content": content}}]})
                .to_string()
                .into_bytes(),
            transport: Transport::None,
        };
        // U+202E override, ESC[31m, a C1 control (U+0085), a tab, and a
        // bidi isolate (U+2066) around otherwise plain words; newline stays.
        let dirty = "keep\u{202e} this\u{1b}[31m red\u{85}tab\tend\nsecond \u{2066}line\u{2069}";
        let shown = parse_reply(&reply(dirty)).unwrap();
        assert_eq!(shown, "keep this[31m redtabend\nsecond line");
        // The LRM, RLM and ALM marks, zero-width characters, the BOM and a
        // tag character go too; line and paragraph separators are newlines.
        let marked = "a\u{200e}b\u{200f}c\u{61c}d\u{200b}e\u{200c}f\u{200d}g\u{feff}h\u{e0041}i\u{2028}j\u{2029}k";
        assert_eq!(parse_reply(&reply(marked)).unwrap(), "abcdefghi\nj\nk");
        // A reply of nothing but controls and bidi marks shows nothing.
        assert_eq!(parse_reply(&reply("\u{202e}\u{07}")), Err(ExplainerError::Malformed));
    }

    #[test]
    fn cache_key_tracks_text_verdict_version_and_provider() {
        let ctx = context();
        let key = cache_key(&settings(), &ctx);
        assert_eq!(key, cache_key(&settings(), &ctx), "same step asks for free");
        let mut changed = ctx.clone();
        changed.current = "x=6".into();
        assert_ne!(key, cache_key(&settings(), &changed));
        let mut changed = ctx.clone();
        changed.witness = "other evidence".into();
        assert_ne!(key, cache_key(&settings(), &changed));
        let mut other = settings();
        other.model = "other-model".into();
        assert_ne!(key, cache_key(&other, &ctx));
        // The previous step was sent too, so it belongs to the key.
        let mut changed = ctx.clone();
        changed.previous = Some("3x=9".into());
        assert_ne!(key, cache_key(&settings(), &changed), "previous step is part of what was sent");
        let mut changed = ctx.clone();
        changed.previous = None;
        assert_ne!(key, cache_key(&settings(), &changed));
        let mut other = settings();
        other.base_url = "https://api.example.com/alt/v1".into();
        assert_ne!(key, cache_key(&other, &ctx), "path is part of the destination");
    }

    #[test]
    fn reply_parsing_strips_thinking_and_caps_text() {
        let reply = |body: String| ExplainerReply {
            status: 200,
            retry_after: None,
            body: body.into_bytes(),
            transport: Transport::None,
        };
        let ok = parse_reply(&reply(
            r#"{"choices":[{"message":{"content":"<think>secret</think> 2x=8 gives x=4. "}}]}"#.into(),
        ))
        .unwrap();
        assert_eq!(ok, "2x=8 gives x=4.");
        let parts = parse_reply(&reply(
            r#"{"choices":[{"message":{"content":[{"type":"text","text":"Hello "},{"type":"text","text":"there."}]}}]}"#.into(),
        ))
        .unwrap();
        assert_eq!(parts, "Hello there.");
        let long = format!(
            r#"{{"choices":[{{"message":{{"content":"{}"}}}}]}}"#,
            "x".repeat(3000)
        );
        assert_eq!(parse_reply(&reply(long)).unwrap().chars().count(), MAX_COMPLETION_CHARS);
    }

    #[test]
    fn reply_failures_map_to_short_messages() {
        let reply = |status: u16, body: &str| ExplainerReply {
            status,
            retry_after: None,
            body: body.as_bytes().to_vec(),
            transport: Transport::None,
        };
        assert_eq!(parse_reply(&reply(401, "{}")), Err(ExplainerError::Unauthorized));
        assert_eq!(parse_reply(&reply(403, "{}")), Err(ExplainerError::Unauthorized));
        assert_eq!(parse_reply(&reply(429, "{}")), Err(ExplainerError::RateLimited));
        assert_eq!(parse_reply(&reply(503, "{}")), Err(ExplainerError::Server));
        assert_eq!(parse_reply(&reply(404, "{}")), Err(ExplainerError::Http(404)));
        assert_eq!(parse_reply(&reply(200, "not json")), Err(ExplainerError::Malformed));
        assert_eq!(
            parse_reply(&reply(200, r#"{"choices":[{"message":{"content":"  "}}]}"#)),
            Err(ExplainerError::Malformed)
        );
        let big = ExplainerReply {
            status: 200,
            retry_after: None,
            body: vec![b'x'; MAX_RESPONSE_BYTES + 1],
            transport: Transport::None,
        };
        assert_eq!(parse_reply(&big), Err(ExplainerError::Oversize));
        assert_eq!(
            parse_reply(&ExplainerReply::failed(Transport::NoKey)),
            Err(ExplainerError::NoKey)
        );
        assert_eq!(
            parse_reply(&ExplainerReply::failed(Transport::Timeout)),
            Err(ExplainerError::Timeout)
        );
    }
}

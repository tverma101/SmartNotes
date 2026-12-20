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
/// Largest reply body the shell may hand back for a completion, in bytes.
pub const MAX_RESPONSE_BYTES: usize = 256 * 1024;
/// Largest reply body the shell may hand back for a `GET /models` catalog.
/// Real gateways (Kilo ~636 KB, OpenRouter ~963 KB) exceed the completion cap.
pub const MAX_CATALOG_BYTES: usize = 2 * 1024 * 1024;
/// Maximum number of validated model IDs kept from one `GET /models` catalog.
pub const MAX_CATALOG_MODELS: usize = 500;
/// Completion token budget. Free reasoning models consume thinking tokens
/// before emitting `message.content`; 320 truncates them to `content: null`.
pub const MAX_COMPLETION_TOKENS: u32 = 1024;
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

/// Whether a provider requires an API key for chat completions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyMode {
    /// Works anonymously without an API key (`Authorization` omitted when
    /// none is saved); sends `Bearer <key>` when one is configured.
    Optional,
    /// Requires a user-supplied API key or local proxy token.
    Required,
}

/// A provider with a free tier or local gateway, offered on the AI page so
/// the writer does not have to look up an address and model. Picking one only
/// fills the address and model fields; the writer saves explicitly, and the
/// consent card still names the destination host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Preset {
    pub name: &'static str,
    pub base_url: &'static str,
    pub model: &'static str,
    pub key_mode: KeyMode,
    pub suggested_models: &'static [&'static str],
    pub note: &'static str,
}

/// OpenAI-compatible free-tier and local-gateway presets, Kilo first.
/// Router models (`.../free`) are used where available because individual
/// free models come and go; `Load models` fetches the provider's live catalog.
pub const FREE_PRESETS: [Preset; 13] = [
    Preset {
        name: "Kilo",
        base_url: "https://api.kilo.ai/api/gateway",
        model: "kilo-auto/free",
        key_mode: KeyMode::Optional,
        suggested_models: &["kilo-auto/free", "kilo-auto/efficient", "openrouter/free"],
        note: "Works without a key, or add a free Kilo key for higher limits.",
    },
    Preset {
        name: "OpenRouter",
        base_url: "https://openrouter.ai/api/v1",
        model: "openrouter/free",
        key_mode: KeyMode::Required,
        suggested_models: &[
            "openrouter/free",
            "deepseek/deepseek-chat-v3-0324:free",
            "meta-llama/llama-3.3-70b-instruct:free",
        ],
        note: "Free model list loads keyless; add your OpenRouter key to send.",
    },
    Preset {
        name: "Gemini",
        base_url: "https://generativelanguage.googleapis.com/v1beta/openai",
        model: "gemini-flash-latest",
        key_mode: KeyMode::Required,
        suggested_models: &["gemini-flash-latest", "gemini-2.5-flash", "gemini-2.5-flash-lite"],
        note: "Google AI Studio free tier. Add your Gemini API key below.",
    },
    Preset {
        name: "Groq",
        base_url: "https://api.groq.com/openai/v1",
        model: "openai/gpt-oss-20b",
        key_mode: KeyMode::Required,
        suggested_models: &["openai/gpt-oss-20b", "openai/gpt-oss-120b", "llama-3.3-70b-versatile"],
        note: "Groq free tier. Add your Groq API key below.",
    },
    Preset {
        name: "Cerebras",
        base_url: "https://api.cerebras.ai/v1",
        model: "gpt-oss-120b",
        key_mode: KeyMode::Required,
        suggested_models: &["gpt-oss-120b", "qwen-3.8-27b"],
        note: "Cerebras free tier. Add your Cerebras API key below.",
    },
    Preset {
        name: "Mistral",
        base_url: "https://api.mistral.ai/v1",
        model: "mistral-small-latest",
        key_mode: KeyMode::Required,
        suggested_models: &["mistral-small-latest", "ministral-8b-latest"],
        note: "Mistral experiment tier. Add your Mistral API key below.",
    },
    Preset {
        name: "SambaNova",
        base_url: "https://api.sambanova.ai/v1",
        model: "Meta-Llama-3.3-70B-Instruct",
        key_mode: KeyMode::Required,
        suggested_models: &["Meta-Llama-3.3-70B-Instruct", "gpt-oss-120b", "DeepSeek-V3.1"],
        note: "SambaNova free tier. Add your SambaNova API key below.",
    },
    Preset {
        name: "NVIDIA",
        base_url: "https://integrate.api.nvidia.com/v1",
        model: "meta/llama-3.3-70b-instruct",
        key_mode: KeyMode::Required,
        suggested_models: &["meta/llama-3.3-70b-instruct", "nvidia/nemotron-3-8b-instruct"],
        note: "NVIDIA NIM free endpoints. Add your NVIDIA API key below.",
    },
    Preset {
        name: "Cohere",
        base_url: "https://api.cohere.ai/compatibility/v1",
        model: "command-a-03-2025",
        key_mode: KeyMode::Required,
        suggested_models: &["command-a-03-2025", "command-a-plus-05-2026"],
        note: "Cohere trial tier. Add your Cohere API key below.",
    },
    Preset {
        name: "GitHub",
        base_url: "https://models.github.ai/inference",
        model: "openai/gpt-4.1-mini",
        key_mode: KeyMode::Required,
        suggested_models: &[
            "openai/gpt-4.1-mini",
            "openai/gpt-4o-mini",
            "meta/llama-3.3-70b-instruct",
        ],
        note: "GitHub Models free tier. Add a GitHub token (models:read).",
    },
    Preset {
        name: "SiliconFlow",
        base_url: "https://api.siliconflow.com/v1",
        model: "Qwen/Qwen2.5-7B-Instruct",
        key_mode: KeyMode::Required,
        suggested_models: &["Qwen/Qwen2.5-7B-Instruct", "Qwen/Qwen3-8B"],
        note: "SiliconFlow free open-weights tier. Add your API key below.",
    },
    Preset {
        name: "FreeLLM",
        base_url: "http://127.0.0.1:31415/v1",
        model: "gpt-oss-120b",
        key_mode: KeyMode::Required,
        suggested_models: &["gpt-oss-120b", "beam-1.0", "auto"],
        note: "Local FreeLLMAPI gateway (127.0.0.1:31415). Add your unified key.",
    },
    Preset {
        name: "Ollama",
        base_url: "http://127.0.0.1:11434/v1",
        model: "llama3.2",
        key_mode: KeyMode::Optional,
        suggested_models: &["llama3.2", "qwen2.5:7b", "gemma3:4b"],
        note: "Local Ollama server (127.0.0.1:11434). No API key needed.",
    },
];

/// Returns the preset matching `raw`'s normalized base URL, if any.
pub fn preset_for_url(raw: &str) -> Option<&'static Preset> {
    let trimmed = raw.trim().trim_end_matches('/');
    FREE_PRESETS.iter().find(|p| p.base_url == trimmed)
}

/// True when `raw` matches a provider that allows keyless completions
/// (anonymous remote gateway like Kilo, or local keyless server like Ollama).
pub fn key_optional_for_url(raw: &str) -> bool {
    preset_for_url(raw).is_some_and(|p| p.key_mode == KeyMode::Optional)
}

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

    /// True when the configured endpoint accepts keyless requests (`Optional`).
    pub fn key_optional(&self) -> bool {
        key_optional_for_url(&self.base_url)
    }

    /// True when a completion request has a valid auth story: either a key is
    /// available or the configured provider supports keyless anonymous access.
    pub fn can_send(&self) -> bool {
        self.has_key() || self.key_optional()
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

    /// The OpenAI-compatible model catalog URL (`GET {base}/models`).
    pub fn models_url(&self) -> String {
        if let Some(base) = self.prefix.strip_suffix("/chat/completions") {
            if base.is_empty() {
                // Completions go to {origin}/chat/completions here, so the
                // list sits beside it, not under a /v1 it never used.
                format!("{}/models", self.origin())
            } else {
                format!("{}{}/models", self.origin(), base)
            }
        } else if self.prefix.is_empty() {
            format!("{}/v1/models", self.origin())
        } else {
            format!("{}{}/models", self.origin(), self.prefix)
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
            out.push_str(&format!("Previous: {previous}\n"));
        }
    }
    out.push_str(&format!("Step: {}\n", cap_line(&ctx.current)));
    out.push_str(&format!("Issue: {}\n", cap_line(&ctx.witness)));
    out.push_str(&format!("Topic: {}\n", ctx.lane));
    out.push_str("Explain why in one short sentence.");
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
        "max_tokens": MAX_COMPLETION_TOKENS,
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

/// HTTP method for one shell explainer call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Post,
}

/// One bounded call for the shell to perform. It carries no key: the shell
/// adds its stored key itself (omitting `Authorization` when `key_optional`
/// and no key is stored) and never forwards it across a redirect.
#[derive(Clone, Debug)]
pub struct ExplainerRequest {
    pub id: u64,
    pub url: String,
    pub body: String,
    pub timeout_secs: u64,
    pub method: HttpMethod,
    pub key_optional: bool,
    /// Whether the shell may attach the saved key at all. A model list for
    /// an address that is not the saved one goes out with no key, so a key
    /// never reaches a provider the writer has not saved it for.
    pub with_key: bool,
    pub max_bytes: usize,
}

impl ExplainerRequest {
    /// Build a `POST /chat/completions` request.
    pub fn completion(id: u64, url: String, body: String, key_optional: bool) -> Self {
        ExplainerRequest {
            id,
            url,
            body,
            timeout_secs: TIMEOUT_SECS,
            method: HttpMethod::Post,
            key_optional,
            with_key: true,
            max_bytes: MAX_RESPONSE_BYTES,
        }
    }

    /// Build a `GET /models` catalog discovery request. Always marks
    /// `key_optional: true` so public catalogs (Kilo, OpenRouter) load before
    /// a key is entered. The shell attaches the saved key only when
    /// `with_key` is true, which core sets only for the saved provider's
    /// own origin.
    pub fn catalog(id: u64, url: String, with_key: bool) -> Self {
        ExplainerRequest {
            id,
            url,
            body: String::new(),
            timeout_secs: TIMEOUT_SECS,
            method: HttpMethod::Get,
            key_optional: true,
            with_key,
            max_bytes: MAX_CATALOG_BYTES,
        }
    }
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
    NoCatalog,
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
            ExplainerError::NoCatalog => {
                "This provider has no model list. Type a model ID below.".into()
            }
        }
    }
}

/// Parse an OpenAI-compatible `GET /models` response (`{"data":[{"id":"..."}]}`).
/// Validates and deduplicates model IDs, caps at [`MAX_CATALOG_MODELS`], and
/// promotes free/router models (`auto`, `free`, `:free`) to the front so the
/// user immediately sees usable free choices.
pub fn parse_models_reply(reply: &ExplainerReply) -> Result<Vec<String>, ExplainerError> {
    match reply.transport {
        Transport::NoKey => return Err(ExplainerError::NoKey),
        Transport::Timeout => return Err(ExplainerError::Timeout),
        Transport::Offline => return Err(ExplainerError::Offline),
        Transport::None => {}
    }
    if reply.body.len() > MAX_CATALOG_BYTES {
        return Err(ExplainerError::Oversize);
    }
    match reply.status {
        200..=299 => {}
        401 | 403 => return Err(ExplainerError::Unauthorized),
        404 | 405 | 501 => return Err(ExplainerError::NoCatalog),
        408 => return Err(ExplainerError::Server),
        429 => return Err(ExplainerError::RateLimited),
        500..=599 => return Err(ExplainerError::Server),
        other => return Err(ExplainerError::Http(other)),
    }
    let Ok(value) = serde_json::from_slice::<serde_json::Value>(&reply.body) else {
        return Err(ExplainerError::Malformed);
    };
    let items = value
        .get("data")
        .and_then(|d| d.as_array())
        .or_else(|| value.as_array())
        .ok_or(ExplainerError::Malformed)?;
    let mut seen = std::collections::HashSet::new();
    let mut routers = Vec::new();
    let mut free = Vec::new();
    let mut free_variants = Vec::new();
    let mut rest = Vec::new();
    for item in items {
        let Some(raw) = item.get("id").and_then(|v| v.as_str()) else { continue };
        let Ok(id) = validate_model(raw) else { continue };
        if !seen.insert(id.clone()) {
            continue;
        }
        let entry = parse_model_entry(&id);
        match entry.tier {
            ModelTier::Auto => routers.push(id),
            ModelTier::Free if entry.is_variant_noise => free_variants.push(id),
            ModelTier::Free => free.push(id),
            ModelTier::Standard if rest.len() < MAX_CATALOG_MODELS => rest.push(id),
            ModelTier::Standard => {}
        }
    }
    routers.extend(free);
    routers.extend(free_variants);
    routers.extend(rest);
    routers.truncate(MAX_CATALOG_MODELS);
    if routers.is_empty() {
        return Err(ExplainerError::NoCatalog);
    }
    Ok(routers)
}

/// Model cost/routing tier used to group catalogs the way T3 Code separates
/// default/current, free/auto, and standard/secondary models.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModelTier {
    /// Router slugs (`auto`, `*/free`, `*/efficient`).
    Auto,
    /// Explicitly free or flash-lite/latest free-tier models.
    Free,
    /// Standard / paid / untagged models.
    Standard,
}

/// Parsed display metadata for one raw OpenAI-compatible model ID.
/// The exact `slug` is always preserved for the wire request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelEntry {
    pub slug: String,
    pub short_name: String,
    pub sub_provider: String,
    pub tier: ModelTier,
    /// True for duplicate/proxy helper variants (`:tee`, `toolcall`) kept out
    /// of the default top list unless searched or opened via their vendor tab.
    pub is_variant_noise: bool,
}

fn title_case_provider(raw: &str) -> String {
    match raw {
        "kilo-auto" => "Auto".into(),
        "deepseek" => "DeepSeek".into(),
        "nvidia" => "NVIDIA".into(),
        "google" => "Google".into(),
        "meta" | "meta-llama" => "Meta".into(),
        "openai" => "OpenAI".into(),
        "anthropic" => "Anthropic".into(),
        "qwen" => "Qwen".into(),
        "mistral" | "mistralai" => "Mistral".into(),
        "z-ai" | "zai" => "Z.AI".into(),
        "x-ai" | "xai" => "xAI".into(),
        "cohere" => "Cohere".into(),
        "liquid" => "Liquid".into(),
        "recursive" => "Recursive".into(),
        "scaledown" => "Scaledown".into(),
        "moonshotai" | "moonshot" => "Moonshot".into(),
        "minimax" => "MiniMax".into(),
        "microsoft" => "Microsoft".into(),
        "allenai" => "AllenAI".into(),
        "nousresearch" | "nous" => "Nous".into(),
        "perplexity" => "Perplexity".into(),
        "amazon" => "Amazon".into(),
        "arcee-ai" => "Arcee".into(),
        "stepfun" => "StepFun".into(),
        "tngtech" => "TNG".into(),
        "baidu" => "Baidu".into(),
        "tencent" => "Tencent".into(),
        "ibm-granite" => "IBM".into(),
        "inflection" => "Inflection".into(),
        other => {
            let first = other.split('-').next().unwrap_or(other);
            let mut chars = first.chars();
            match chars.next() {
                Some(c) => format!("{}{}", c.to_ascii_uppercase(), chars.as_str()),
                None => "General".into(),
            }
        }
    }
}

/// Derive T3-style `sub_provider`, `short_name`, and `tier` from a model slug.
pub fn parse_model_entry(slug: &str) -> ModelEntry {
    let clean = slug.trim().trim_start_matches('~');
    let lower = clean.to_ascii_lowercase();
    let is_auto = lower == "auto"
        || lower.ends_with("/free")
        || lower.ends_with("/efficient")
        || lower.contains("kilo-auto/free");
    let is_free = !is_auto
        && (lower.contains(":free")
            || lower.contains("flash-lite")
            || lower.contains("flash-latest"));
    let tier = if is_auto {
        ModelTier::Auto
    } else if is_free {
        ModelTier::Free
    } else {
        ModelTier::Standard
    };
    let is_variant_noise = lower.ends_with(":tee") || lower.contains("toolcall");
    let (sub_provider, short_name) = if is_auto {
        ("Auto".into(), clean.to_string())
    } else if let Some((vendor, model)) = clean.split_once('/') {
        let short = model
            .strip_suffix(":free")
            .unwrap_or(model)
            .to_string();
        let short = if short.is_empty() { model.to_string() } else { short };
        (title_case_provider(&vendor.to_ascii_lowercase()), short)
    } else {
        let short = clean.strip_suffix(":free").unwrap_or(clean).to_string();
        let lower_bare = short.to_ascii_lowercase();
        let provider = if lower_bare.starts_with("gemini") {
            "Google"
        } else if lower_bare.starts_with("gpt-") || lower_bare.starts_with("o1") || lower_bare.starts_with("o3") {
            "OpenAI"
        } else if lower_bare.starts_with("claude") {
            "Anthropic"
        } else if lower_bare.starts_with("llama") {
            "Meta"
        } else if lower_bare.starts_with("qwen") {
            "Qwen"
        } else if lower_bare.starts_with("mistral") || lower_bare.starts_with("ministral") {
            "Mistral"
        } else if lower_bare.starts_with("gemma") {
            "Google"
        } else if lower_bare.starts_with("command-") {
            "Cohere"
        } else {
            "General"
        };
        (provider.into(), short)
    };
    ModelEntry {
        slug: slug.trim().to_string(),
        short_name,
        sub_provider,
        tier,
        is_variant_noise,
    }
}

/// Active view scope for the Models card.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelScope {
    /// Auto routers + clean free models (default when available).
    Free,
    /// Every model in the catalog, grouped by sub-provider.
    All,
    /// Focused on one normalized sub-provider (includes its variants).
    SubProvider(String),
}

fn score_token_in_field(field: &str, token: &str, field_base: i32) -> Option<i32> {
    if field == token {
        return Some(field_base);
    }
    if field.starts_with(token) {
        return Some(field_base + 2);
    }
    if let Some(pos) = field.find(token) {
        let boundary = pos == 0
            || !field.as_bytes()[pos - 1].is_ascii_alphanumeric();
        return Some(if boundary { field_base + 4 } else { field_base + 6 });
    }
    None
}

/// Multi-token ranked search modeled on T3 Code's `scoreModelPickerSearch`.
pub fn score_model_search(entry: &ModelEntry, query: &str, is_selected: bool) -> Option<i32> {
    let tokens: Vec<String> = query
        .split_whitespace()
        .map(|t| t.to_ascii_lowercase())
        .filter(|t| !t.is_empty())
        .collect();
    if tokens.is_empty() {
        return Some(if is_selected { -24 } else { 0 });
    }
    let short_l = entry.short_name.to_ascii_lowercase();
    let sub_l = entry.sub_provider.to_ascii_lowercase();
    let slug_l = entry.slug.to_ascii_lowercase();
    let joined_q = tokens.join(" ");
    if joined_q == short_l || joined_q == slug_l {
        return Some(-1000);
    }
    let mut score = 0i32;
    for token in &tokens {
        let best = [
            score_token_in_field(&short_l, token, 0),
            score_token_in_field(&sub_l, token, 10),
            score_token_in_field(&slug_l, token, 20),
        ]
        .into_iter()
        .flatten()
        .min()?;
        score += best;
    }
    if is_selected {
        score -= 24;
    }
    Some(score)
}

/// Available sub-provider tabs for a catalog, `Auto` first then count desc.
pub fn model_sub_providers(entries: &[ModelEntry], include_standard: bool) -> Vec<(String, usize)> {
    let mut counts: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for entry in entries {
        if !include_standard && entry.tier == ModelTier::Standard {
            continue;
        }
        *counts.entry(entry.sub_provider.clone()).or_insert(0) += 1;
    }
    let mut list: Vec<(String, usize)> = counts.into_iter().collect();
    list.sort_by(|a, b| {
        let a_auto = a.0 == "Auto";
        let b_auto = b.0 == "Auto";
        b_auto
            .cmp(&a_auto)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.0.cmp(&b.0))
    });
    list
}

/// Group and rank catalog entries by `sub_provider`, mirroring T3 Code's
/// `groupModelsBySubProvider` + `rankModelPickerSearch`. Keeps each item's
/// original index into `entries` so chip taps always set the exact wire slug.
pub fn group_models_for_picker(
    entries: &[ModelEntry],
    selected_slug: &str,
    query: &str,
    scope: &ModelScope,
) -> Vec<(String, Vec<(usize, ModelEntry)>)> {
    let has_query = !query.trim().is_empty();
    let mut ranked: Vec<(i32, usize, ModelEntry)> = Vec::new();
    for (idx, entry) in entries.iter().enumerate() {
        let selected = entry.slug == selected_slug;
        let allowed = match scope {
            ModelScope::Free => {
                if has_query {
                    true
                } else {
                    selected || (entry.tier != ModelTier::Standard && !entry.is_variant_noise)
                }
            }
            ModelScope::All => true,
            ModelScope::SubProvider(name) => entry.sub_provider == *name,
        };
        if !allowed {
            continue;
        }
        let Some(score) = score_model_search(entry, query, selected) else {
            continue;
        };
        ranked.push((score, idx, entry.clone()));
    }
    if has_query {
        ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    }
    let mut groups: Vec<(String, Vec<(usize, ModelEntry)>)> = Vec::new();
    for (_, idx, entry) in ranked {
        let group_name = if entry.tier == ModelTier::Auto && !matches!(scope, ModelScope::SubProvider(_)) {
            "Auto".to_string()
        } else {
            entry.sub_provider.clone()
        };
        if let Some((_, items)) = groups.iter_mut().find(|(name, _)| *name == group_name) {
            items.push((idx, entry));
        } else {
            groups.push((group_name, vec![(idx, entry)]));
        }
    }
    if !has_query {
        groups.sort_by(|a, b| {
            let rank = |name: &str| if name == "Auto" { 0 } else if name == "General" { 2 } else { 1 };
            rank(&a.0).cmp(&rank(&b.0)).then_with(|| a.0.cmp(&b.0))
        });
    }
    groups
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
        assert_eq!(url("https://api.cohere.ai/compatibility/v1"), "https://api.cohere.ai/compatibility/v1/chat/completions");
        assert_eq!(url("https://models.github.ai/inference"), "https://models.github.ai/inference/chat/completions");
        assert_eq!(url("http://127.0.0.1:31415/v1"), "http://127.0.0.1:31415/v1/chat/completions");
        assert_eq!(parse_endpoint("https://api.kilo.ai/api/gateway").unwrap().models_url(), "https://api.kilo.ai/api/gateway/models");
        assert_eq!(parse_endpoint("https://openrouter.ai/api/v1").unwrap().models_url(), "https://openrouter.ai/api/v1/models");
        assert_eq!(parse_endpoint("http://127.0.0.1:31415").unwrap().models_url(), "http://127.0.0.1:31415/v1/models");
        assert_eq!(parse_endpoint("https://example.com/custom/v1/chat/completions").unwrap().models_url(), "https://example.com/custom/v1/models");
        assert_eq!(parse_endpoint("https://host.example/chat/completions").unwrap().models_url(), "https://host.example/models");
    }

    #[test]
    fn keyless_and_model_catalog_parsing_behave_properly() {
        assert!(key_optional_for_url("https://api.kilo.ai/api/gateway"));
        assert!(key_optional_for_url("http://127.0.0.1:11434/v1/"));
        assert!(!key_optional_for_url("https://openrouter.ai/api/v1"));
        let kilo = ExplainerSettings {
            base_url: "https://api.kilo.ai/api/gateway".into(),
            model: "kilo-auto/free".into(),
            key_saved: false,
            key_from_environment: false,
        };
        assert!(kilo.can_send());
        let or = ExplainerSettings {
            base_url: "https://openrouter.ai/api/v1".into(),
            model: "openrouter/free".into(),
            key_saved: false,
            key_from_environment: false,
        };
        assert!(!or.can_send());
        let ok = ExplainerReply {
            status: 200,
            retry_after: None,
            body: br#"{"data":[{"id":"paid/model-a"},{"id":"openrouter/free"},{"id":"paid/model-a"},{"id":"bad model id"},{"id":"deepseek/x:free"}]}"#.to_vec(),
            transport: Transport::None,
        };
        assert_eq!(
            parse_models_reply(&ok).unwrap(),
            vec!["openrouter/free", "deepseek/x:free", "paid/model-a"]
        );
        let no_cat = ExplainerReply { status: 404, retry_after: None, body: Vec::new(), transport: Transport::None };
        assert_eq!(parse_models_reply(&no_cat), Err(ExplainerError::NoCatalog));
    }

    #[test]
    fn t3_style_model_grouping_and_search_organize_catalogs() {
        let ids = [
            "kilo-auto/free",
            "openrouter/free",
            "~deepseek/deepseek-flash-latest",
            "~deepseek/deepseek-flash-latest:tee",
            "scaledown/toolcall-fast:free",
            "nvidia/nemotron-3.5-super-vl:free",
            "google/gemini-3.5-flash-lite",
            "openai/gpt-4.1",
        ];
        let entries: Vec<ModelEntry> = ids.iter().map(|s| parse_model_entry(s)).collect();
        assert_eq!(entries[0].sub_provider, "Auto");
        assert_eq!(entries[2].sub_provider, "DeepSeek");
        assert_eq!(entries[2].short_name, "deepseek-flash-latest");
        assert!(entries[3].is_variant_noise);
        assert!(entries[4].is_variant_noise);
        assert_eq!(entries[5].sub_provider, "NVIDIA");
        assert_eq!(entries[5].short_name, "nemotron-3.5-super-vl");
        assert_eq!(entries[7].tier, ModelTier::Standard);

        // Default Free scope puts Auto first, groups by vendor, and hides noise/paid.
        let free_groups = group_models_for_picker(&entries, "kilo-auto/free", "", &ModelScope::Free);
        assert_eq!(free_groups[0].0, "Auto");
        assert_eq!(free_groups[0].1.len(), 2);
        let group_names: Vec<&str> = free_groups.iter().map(|(n, _)| n.as_str()).collect();
        assert!(group_names.contains(&"DeepSeek"));
        assert!(group_names.contains(&"Google"));
        assert!(group_names.contains(&"NVIDIA"));
        assert!(!group_names.contains(&"OpenAI"), "paid hidden in Free scope");
        assert!(!group_names.contains(&"Scaledown"), "toolcall noise hidden in Free scope");
        let deepseek = &free_groups.iter().find(|(n, _)| n == "DeepSeek").unwrap().1;
        assert_eq!(deepseek.len(), 1, ":tee variant hidden in default Free scope");
        assert_eq!(deepseek[0].0, 2, "original index preserved");

        // Multi-token search ranks exact vendor + keyword across the full catalog.
        let searched = group_models_for_picker(&entries, "", "deepseek tee", &ModelScope::Free);
        assert_eq!(searched.len(), 1);
        assert_eq!(searched[0].1[0].1.slug, "~deepseek/deepseek-flash-latest:tee");

        // Focused sub-provider tab shows all variants for that vendor.
        let ds_tab = group_models_for_picker(
            &entries,
            "",
            "",
            &ModelScope::SubProvider("DeepSeek".into()),
        );
        assert_eq!(ds_tab[0].1.len(), 2);
    }

    #[test]
    fn every_free_preset_validates_and_reaches_https() {
        let mut seen = std::collections::HashSet::new();
        for p in FREE_PRESETS {
            assert!(seen.insert(p.name), "duplicate preset {}", p.name);
            assert!(!p.suggested_models.is_empty(), "no suggested models for {}", p.name);
            assert!(p.suggested_models.contains(&p.model), "default {} not in suggested for {}", p.model, p.name);
            let endpoint = parse_endpoint(p.base_url).unwrap_or_else(|e| panic!("{}: {e}", p.name));
            let resolved = endpoint.completions_url();
            assert!(
                resolved.starts_with("https://") || endpoint.host == "127.0.0.1",
                "{} must use https or loopback: {resolved}",
                p.name
            );
            assert!(resolved.ends_with("/chat/completions"), "{}: {resolved}", p.name);
            assert_eq!(validate_model(p.model).as_deref(), Ok(p.model), "{}", p.name);
            for m in p.suggested_models {
                assert_eq!(validate_model(m).as_deref(), Ok(*m), "{} model {m}", p.name);
            }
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
        assert!(built.preview.starts_with("Previous: ppp"));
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

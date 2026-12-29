//! SmartNotes itself: what each tap, key and gesture does.
//! Shells call `pointer` and `key`, then `frame`, then sleep until `wake`.
use crate::demo::{self, Step};
use crate::dock::{place_of, Dock};
use crate::draw::{rect, Camera, Rect, Scene, Shape as Mark};
use crate::lock::Pad;
use crate::graph::Aid;
use crate::model::{page_at, Body, Clip, Graph, Id, Item, Look, Nib, Note, State, Template, Undo, PAGE_W, STRIDE};
use crate::settings::{Set, Theme, Topic};
use crate::shapes::Shape;
use crate::lock::Goal;
use crate::settings::{Saved, MOST_PENS};
use crate::check::LineState;
use crate::explainer::{
    self, ExplainContext, ExplainerError, ExplainerReply, ExplainerRequest, ExplainerSettings,
    ExplainerSink,
};
use crate::math::{
    ApplicationEvidence, Continuity, Counterexample, DerivativeDomain, DerivativeEvidence, ExtremumKind,
    LimitValue, PrecalcEvidence, SeriesResult, SeriesVerdict, TrigEvidence, TrigProof,
};
use crate::store::{self, Folder, Shelf, Sort, View};
use crate::theme::*;
use crate::tools::{Gap, Live, Selection};
use crate::words;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::path::{Path, PathBuf};

pub const HEAD: f32 = 64.0;
pub const HINT: f32 = 92.0;
pub const PANEL: f32 = 220.0;
/// The most pages one worksheet import may add. The shell reserves this many
/// asset ids for a request and refuses larger sources instead of truncating.
pub const MAX_IMPORT_PAGES: u64 = 1000;
const MARGIN: f32 = 16.0;
/// Windows at least this wide keep the drawer beside the notes.
const ROOMY: f32 = 900.0;
pub(crate) const CHROME_BACK: f64 = 1.1;
/// Model rows the AI page lists at first, and how many more each "Show more" adds.
pub(crate) const FIRST_MODELS: usize = 8;
pub(crate) const MORE_MODELS: usize = 16;
const HOLD: f64 = 0.5;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    Pen,
    Eraser,
    Finger,
    Mouse,
    /// A pen with its button held.
    Button,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Phase {
    Down,
    Move,
    Up,
    Cancel,
}

/// One touch sample. Positions are in dp, time in seconds.
#[derive(Clone, Copy, Debug)]
pub struct Pointer {
    pub id: i32,
    pub kind: Kind,
    pub phase: Phase,
    pub x: f32,
    pub y: f32,
    pub pressure: f32,
    pub time: f64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Tool {
    Pen,
    Marker,
    Eraser,
    Lasso,
    Shape,
    Words,
    Question,
}

/// How the tools are set up. Remembered between launches.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Kit {
    pub nib: Nib,
    pub color: Rgba,
    /// The last colour picked that isn't always in the tray.
    pub extra: Rgba,
    /// Size of each nib.
    pub sizes: [u8; 4],
    pub marker: Rgba,
    pub marker_size: u8,
    pub straight: bool,
    pub rub: bool,
    pub rub_size: u8,
    /// Only rub out highlighter.
    pub rub_marker: bool,
    pub lasso_box: bool,
    pub shape: Shape,
    pub words: u8,
    pub look: Look,
    pub finger: bool,
}

impl Kit {
    /// Keeps values read from disk inside the trays they index.
    fn tidy(&mut self) {
        if self.nib == Nib::Marker {
            self.nib = Nib::Ball;
        }
        self.sizes.iter_mut().for_each(|s| *s = (*s).min(SIZES.len() as u8 - 1));
        self.marker_size = self.marker_size.min(MARKER_SIZES.len() as u8 - 1);
        self.rub_size = self.rub_size.min(RUB_SIZES.len() as u8 - 1);
        self.words = self.words.min(WORD_SIZES.len() as u8 - 1);
    }
}

impl Default for Kit {
    fn default() -> Self {
        Kit {
            nib: Nib::Ball,
            color: INK,
            extra: VIOLET,
            sizes: [1, 1, 2, 2],
            marker: MARKERS[0],
            marker_size: 1,
            straight: false,
            rub: false,
            rub_size: 1,
            rub_marker: false,
            lasso_box: false,
            shape: Shape::Any,
            words: 1,
            look: Look::default(),
            finger: false,
        }
    }
}

pub const SIZES: [f32; 5] = [0.8, 1.3, 1.9, 2.8, 4.4];
pub const MARKER_SIZES: [f32; 3] = [6.0, 10.0, 16.0];
pub const RUB_SIZES: [f32; 3] = [8.0, 16.0, 30.0];
pub const WORD_SIZES: [f32; 4] = [18.0, 24.0, 34.0, 52.0];

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Section {
    All,
    Starred,
    Folder(Id),
    /// The tag named by `App::tag`.
    Tag,
    Trash,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Menu {
    Pen,
    Marker,
    Eraser,
    Lasso,
    Shape,
    Words,
    Insert,
    More,
    Style,
    Clips,
    Recolor,
    Paste,
    Note(usize),
    Move,
    Folder(usize),
    Page(usize),
    Sort,
    Bin,
    /// Mixing a colour.
    Colors,
    Share,
    Info(usize),
    Ai,
    /// What the new note button can make.
    New,
}

/// Something worth asking about first.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Sure {
    EmptyTrash,
    DestroyPicked,
    Destroy(usize),
    DropFolder(usize),
    DropClip(usize, usize),
    ResetSettings,
    DropPin,
    DeleteReader,
    ClearProgress,
}

/// Where the opt-in handwriting reader download has got to. The bundle
/// files live with the shell; core owns this state and every transition,
/// so a partial or refused download can never look installed. `Ready`
/// and `Disabled` both mean a verified bundle is on the device: ready
/// checks lines, disabled keeps the files but greys them.
#[derive(Clone, Debug, PartialEq)]
pub enum ReaderDownload {
    /// No bundle is installed on this device.
    Off,
    /// Bytes are arriving; the number is a whole percent.
    Downloading(u8),
    /// A verified bundle is installed and reading is on.
    Ready,
    /// A verified bundle is installed but reading is turned off.
    Disabled,
    /// The last download or install failed and nothing was changed.
    Failed(String),
}

/// A proven hint on one typed paragraph: a repair computed from the last
/// proven line, the exact evidence of a self-contained wrong claim, or the
/// exact domain witness of a yellow domain-only identity. Exactly one of
/// `previous`, `evidence` and `domain` is set, and the set one pins the
/// card to the derivation it was computed from, so an edit or undo that
/// changes it closes the card instead of leaving it stale.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct WordHint {
    pub item: usize,
    pub para: usize,
    pub source: String,
    pub message: String,
    pub answer: Option<String>,
    pub previous: Option<String>,
    pub evidence: Option<Counterexample>,
    pub domain: Option<Box<TrigEvidence>>,
}

/// The contents of a typed card before its place on the page is known.
#[derive(Clone, Debug, PartialEq)]
struct WordCard {
    message: String,
    answer: Option<String>,
    source: String,
    previous: Option<String>,
    evidence: Option<Counterexample>,
    domain: Option<Box<TrigEvidence>>,
}

/// A file import the shell is fetching. It is bound to its destination and
/// request id when it starts, so navigation or a late reply cannot retarget it.
#[derive(Clone, Debug, PartialEq)]
struct Import {
    /// The first asset id, and the id the shell echoes back.
    first: Id,
    /// The note the pages belong to, or None for a new note.
    note: Option<Id>,
}

/// A worksheet photo the shell is taking, bound to the note that asked for it.
#[derive(Clone, Debug, PartialEq)]
struct Scan {
    id: Id,
    note: Option<Id>,
}

type FeedbackCache = ((usize, Id, u32), HashMap<(usize, usize), LiveFeedback>);
type WrongRectCache = ((usize, Id, u32), HashMap<(usize, usize, u64), Option<Rect>>);

#[derive(Clone)]
pub(crate) struct LiveFeedback {
    pub(crate) message: String,
    answer: Option<String>,
    pub(crate) wrong_text: Option<String>,
    pub(crate) wrong_span: Option<(usize, usize)>,
    pub(crate) ghost_text: Option<String>,
    ghost_changed: Option<(usize, usize)>,
    pub(crate) final_answer: Option<String>,
}

/// Progressive local reveal depth for a wrong-step tip.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum TipReveal {
    /// Wrong-glyph highlight + concise plain-English issue.
    Issue,
    /// Also shows the proved corrected equation (`ghost_text`).
    Equation,
    /// Also shows the final proved answer (`final_answer` or `answer`).
    Answer,
}

/// Active single-finger or mouse hold-and-drag on a wrong math line or tip.
#[derive(Clone, Copy, Debug)]
struct TipDrag {
    id: i32,
    q: usize,
    line: usize,
    start_y: f32,
    start_reveal: Option<TipReveal>,
    from_card: bool,
    moved: bool,
    advanced: bool,
    closed: bool,
}

/// A read-only explanation of one live handwritten line.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct LiveTip {
    pub q: usize,
    pub line: usize,
    pub bottom: f32,
    pub x: f32,
    pub w: f32,
    /// How tall the handwritten line is, so the fix is shown at its scale.
    pub size: f32,
    pub message: String,
    pub answer: Option<String>,
    /// The read written line for typeset wrong-glyph highlighting.
    pub wrong_text: Option<String>,
    /// Character range (`start..end`) in `wrong_text` that caused the error.
    pub wrong_span: Option<(usize, usize)>,
    /// The proven corrected line for ghost math rendering.
    pub ghost_text: Option<String>,
    /// Character range (`start..end`) in `ghost_text` that changed from `wrong_text`.
    pub ghost_changed: Option<(usize, usize)>,
    /// Proved final answer reached by solving past the corrected step (e.g. `2x = 8` -> `x = 4`).
    pub final_answer: Option<String>,
    /// How far the user has expanded this tip (Issue -> Equation -> Answer).
    pub reveal: TipReveal,
    /// The optional online explanation under the checker's own words.
    pub explain: Option<ExplainUi>,
}

/// Where the online explanation of a wrong step has got to. None of this is
/// a verdict: the checker's line state is untouched by every variant.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ExplainUi {
    /// Nothing sent yet: the destination and payload wait for the writer.
    /// `host` carries the full destination URL (scheme, host, port and
    /// path), exactly as it will be called.
    Consent {
        ctx: ExplainContext,
        host: String,
        model: String,
        preview: String,
        fingerprint: u64,
    },
    Waiting { host: String, fingerprint: u64 },
    Done(String),
    Failed(ExplainerError),
}

/// One settings save the shell has not answered yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExplainerPending {
    /// A typed key is on its way to the shell's secure store.
    Stored,
    Removed,
    SettingsOnly,
}

/// A call in flight, bound to its note, line and provider settings so a late
/// reply after any of them changed is dropped, never shown.
pub(crate) struct ExplainFlight {
    id: u64,
    note: Id,
    q: usize,
    line: usize,
    fingerprint: u64,
    cache_key: u64,
    generation: u64,
    /// App-clock time by which the shell must have answered: the request
    /// deadline plus slack, so a flight a dead shell never answers still
    /// ends instead of waiting forever.
    deadline: f64,
}

/// What the shell must save when explainer settings change. The key rides
/// only to the shell, which encrypts it in its own store; core never writes
/// it to a note, a backup or a log. Its debug form hides the key itself.
#[derive(Clone, PartialEq, Eq)]
pub struct ExplainerSave {
    pub base_url: String,
    pub model: String,
    pub key: Option<String>,
    pub remove_key: bool,
}

impl std::fmt::Debug for ExplainerSave {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ExplainerSave")
            .field("base_url", &self.base_url)
            .field("model", &self.model)
            .field("key", &self.key.as_ref().map(|_| "<saved>"))
            .field("remove_key", &self.remove_key)
            .finish()
    }
}

/// A non-colour mark for a live handwritten verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LiveMark {
    Check,
    Cross,
    Link,
    /// True wherever both sides are defined; the written domains differ.
    Diamond,
    /// Waiting for a reader that is available.
    Pending,
    /// No reader is available on this device.
    Unavailable,
}

/// What is known about one box or one written line, separate from whether the
/// writer marked the box done.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckState {
    NotStarted,
    Unavailable,
    Pending,
    /// The starting line supplies context; it is not proof.
    Context,
    Proven,
    Wrong,
    /// A line is true wherever both sides are defined, but the written
    /// domains differ. Outranks proven, never wrong or grey.
    DomainOnly,
    Uncertain,
}

impl CheckState {
    pub fn words(self) -> &'static str {
        match self {
            CheckState::NotStarted => "Not started",
            CheckState::Unavailable => "Checking unavailable",
            CheckState::Pending => "Not checked yet",
            CheckState::Context => "Only the starting line",
            CheckState::Proven => "Work proven",
            CheckState::Wrong => "A line is wrong",
            CheckState::DomainOnly => "True where both sides are defined",
            CheckState::Uncertain => "Some lines stay grey",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Hit {
    // Library
    Drawer,
    Section(Section),
    /// A tag row in the drawer, by its place in the current tag list.
    Tag(usize),
    NewFolder,
    SubFolder(usize),
    FolderColor(usize, u8),
    RenameFolder(usize),
    DropFolder(usize),
    Search,
    Look(View),
    Card(usize),
    New,
    Select(usize),
    /// Start picking, with none picked yet.
    SelectNone,
    PickAll,
    DoneSelecting,
    StarPicked,
    MovePicked,
    TrashPicked,
    DestroyPicked,
    EmptyTrash,
    OpenNote(usize),
    Rename(usize),
    Star(usize),
    CopyNote(usize),
    Trash(usize),
    Restore(usize),
    Destroy(usize),
    MoveNote(usize),
    MoveTo(Option<Id>),
    Tags(usize),
    LockNote(usize),
    ImportPdf,
    // Settings
    Settings(Topic),
    Set(Set),
    ChangePin,
    DropPin,
    Digit(u8),
    DigitBack,
    Forgot,
    Backup,
    Unpack,
    ResetSettings,
    PlayDemo,
    FindQuestions,
    /// Place a long-division scaffold of this layout (CHK-10).
    DivKind(crate::math::DivKind),
    /// Photograph a worksheet page.
    Scan,
    BlankNote,
    /// Question `.1` of note `.0`.
    GoQuestion(usize, usize),
    // Editor
    Home,
    /// Bring the tools back up.
    Untuck,
    Tool(Tool),
    Nib(Nib),
    Size(u8),
    Color(u8),
    Marker(u8),
    MarkerSize(u8),
    Straight(bool),
    Rub(bool),
    RubSize(u8),
    RubMarker,
    ClearPage,
    LassoBox(bool),
    Shape(Shape),
    Words(u8),
    Bold,
    Style(Look),
    Ink(Rgba),
    Dropper,
    /// Dragged on, to mix a colour.
    Hue,
    Shade,
    /// Slid along, to change the pen's size.
    Weight,
    UsePen(u8),
    SavePen,
    Undo,
    Redo,
    Replay,
    Question(usize),
    /// The writer's own done mark on question `.0`.
    QuestionDone(usize),
    /// Open the answer-and-hint panel for a question.
    QuestionPanel(usize),
    QuestionPanelClose,
    /// Show the corrected step past the hint.
    QuestionPanelShow,
    /// Show question `.0` typeset instead of ink, or the ink again.
    Format(usize),
    /// Export question `.0` as a clean typeset PDF.
    CleanCopy(usize),
    /// Open more working space under this question.
    QuestionRoom(usize),
    Line(usize, usize),
    /// A live handwritten line: `.0` is the question, `.1` its row.
    LiveStep(usize, usize),
    /// The proved corrected equation row inside an open wrong-step tip.
    LiveTipGhost(usize, usize),
    /// Say what a handwritten line really says: question and line.
    LiveFix(usize, usize),
    /// The open wrong-step tip card backdrop (captures drag-down/drag-up).
    LiveTipCard(usize, usize),
    /// A printed row on the question's page: `.0` the question, `.1` the
    /// row's index in the page's proven text layer.
    PrintLine(usize, usize),
    /// Accept the picked printed row as the question's premise.
    UsePremise(usize),
    /// Remove the question's accepted printed premise.
    DropPremise(usize),
    /// The red mark on a typed paragraph: `.0` is the text box, `.1` its paragraph.
    Word(usize, usize),
    /// Ask to explain this proven-wrong step online (consent comes first).
    ExplainOnline,
    /// Consent given: send exactly the shown step to the shown host.
    ExplainSend,
    /// Consent refused: nothing is sent.
    ExplainCancel,
    /// Fill the explainer address and model from a free-tier preset
    /// (`explainer::FREE_PRESETS`); nothing is saved until Save.
    ExplainerPreset(u8),
    /// Fetch the configured provider's live `GET /models` catalog.
    ExplainerLoadModels,
    /// Select one model from the displayed catalog or preset suggestions.
    ExplainerPickModel(u16),
    /// Switch the Models card scope/sub-provider tab (0 = Auto & Free, 1 = All, 2.. = vendor).
    ExplainerModelTab(u16),
    /// Edit the multi-token model filter query.
    ExplainerModelFilter,
    /// Clear the active model filter query.
    ExplainerModelClearFilter,
    /// List more of the loaded models.
    ExplainerModelMore,
    /// Pick a custom OpenAI-compatible address instead of a listed provider.
    ExplainerCustom,
    /// Edit the explainer provider address.
    ExplainerEndpoint,
    /// Edit the explainer model name.
    ExplainerModel,
    /// Edit the explainer API key (masked, never shown again).
    ExplainerKey,
    /// Save the explainer fields as shown. Never calls the model.
    ExplainerSaveSettings,
    /// Remove the key from the shell's secure store.
    ExplainerRemoveKey,
    /// Download the experimental handwriting reader (Settings, AI page).
    ReaderDownload,
    /// Stop the reader download in flight.
    ReaderDownloadCancel,
    /// Turn handwriting reading on, keeping the downloaded files.
    ReaderEnable,
    /// Turn handwriting reading off, keeping the downloaded files.
    ReaderDisable,
    /// Confirm deleting the downloaded reader.
    ReaderDelete,
    Ignore,
    ReadMode,
    /// Full screen on or off.
    Full,
    Panel,
    AddPage,
    GoPage(usize),
    PageBefore(usize),
    PageCopy(usize),
    PageUp(usize),
    PageDown(usize),
    PageGone(usize),
    StarPage(usize),
    Template(Template),
    Tint(u8),
    Finger,
    Picture,
    Camera,
    Pdf,
    Export,
    Share,
    Print,
    SavePicture,
    Record,
    StopRecording,
    Clip(usize),
    DropClip(usize),
    /// The confirmed delete of a recording, after the question.
    DropClipSure(usize, usize),
    // Graphs
    /// Open this one, to move around in it.
    Plot(usize),
    PlotIn,
    PlotOut,
    PlotFit,
    PlotMove,
    PlotDrop,
    /// Start an equation.
    Equation,
    /// Draw this equation's graph.
    GraphIt(usize),
    /// Check the graph nearest this equation against it.
    CheckIt(usize),
    /// Held, to see where the curve should go.
    Peek(usize),
    Worth(usize),
    Unlink(usize),
    UndoTidy,
    // Selected ink
    Cut,
    Copy,
    Twin,
    /// Align the baselines of the selected handwriting, as one undo step.
    Tidy,
    Delete,
    Paste,
    SelectAll,
    // Anywhere
    Menu(Menu),
    Sure(Sure),
    Progress,
    ClearProgress,
    Save,
    Dismiss,
    /// Covers the page, does nothing.
    Chrome,
}

#[derive(Clone, Copy)]
pub(crate) enum Area {
    Box(Rect),
    Hex([[f32; 2]; 6]),
}

impl Area {
    fn has(&self, x: f32, y: f32) -> bool {
        match self {
            Area::Box(r) => r.has(x, y),
            Area::Hex(p) => (0..6).all(|i| {
                let (a, b) = (p[i], p[(i + 1) % 6]);
                (b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]) >= 0.0
            }),
        }
    }
}

/// What a question's lines were last checked from: the exact ink, the
/// transcripts, the answers worked out from them and the reads behind them.
pub(crate) struct Heard {
    pub stamp: u64,
    pub texts: Vec<String>,
    pub answers: Vec<Option<String>>,
    pub reads: Vec<crate::reader::Read>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Screen {
    Library,
    Settings,
    Progress,
    Note(usize),
}

/// What the on-screen keyboard is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keys {
    Off,
    /// Words, where suggestions and capitals help.
    Text,
    /// Taken exactly as typed, such as an equation: no suggestions,
    /// corrections or capitals.
    Literal,
    /// A web address, a model name or an API key: exactly as typed, and
    /// nothing the keyboard may learn. Most are pasted, so its clipboard
    /// has to stay.
    Address,
}

/// Something only the shell can do.
#[derive(Clone, Debug, PartialEq)]
pub enum Ask {
    Keyboard(Keys),
    /// Save the chosen picture as this asset, then call `picture_ready`.
    Picture(Id),
    /// Save PDF pages as this asset and the ones after it, then `pdf_ready`.
    Pdf(Id),
    /// Offer this file to the person, under this name.
    Export(PathBuf, String),
    /// Send this file somewhere else.
    Share(PathBuf, String),
    Print(PathBuf, String),
    /// Offer page `.2` of this file as a picture.
    Shot(PathBuf, String, usize),
    /// Take a picture, then as for `Picture`.
    Camera(Id),
    /// Offer everything in the notes folder as one file.
    Backup,
    /// Unpack a chosen one into `restore` in the notes folder, then call `restored`.
    Restore,
    /// Check it's really them, then call `owner_here`.
    Owner,
    /// Keep the screen on.
    Awake(bool),
    /// The window's own bars should be dark.
    Dark(bool),
    /// Give the window the whole screen, hiding the system's bars, or not.
    Full(bool),
    Record(Id),
    StopRecording,
    Play(Id),
    StopPlaying,
    /// Save explainer settings and the key in the shell's secure store, then
    /// the shell calls `explainer_saved`. Saving never calls the model.
    ExplainerSave(ExplainerSave),
    /// Download the handwriting reader bundle from the address baked into
    /// the build, then report progress and how it ended. This is the only
    /// network use reading ever makes; inference itself stays on device.
    ReaderDownload,
    /// Stop the reader download in flight. Nothing partial is installed.
    ReaderDownloadCancel,
    /// Reading was turned on or off. The shell releases or lazily loads
    /// the reader session to match; the bundle files are kept either way.
    ReaderEnabled(bool),
    /// Delete the downloaded reader files. Notes are never touched.
    ReaderDelete,
}

/// What this shell can do, so there are no dead buttons.
#[derive(Clone, Copy, Debug, Default)]
pub struct Can {
    pub pictures: bool,
    pub pdfs: bool,
    pub audio: bool,
    /// Can save the note as a PDF.
    pub export: bool,
    /// Can share the generated PDF.
    pub share: bool,
    /// Can save one page as a picture.
    pub shot: bool,
    /// Can send the generated PDF to a printer.
    pub print: bool,
    pub camera: bool,
    /// Knows whether the tablet is in dark mode.
    pub dark: bool,
    pub awake: bool,
    pub backup: bool,
    /// Can check that it's really them, with the tablet's own lock.
    pub owner: bool,
    /// This build can offer the opt-in reader download from Settings.
    /// Builds with a locally configured reader (desktop, tests) leave
    /// this off and keep their current setup.
    pub reader_download: bool,
}

/// Why the shell could not stage a PDF. The shell reports the live error;
/// what the writer is told stays here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PdfProblem {
    /// Poppler's `pdfinfo` or `pdftoppm` is not on the path.
    Tools,
    /// The source is missing, encrypted or damaged.
    Unreadable,
    /// The source reports no pages.
    Empty,
    /// A rendered page could not be kept.
    Keep,
}

/// Why the shell could not save a generated PDF.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SaveProblem {
    /// The generated PDF is no longer there.
    Gone,
    /// The chosen destination is the source itself.
    SameName,
    /// The chosen folder does not exist.
    NoFolder,
    /// The copy could not be written.
    Write,
}

/// A value on its way somewhere.
#[derive(Clone, Copy)]
pub(crate) struct Ease {
    from: f32,
    pub to: f32,
    start: f64,
    len: f64,
}

impl Ease {
    pub fn at(v: f32) -> Self {
        Ease { from: v, to: v, start: 0.0, len: 0.0 }
    }
    pub fn now(&self, t: f64) -> f32 {
        if t >= self.start + self.len {
            return self.to;
        }
        let k = ((t - self.start) / self.len).clamp(0.0, 1.0) as f32;
        self.from + (self.to - self.from) * (1.0 - (1.0 - k).powi(3))
    }
    /// As `now`, but overshoots a little and settles.
    pub fn spring(&self, t: f64) -> f32 {
        if t >= self.start + self.len {
            return self.to;
        }
        let k = ((t - self.start) / self.len).clamp(0.0, 1.0) as f32 - 1.0;
        self.from + (self.to - self.from) * (1.0 + 2.3 * k.powi(3) + 1.3 * k.powi(2))
    }
    pub fn go(&mut self, to: f32, t: f64, len: f64) {
        if self.to != to {
            *self = Ease { from: self.now(t), to, start: t, len };
        }
    }
    pub fn moving(&self, t: f64) -> bool {
        t < self.start + self.len
    }
}

/// One tag's drawer count, referencing the first live note and tag index that
/// carry its name so a frame never clones tag strings.
pub(crate) struct TagCount {
    pub(crate) note: usize,
    pub(crate) tag: usize,
    pub(crate) count: usize,
}

/// The counts on the library's drawer rows. Built in the walk that picks
/// the page, so the drawer does not walk the notes a second time.
#[derive(Default)]
pub(crate) struct DrawerCounts {
    pub(crate) all: usize,
    pub(crate) starred: usize,
    pub(crate) trashed: usize,
    pub(crate) folders: HashMap<Id, usize>,
    pub(crate) tags: Vec<TagCount>,
}

/// Accumulates `DrawerCounts` in one pass over `notes` without cloning tag names.
#[derive(Default)]
pub(crate) struct Tally<'a> {
    all: usize,
    starred: usize,
    trashed: usize,
    folders: HashMap<Id, usize>,
    tags: BTreeMap<&'a str, TagCount>,
}

impl<'a> Tally<'a> {
    pub(crate) fn add(&mut self, note: usize, n: &'a Note) {
        if n.trashed.is_some() {
            self.trashed += 1;
            return;
        }
        self.all += 1;
        self.starred += n.starred as usize;
        if let Some(f) = n.folder {
            *self.folders.entry(f).or_default() += 1;
        }
        for (tag, t) in n.tags.iter().enumerate() {
            // A note that wears a tag twice still counts once for it.
            if !n.tags[..tag].contains(t) {
                self.tags
                    .entry(t.as_str())
                    .and_modify(|e| e.count += 1)
                    .or_insert(TagCount { note, tag, count: 1 });
            }
        }
    }

    pub(crate) fn finish(self) -> DrawerCounts {
        DrawerCounts {
            all: self.all,
            starred: self.starred,
            trashed: self.trashed,
            folders: self.folders,
            tags: self.tags.into_values().collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Field {
    NoteName(usize),
    FolderName(usize),
    /// Inside another, if it says so.
    NewFolder(Option<Id>),
    Tags(usize),
    Search,
    /// A text box, and how it was before (None if it is new).
    Words(usize, Option<Box<Item>>),
    /// AI settings: the explainer provider address being edited.
    ExplainerEndpoint,
    /// AI settings: the explainer model name being edited.
    ExplainerModel,
    /// AI settings: multi-token filter query for the loaded model catalog.
    ExplainerModelFilter,
    /// AI settings: a new explainer API key being typed (masked).
    ExplainerKey,
    /// What a misread handwritten line really says.
    ReadingCorrection,
}

pub(crate) struct Typing {
    pub field: Field,
    pub text: String,
    /// Where the next key goes, in characters. Opening a checked line puts it
    /// at that line's end; other fields keep it at the end.
    pub caret: usize,
}

struct Player {
    steps: std::vec::IntoIter<Step>,
    at: f64,
    /// Stroke being written, when it started, how long it takes.
    writing: Option<(Item, f64, f64)>,
}

#[derive(Default)]
struct Touches {
    /// This tap has already done something.
    tapped: bool,
    down: Vec<(i32, Kind, f32, f32)>,
    most: usize,
    moved: f32,
    start: f64,
    speed: [f32; 2],
    last: f64,
}

/// One finished stroke's tessellation, reused while its ink and colour hold.
pub(crate) struct CachedInk {
    pub(crate) note_rev: u32,
    pub(crate) points: Vec<crate::model::Point>,
    pub(crate) nib: Nib,
    pub(crate) color: Rgba,
    pub(crate) dy: f32,
    pub(crate) shapes: Vec<Mark>,
    /// Bytes this entry retains, for the cache's byte budget.
    pub(crate) bytes: usize,
}

/// Typeset layouts held by note, question and line, with the transcript
/// each was laid out from.
type TypesetCache = std::collections::HashMap<(Id, usize, usize), (String, Option<std::rc::Rc<crate::mathtext::Layout>>)>;

/// Most typeset layouts kept; past this the least recently used entry is
/// evicted, so a long session (or many notes) cannot grow the cache
/// without bound, and the lines on screen stay cached.
const MAX_TYPESET: usize = 512;

/// What a claimed two-finger gesture will do on release: open room
/// under a question, or move one checked step's tip one level.
#[derive(Clone, Copy, PartialEq)]
enum PinchKind {
    Room,
    Step,
}

/// One level move of a checked step's tip, taken when the gesture that
/// claimed it settles on release. Opening reaches the local tip first,
/// then the online consent card; closing backs out one level at a time.
#[derive(Clone, Copy, PartialEq)]
enum StepArm {
    OpenTip,
    OpenExplain,
    CloseExplain,
    CloseTip,
}

/// One checked step two fingers landed astride, with the level each
/// direction would move to and the world y the fingers straddle.
#[derive(Clone, Copy)]
struct StepTarget {
    q: usize,
    line: usize,
    anchor: f32,
    open: Option<StepArm>,
    close: Option<StepArm>,
}

/// Two fingers astride a worksheet question's bottom edge, deciding
/// whether their spread opens room under it or stays ordinary zoom, or
/// astride one checked step's line, deciding whether their spread opens
/// its tip a level or their closing backs it out a level. Held
/// undecided for a breath: a mostly vertical move claims the gesture,
/// anything else hands it back to zoom (see `room::pinch_decide` and
/// `room::pinch_decide_two_way`). While claimed, a room opening follows
/// the fingers 1:1 as a preview only and the page itself is opened
/// once, on release, through `add_room`; a step gesture changes
/// nothing until it settles on release, and never zooms, sends, or
/// touches proof, notes or ink.
#[derive(Clone, Copy)]
struct PinchRoom {
    kind: PinchKind,
    /// The step row for `PinchKind::Step`; unused for `PinchKind::Room`.
    line: usize,
    /// The level a spread reaches, for `PinchKind::Step`.
    step_open: Option<StepArm>,
    /// The level a closing reaches, for `PinchKind::Step`.
    step_close: Option<StepArm>,
    q: usize,
    ids: [i32; 2],
    start_span_x: f32,
    start_span_y: f32,
    start_mid: [f32; 2],
    start_dist: f32,
    since: f64,
    claimed: bool,
    /// The gesture was taken away (a third finger, or a release that
    /// settled it): whatever fingers remain are consumed to their lift.
    drained: bool,
    /// Space the preview shows, in page units.
    extra: f32,
    /// Half of this much spread, reached slowly, settles open.
    travel: f32,
    /// The most this gesture may open, in page units.
    max_extra: f32,
    last_span_y: f32,
    last_time: f64,
    /// Smoothed rate of change of the vertical separation, dp/s.
    velocity: f32,
}

/// A page copy, kept for one ink revision, width and tint.
pub(crate) struct Mini {
    pub(crate) rev: u32,
    pub(crate) width: u32,
    pub(crate) tint: u8,
    pub(crate) states: u32,
    pub(crate) ink: Vec<Mark>,
}

impl Mini {
    /// Bytes this copy retains, for the cache's byte budget.
    pub(crate) fn bytes(&self) -> usize {
        self.ink.capacity() * std::mem::size_of::<Mark>() + std::mem::size_of::<Mini>()
    }
}

/// The finished part of a live stroke already in `scene.live`.
///
/// `stable` is the number of shapes that will not change. The shapes after
/// it are the one moving tail; it is rebuilt when a point arrives. The key
/// is copied from the draw so a cache from another stroke, camera, paper or
/// pen can never be reused.
pub(crate) struct LiveCache {
    pub key: crate::paper::LiveKey,
    pub points: usize,
    pub stable: usize,
    pub layer: usize,
    pub last: [f32; 3],
    /// Ribbon segments built on the last draw, for the regression test.
    pub built: usize,
}

/// Which notes are picked, and whether the picking bar is up.
#[derive(Default)]
pub(crate) struct Picked {
    pub(crate) active: bool,
    pub(crate) notes: Vec<usize>,
    /// Set when a tap opens the bar, so that tap's cleanup keeps it.
    fresh: bool,
}

pub struct App {
    pub w: f32,
    pub h: f32,
    pub screen: Screen,
    pub notes: Vec<Note>,
    pub shelf: Shelf,
    pub section: Section,
    /// The tag a `Section::Tag` view names.
    pub tag: Option<String>,
    pub search: String,
    pub tool: Tool,
    /// The long-division layout the Question tool's scaffold drag will
    /// place (CHK-10); a session choice, never stored in a note.
    pub(crate) div_kind: crate::math::DivKind,
    pub focus: Option<usize>,
    pub reading: bool,
    pub panel: bool,
    pub can: Can,
    /// Which page of the settings, and how far down it.
    pub topic: Topic,
    pub(crate) topic_y: f32,
    pub(crate) topic_tall: f32,
    /// The private history of checked lines, and what is not saved yet.
    pub progress: crate::progress::History,
    pub(crate) progress_dirty: bool,
    pub(crate) progress_attempts: std::collections::HashSet<u64>,
    pub(crate) progress_help: std::collections::HashSet<u64>,
    pub(crate) progress_y: f32,
    pub(crate) progress_tall: f32,
    /// The handwritten line whose reading is being typed over.
    pub(crate) reading_target: Option<crate::reading::ReadingTarget>,
    /// What handwritten sums ending in '=' come to, per question, with the
    /// transcripts they were worked out from. Used only while the note
    /// still holds those same transcripts; never saved.
    pub(crate) heard: HashMap<(Id, usize), Heard>,
    /// The open answer-and-hint panel, where it was drawn, and how far its
    /// content can scroll.
    pub(crate) qpanel: Option<crate::question_panel::QPanel>,
    pub(crate) qpanel_rect: Rect,
    pub(crate) qpanel_max: f32,
    /// The note settings were opened from (by stable note ID, never vec index).
    pub(crate) came: Option<Id>,
    /// The last switch flipped, on its way over.
    pub(crate) flip: Option<(Set, Ease)>,
    pub(crate) side_y: f32,
    pub(crate) side_tall: f32,
    pub(crate) side_w: f32,
    pub(crate) sure: Option<Sure>,
    pub(crate) pad: Option<Pad>,
    /// When the app went out of view.
    left: Option<u64>,
    /// Bytes the notes take up.
    pub(crate) room: u64,
    /// The tablet is in dark mode.
    night: bool,
    told: (bool, bool, bool),
    /// The shell is new and knows none of dark, awake or full screen yet.
    retell: bool,
    /// The page has the whole window: no header, no system bars.
    pub(crate) full: bool,
    /// The colour being mixed.
    pub(crate) hsv: [f32; 3],
    dropper: bool,
    /// Drained by the shell after every frame.
    pub asks: Vec<Ask>,
    pub scene: Scene,
    /// The library's drawer, and how far out it is.
    pub(crate) drawer: bool,
    pub(crate) drawn: Ease,
    /// Test-only count of notes visited while building the drawer counts.
    #[cfg(test)]
    pub(crate) scanned: std::cell::Cell<usize>,
    /// How far the screen has come into view.
    enter: Ease,
    /// How far an opening menu has dropped, and which one it is.
    pub(crate) pop: Ease,
    popped: Option<Menu>,
    /// How far the library's blocks have risen.
    pub(crate) rise: Ease,
    pub(crate) picked: Picked,
    pub(crate) menu: Option<Menu>,
    /// Where menus open: the last tap.
    pub menu_at: [f32; 2],
    pub(crate) typing: Option<Typing>,
    pub(crate) toast: Option<(String, Option<f64>)>,
    /// The photo being taken of a worksheet page.
    scanning: Option<Scan>,
    /// PDF requests the shell is fetching, bound to their destination.
    imports: Vec<Import>,
    /// Each export gets its own file so overlapping saves cannot mix notes.
    exports: u64,
    pub(crate) hits: Vec<(Area, Hit)>,
    /// The button (an index in `hits`) a tap last acted on. The same button
    /// tapped again before the next layout is spent, so it cannot act twice
    /// from one frame; another button with the same `Hit` still acts.
    spent: Option<usize>,
    pub(crate) now: f64,
    pub(crate) camera: Camera,
    pub(crate) scroll_y: f32,
    pub(crate) panel_y: f32,
    /// How tall the library's list and the page panel are.
    pub(crate) tall: f32,
    pub(crate) panel_tall: f32,
    pub(crate) travel: Option<(Camera, Camera, f64)>,
    pub(crate) chrome: Ease,
    pub(crate) chrome_at: Option<f64>,
    pub(crate) dock: Dock,
    pub(crate) aid: Aid,
    pub(crate) focus_fade: Ease,
    pub(crate) faded: Option<usize>,
    pub(crate) hint: Option<(usize, usize)>,
    /// A checker-backed hint on a typed paragraph.
    pub(crate) word_hint: Option<WordHint>,
    /// The dot cue's last answer: the question, the ink and verdict
    /// revisions it was made for, and the steps left. Drawing reuses it
    /// until one of them changes, so a settled question is never rechecked.
    steps_cue: Option<(usize, u32, u32, Option<usize>)>,
    /// The read-only explanation shown for a live handwritten line.
    pub(crate) live_tip: Option<LiveTip>,
    /// The last live tip stage glided into view, so one reveal glides at most once.
    tip_shown: Option<(usize, usize, u8)>,
    /// Wrong-step tips the user explicitly dismissed, keyed by `(note, q, line, text)`
    /// so adaptive auto-open won't pop the same dismissed tip right back up.
    dismissed_tips: std::collections::HashSet<(Id, usize, usize, String)>,
    /// Active single-finger/mouse drag to expand or dismiss a wrong-step tip.
    tip_drag: Option<TipDrag>,
    /// How far the open tip is being pulled: up to 1 down (the next level
    /// shows through), down to -1 up (the tip fades toward closing).
    pub(crate) tip_pull: f32,
    /// Feedback per wrong line, for drawing its highlight and the question
    /// panel without re-running repairs every frame.
    feedback_cache: FeedbackCache,
    /// World rect of each wrong-term tint, keyed by the line's ink
    /// fingerprint and the note's verdict generation, so painting at 120 FPS
    /// does not re-run the glyph match on every frame.
    wrong_rect_cache: WrongRectCache,
    /// Test-only count of wrong-term tint rects matched on a cache miss.
    #[cfg(test)]
    pub(crate) wrong_rect_matches: std::cell::Cell<usize>,
    /// A printed row the writer tapped, awaiting "use as premise": the
    /// question and the row's index in its page's text layer.
    pub(crate) premise_pick: Option<(usize, usize)>,
    /// Whether this session has a reader at all; without one, live lines stay grey.
    pub(crate) reader_seen: bool,
    /// Shell-reported reader state for the AI page, such as a missing bundle.
    pub(crate) reader_note: Option<String>,
    /// The opt-in reader download state. Shells without the download
    /// offer leave this from the local reader instead (see
    /// `reader_available`).
    pub reader_download: ReaderDownload,
    /// A verified bundle was already installed when the current download
    /// started, so cancelling or failing it falls back to that bundle.
    reader_was_installed: bool,
    pub(crate) hint_open: Ease,
    /// When each question was solved, for its closing animation.
    pub(crate) solved: HashMap<usize, f64>,
    pub(crate) live: Option<(i32, Live)>,
    /// The ribbon cache for the live pen stroke, reused by `draw_live`.
    pub(crate) live_ribbon: Option<LiveCache>,
    pub(crate) selection: Option<Selection>,
    pub(crate) clipboard: Vec<Item>,
    /// Where to paste, in page units.
    pub(crate) paste_at: [f32; 2],
    pub(crate) recording: Option<(Id, Option<f64>)>,
    /// Which recording is playing, and since when.
    pub(crate) playing: Option<(usize, f64)>,
    pub(crate) minis: HashMap<(Id, usize), Mini>,
    /// Bytes the page-copy cache retains; bounded in `mini_ink`.
    pub(crate) minis_bytes: usize,
    /// Page-copy cache keys, least recently used first.
    pub(crate) mini_order: crate::lru::Lru<(Id, usize)>,
    /// Finished strokes' shapes by (note, item), rebuilt only on a miss.
    pub(crate) ink_cache: HashMap<(Id, usize), CachedInk>,
    /// Bytes the ink cache retains; bounded in `draw_ink`, not just entries.
    pub(crate) ink_cache_bytes: usize,
    /// Ink cache keys, least recently used first.
    pub(crate) ink_order: crate::lru::Lru<(Id, usize)>,
    /// Note, grown view rect and pixel scale the scene ink was built for.
    /// Panning inside the overscan rect reuses the built layers without a
    /// rebuild or GPU upload; crossing an edge or changing zoom rebuilds.
    pub(crate) ink_view: Option<(Id, Rect, f32)>,
    /// Focus-fade value rendered in the last `draw_ink`, so the final settling
    /// frame always redraws after `focus_fade.moving(now)` flips to false.
    pub(crate) ink_faded: f32,
    /// Each note's name, lowered, kept per name. `Sort::Name` orders by
    /// it, and a library of 2000 notes must not lower every name again on
    /// every frame.
    names: std::cell::RefCell<std::collections::HashMap<Id, (String, std::sync::Arc<str>)>>,
    /// The pointer, the button under it, where it went down, and that
    /// button's index in `hits`.
    pub(crate) pressed: Option<(i32, Hit, f32, f32, usize)>,
    /// The samples of the press in `pressed`, the one that went down first,
    /// kept until it is clear whether it is a tap or a stroke.
    pressed_path: Vec<Pointer>,
    /// Where a line's verdict is drawn on screen, for taps on it.
    pub(crate) verdicts: Vec<Rect>,
    held: Option<(i32, f32, f32, f64)>,
    touches: Touches,
    pinch: Option<PinchRoom>,
    fling: Option<([f32; 2], f64)>,
    pub(crate) last_pen: f64,
    player: Option<Player>,
    pub(crate) store: Option<PathBuf>,
    pub(crate) save_at: Option<f64>,
    shelf_unsaved: bool,
    pub(crate) dirty: bool,
    pub(crate) ink_stale: bool,
    /// Typeset layouts by note, question and line, keyed with the transcript
    /// they were laid out from so a re-read line is laid out again.
    typeset_cache: TypesetCache,
    /// Cache keys, least recently used first, so eviction drops one old
    /// entry at a time instead of the whole cache.
    typeset_order: crate::lru::Lru<(Id, usize, usize)>,
    /// Clean copies being made off the drawing path, and their results.
    exports_pending: usize,
    export_tx: Option<std::sync::mpsc::Sender<ExportDone>>,
    export_rx: Option<std::sync::mpsc::Receiver<ExportDone>>,
    pub(crate) read: crate::read::Scheduler,
    read_cache: crate::reader::Cache,
    reader_queue: VecDeque<crate::read::Job>,
    reader_flight: Option<ReaderFlight>,
    /// True after an in-flight batch is invalidated, cancelled or timed out;
    /// drained into `BatchSink::cancel()` on the next `pump_reader`.
    reader_cancel_pending: bool,
    reader_serial: u64,
    /// Online explaining: provider address, model and whether a key is
    /// stored. The key itself lives only in the shell's secure store.
    pub(crate) explainer: ExplainerSettings,
    /// Unsaved AI-page edits; None means the saved value shows.
    pub(crate) explain_endpoint: Option<String>,
    pub(crate) explain_model: Option<String>,
    /// A newly typed key, held only until the shell confirms it saved.
    pub(crate) explain_key: String,
    /// The origin shown when that key was typed. Save stores a typed key
    /// only for that same origin, however the address changed since.
    explain_key_for: Option<String>,
    /// The last settings mistake, shown on the AI page.
    pub(crate) explainer_error: String,
    pub(crate) explainer_pending: Option<ExplainerPending>,
    /// The settings a save replaced, restored if the shell cannot persist
    /// the new ones, so a failed save keeps the old state.
    pub(crate) explainer_before: Option<ExplainerSettings>,
    /// Bumped whenever the provider settings change, retiring stale replies.
    pub(crate) explainer_gen: u64,
    pub(crate) explain_flight: Option<ExplainFlight>,
    pub(crate) explain_request: Option<ExplainerRequest>,
    pub(crate) explain_serial: u64,
    pub(crate) explain_cache: explainer::Cache,
    /// Live model IDs fetched from `GET {base}/models` for `explain_models_for`.
    pub(crate) explain_models: Vec<String>,
    pub(crate) explain_models_for: String,
    pub(crate) explain_models_loading: bool,
    pub(crate) explain_models_note: String,
    /// The model-list call under way: its id, the address it lists, the
    /// settings generation it was sent under, and when it is given up on.
    pub(crate) explain_models_flight: Option<(u64, String, u64, f64, bool)>,
    pub(crate) explain_models_filter: String,
    /// The model slugs as last drawn, so a tap picks the row it was on even
    /// if a reply changed the list since.
    pub(crate) explain_models_drawn: Vec<String>,
    pub(crate) explain_models_scope: explainer::ModelScope,
    /// How many model rows the AI page lists before "Show more".
    pub(crate) explain_models_limit: usize,
}

/// A clean copy made on a side thread, reported back to the next frame.
enum ExportDone {
    Ready(PathBuf, String),
    Nothing,
    Failed,
}

/// Maximum time a reader batch may remain in flight before core retires it
/// unsure so a crashed or wedged shell worker cannot freeze checking forever.
const READER_FLIGHT_TIMEOUT_SECS: f64 = 90.0;

/// One batch handed to a shell transport, with the one notation its reader
/// declared when it was taken. Every reply row is translated with it.
struct ReaderFlight {
    id: u64,
    job: Option<crate::read::Job>,
    missing: Vec<bool>,
    format: crate::reader::TextFormat,
    premise: Option<String>,
    scaffold: Option<crate::reader::ScaffoldBatch>,
    freeform: bool,
    freeform_blocks: Option<crate::lines::Layout>,
    stated: Vec<Option<String>>,
    deadline: f64,
}

fn line_check(note: &Note, q: usize, l: usize, reader_seen: bool) -> Option<CheckState> {
    let lines = note.lines(q);
    let line = lines.get(l)?;
    if note.questions.get(q).is_some_and(|q| q.script.is_some()) {
        return Some(match line.state {
            State::Right => CheckState::Proven,
            State::Wrong => CheckState::Wrong,
            State::DomainOnly => CheckState::DomainOnly,
            State::Reading => CheckState::Pending,
            State::Unread => CheckState::Pending,
        });
    }
    if let Some(state) = note.line_states().get(&q).and_then(|s| s.get(l)) {
        return Some(match state {
            LineState::Proven
            | LineState::Recovered
            | LineState::Limit { .. }
            | LineState::Derivative { .. }
            | LineState::Trig { .. }
            | LineState::Unit
            | LineState::Application
            | LineState::Integral { .. }
            | LineState::Definite
            | LineState::Improper { .. }
            | LineState::Area
            | LineState::Series { .. }
            | LineState::Discrete
            | LineState::Given
            | LineState::Probability
            | LineState::Stats
            | LineState::LongDivision => CheckState::Proven,
            LineState::Wrong { .. } | LineState::Carried { .. } => CheckState::Wrong,
            LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => CheckState::DomainOnly,
            LineState::Unsupported(_) => CheckState::Uncertain,
            LineState::Premise => CheckState::Context,
        });
    }
    Some(if reader_seen { CheckState::Pending } else { CheckState::Unavailable })
}

/// Whether a script or a saved verdict can make question `q` right or wrong.
pub(crate) fn checkable(note: &Note, q: usize) -> bool {
    note.questions.get(q).is_some_and(|q| q.script.is_some()) || note.line_states().contains_key(&q)
}

/// What is known about one box. `rows` may be the caller's cached grouping
/// of the question; when it is None the question is grouped here.
pub(crate) fn check_state(note: &Note, q: usize, rows: Option<&crate::model::Rows>, reader_seen: bool) -> CheckState {
    // A question that was never drawn has its ids but no groups, so it is
    // grouped here: a box scrolled off the page must keep its mark. A box
    // with no script and no saved verdict is answered from its ids alone.
    let own;
    let rows = match rows {
        Some(rows) if rows.grouped() || !checkable(note, q) => rows,
        _ => {
            own = note.rows(q);
            &own
        }
    };
    if rows.ids.is_empty() {
        return CheckState::NotStarted;
    }
    if note.questions.get(q).is_some_and(|q| q.script.is_some()) {
        let scripted = note.questions[q].script.as_ref().expect("script checked above");
        let lines = note.stamped(q, rows);
        let state = if lines.iter().any(|l| l.state == State::Wrong) {
            State::Wrong
        } else if lines.len() == scripted.lines.len() && lines.iter().all(|l| l.state == State::Right) {
            State::Right
        } else if lines.iter().any(|l| l.state != State::Unread) {
            State::Reading
        } else {
            State::Unread
        };
        return match state {
            State::Right => CheckState::Proven,
            State::Wrong => CheckState::Wrong,
            State::DomainOnly => CheckState::DomainOnly,
            State::Reading => CheckState::Pending,
            State::Unread => CheckState::Pending,
        };
    }
    let Some(states) = note.line_states().get(&q) else {
        return if reader_seen { CheckState::Pending } else { CheckState::Unavailable };
    };
    let mut proven = 0;
    let mut context = 0;
    let mut unsupported = false;
    let mut domain_only = false;
    for state in states.iter().take(rows.groups.len()) {
        match state {
            LineState::Wrong { .. } | LineState::Carried { .. } => return CheckState::Wrong,
            LineState::Unsupported(_) => unsupported = true,
            LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => domain_only = true,
            LineState::Premise => context += 1,
            _ => proven += 1,
        }
    }
    // Box precedence: red over grey over yellow over green.
    if unsupported {
        CheckState::Uncertain
    } else if domain_only {
        CheckState::DomainOnly
    } else if proven > 0 {
        CheckState::Proven
    } else if context > 0 {
        CheckState::Context
    } else {
        CheckState::Pending
    }
}

/// Drops verdicts whose ink is no longer exactly as it was when they were
/// made. An unchanged sibling keeps its marks; the edited question waits
/// for the scheduler to read its live ink again.
fn prune_verdicts(n: &mut Note) -> Vec<usize> {
    if n.line_sigs.is_empty() {
        n.forget_verdicts();
        return Vec::new();
    }
    let keep: Vec<usize> = n
        .line_sigs
        .iter()
        .filter(|(&q, sig)| {
            n.questions.get(q).is_some_and(|question| question.alive) && &crate::read::signature(n, q) == *sig
        })
        .map(|(&q, _)| q)
        .collect();
    n.retain_verdicts(&keep)
}

/// Points queued and in-flight reader jobs at the box now holding the ink
/// they were taken for, matched by stamp and the job line's bounds. A job
/// whose ink moved with the boxing stays honest; one whose ink changed is
/// left for the stamp checks to drop.
fn retarget_jobs(queue: &mut std::collections::VecDeque<crate::read::Job>, flight: &mut Option<ReaderFlight>, note: &Note) {
    let retarget = |job: &mut crate::read::Job| {
        if note.id != job.note {
            return;
        }
        for q in note.alive() {
            let sig = crate::read::signature(note, q);
            if sig.0 == job.stamp && sig.1.contains(&(job.top, job.bottom, job.left, job.right)) {
                job.question = q;
                return;
            }
        }
    };
    for job in queue.iter_mut() {
        retarget(job);
    }
    if let Some(job) = flight.as_mut().and_then(|f| f.job.as_mut()) {
        retarget(job);
    }
}

impl App {
    /// With sample notes and nothing saved.
    pub fn new(w: f32, h: f32, density: f32) -> Self {
        let mut app = App::blank(w, h, density);
        (app.shelf, app.notes) = demo::samples();
        app
    }

    /// An empty shell, with neither samples nor saved notes. `load` fills
    /// this from disk so opening a real library never builds the samples
    /// only to throw them away.
    fn blank(w: f32, h: f32, density: f32) -> Self {
        let mut scene = Scene::new();
        scene.density = density;
        App {
            w,
            h,
            screen: Screen::Library,
            notes: Vec::new(),
            shelf: Shelf::default(),
            section: Section::All,
            tag: None,
            search: String::new(),
            tool: Tool::Pen,
            div_kind: crate::math::DivKind::Bracket,
            focus: None,
            reading: false,
            panel: false,
            can: Can::default(),
            topic: Topic::Ai,
            topic_y: 0.0,
            topic_tall: 0.0,
            progress: crate::progress::History::default(),
            progress_dirty: false,
            progress_attempts: Default::default(),
            progress_help: Default::default(),
            progress_y: 0.0,
            progress_tall: 0.0,
            reading_target: None,
            heard: HashMap::new(),
            qpanel: None,
            qpanel_rect: rect(0.0, 0.0, 0.0, 0.0),
            qpanel_max: 0.0,
            came: None,
            flip: None,
            side_y: 0.0,
            side_tall: 0.0,
            side_w: 0.0,
            sure: None,
            pad: None,
            left: None,
            room: 0,
            night: false,
            told: (false, false, false),
            retell: false,
            full: false,
            hsv: [0.6, 0.8, 1.0],
            dropper: false,
            asks: Vec::new(),
            scene,
            drawer: w >= ROOMY,
            drawn: Ease::at((w >= ROOMY) as u8 as f32),
            #[cfg(test)]
            scanned: std::cell::Cell::new(0),
            enter: Ease::at(1.0),
            pop: Ease::at(1.0),
            popped: None,
            rise: Ease::at(1.0),
            picked: Picked::default(),
            menu: None,
            menu_at: [0.0; 2],
            typing: None,
            toast: None,
            scanning: None,
            imports: Vec::new(),
            exports: 0,
            hits: Vec::new(),
            verdicts: Vec::new(),
            spent: None,
            now: 0.0,
            camera: Camera { x: 0.0, y: 0.0, zoom: 1.0 },
            scroll_y: 0.0,
            panel_y: 0.0,
            tall: 0.0,
            panel_tall: 0.0,
            travel: None,
            chrome: Ease::at(1.0),
            chrome_at: None,
            dock: Dock::new(Tool::Pen),
            aid: Aid::default(),
            focus_fade: Ease::at(0.0),
            faded: None,
            hint: None,
            word_hint: None,
            steps_cue: None,
            live_tip: None,
            tip_shown: None,
            dismissed_tips: std::collections::HashSet::new(),
            tip_drag: None,
            tip_pull: 0.0,
            feedback_cache: ((0, 0, 0), HashMap::new()),
            wrong_rect_cache: ((0, 0, 0), HashMap::new()),
            #[cfg(test)]
            wrong_rect_matches: std::cell::Cell::new(0),
            premise_pick: None,
            reader_seen: false,
            reader_note: None,
            reader_download: ReaderDownload::Off,
            reader_was_installed: false,
            hint_open: Ease::at(0.0),
            solved: HashMap::new(),
            live: None,
            live_ribbon: None,
            selection: None,
            clipboard: Vec::new(),
            paste_at: [0.0; 2],
            recording: None,
            playing: None,
            minis: HashMap::new(),
            minis_bytes: 0,
            mini_order: Default::default(),
            ink_cache: HashMap::new(),
            ink_cache_bytes: 0,
            ink_order: Default::default(),
            ink_view: None,
            ink_faded: 0.0,
            names: Default::default(),
            pressed: None,
            pressed_path: Vec::new(),
            held: None,
            touches: Touches::default(),
            pinch: None,
            fling: None,
            last_pen: -10.0,
            player: None,
            store: None,
            save_at: None,
            shelf_unsaved: false,
            dirty: true,
            ink_stale: true,
            typeset_cache: Default::default(),
            typeset_order: Default::default(),
            exports_pending: 0,
            export_tx: None,
            export_rx: None,
            read: crate::read::Scheduler::new(),
            read_cache: crate::reader::Cache::new(),
            reader_queue: VecDeque::new(),
            reader_flight: None,
            reader_cancel_pending: false,
            reader_serial: 0,
            explainer: ExplainerSettings::default(),
            explain_endpoint: None,
            explain_model: None,
            explain_key: String::new(),
            explain_key_for: None,
            explainer_error: String::new(),
            explainer_pending: None,
            explainer_before: None,
            explainer_gen: 0,
            explain_flight: None,
            explain_request: None,
            explain_serial: 0,
            explain_cache: explainer::Cache::default(),
            explain_models: Vec::new(),
            explain_models_for: String::new(),
            explain_models_loading: false,
            explain_models_note: String::new(),
            explain_models_flight: None,
            explain_models_filter: String::new(),
            explain_models_drawn: Vec::new(),
            explain_models_scope: explainer::ModelScope::Free,
            explain_models_limit: FIRST_MODELS,
        }
    }

    /// Opens the notes kept in `dir`, or starts there with the samples.
    pub fn load(w: f32, h: f32, density: f32, dir: &Path) -> Self {
        let mut app = App::blank(w, h, density);
        match store::load(dir) {
            Ok(Some((shelf, notes, opened))) => {
                (app.shelf, app.notes) = (shelf, notes);
                match opened.shut {
                    0 => {}
                    1 => app.say("1 note wouldn't open. Its file is kept."),
                    n => app.say(&format!("{n} notes wouldn't open. Their files are kept.")),
                }
                // Opening is the one safe moment to collect orphaned
                // picture files: no undo history survives it, so the
                if opened.complete {
                    store::collect_orphans(dir, &app.notes);
                }
            }
            Ok(None) => {
                (app.shelf, app.notes) = demo::samples();
                app.notes.iter_mut().for_each(|n| n.unsaved = true);
                app.shelf_unsaved = true;
            }
            Err(_) => {
                (app.shelf, app.notes) = demo::samples();
                app.say("Notes can't be saved on this device");
                return app;
            }
        }
        app.shelf.kit.tidy();
        // Saved pens feed the same size trays when they are picked.
        for p in &mut app.shelf.prefs.pens {
            p.size = p.size.min(SIZES.len() as u8 - 1);
        }
        // A lost or unreadable library need not lose the writing. Ask the
        // owner to set a screen PIN rather than silently opening orphan locks.
        if app.shelf.prefs.pin.is_none() && app.notes.iter().any(|n| n.locked) {
            app.say("Locked notes have no PIN. Set one in Lock settings.");
        }
        app.progress = crate::progress::load(dir);
        app.store = Some(dir.into());
        app.scene.assets = Some(dir.into());
        app.sweep();
        app.save();
        app
    }

    /// The window's size. It comes again, often unchanged, each time the app
    /// returns to view, so the note keeps its place: the same writing stays
    /// at the top, as large against the window's width as it was. A window
    /// with no size, as while it is minimised, has no place to keep.
    pub fn resize(&mut self, w: f32, h: f32, density: f32) {
        if !(w > 0.0 && h > 0.0) {
            return;
        }
        if (w, h, density) == (self.w, self.h, self.scene.density) {
            return;
        }
        if (w >= ROOMY) != (self.w >= ROOMY) {
            self.drawer = w >= ROOMY;
            self.drawn = Ease::at(self.drawer as u8 as f32);
        }
        let same = (w, h) == (self.w, self.h);
        if !same {
            self.end_travel();
        }
        let (fit, top, c) = (self.fit(), self.head() + MARGIN, self.camera);
        let [x, y] = c.to_world(self.w / 2.0, top);
        (self.w, self.h, self.scene.density) = (w, h, density);
        self.live_ribbon = None;
        self.minis.clear();
        self.minis_bytes = 0;
        self.mini_order.clear();
        if self.note().is_none() {
            self.camera = self.rest();
        } else if !same {
            let zoom = c.zoom * self.fit() / fit;
            self.camera = Camera { x: w / 2.0 - x * zoom, y: top - y * zoom, zoom };
            self.settle_view();
            self.end_travel();
        }
        self.dirty = true;
        self.ink_stale = true;
    }

    pub fn note(&self) -> Option<&Note> {
        match self.screen {
            Screen::Note(i) => Some(&self.notes[i]),
            _ => None,
        }
    }

    pub(crate) fn note_mut(&mut self) -> Option<&mut Note> {
        match self.screen {
            Screen::Note(i) => Some(&mut self.notes[i]),
            _ => None,
        }
    }

    pub fn open(&mut self, i: usize) {
        self.leave();
        self.came = None;
        if self.note().is_none() {
            self.fade_in();
        }
        self.screen = Screen::Note(i);
        if self.reader_active() && self.notes[i].adopt_blank_pages() {
            self.ink_stale = true;
            self.dirty = true;
        }
        let n = &self.notes[i];
        self.solved = n.alive().filter(|&q| n.solved(q)).map(|q| (q, -10.0)).collect();
        if self.reader_active() {
            self.read.reopen(n, self.now);
        }
        self.camera = self.rest();
    }

    /// Out of the settings, back to wherever they were opened from.
    fn leave_for_home(&mut self) {
        match self.came.take().and_then(|id| self.notes.iter().position(|n| n.id == id)) {
            Some(i) if self.notes[i].trashed.is_none() => self.open(i),
            _ => self.go_home(),
        }
    }

    pub(crate) fn open_settings(&mut self, t: Topic) {
        if self.screen != Screen::Settings {
            let from = if let Screen::Note(i) = self.screen { Some(self.notes[i].id) } else { None };
            self.leave();
            self.fade_in();
            self.came = from;
            self.screen = Screen::Settings;
            self.camera = Camera { x: 0.0, y: 0.0, zoom: 1.0 };
        }
        (self.topic, self.topic_y) = (t, 0.0);
        self.measure();
    }

    pub fn go_home(&mut self) {
        self.leave();
        self.fade_in();
        self.came = None;
        self.screen = Screen::Library;
        self.save();
    }

    pub(crate) fn fade_in(&mut self) {
        self.enter = Ease::at(0.0);
        self.enter.go(1.0, self.now, 0.22);
    }

    pub(crate) fn leave(&mut self) {
        self.qpanel = None;
        self.cancel();
        self.cancel_aid();
        // The library and settings keep their header.
        self.full = false;
        // Before the readings go: a line being typed over is compared to them.
        self.stop_typing(true);
        if let Screen::Note(i) = self.screen {
            self.notes[i].forget_verdicts();
        }
        self.stop_recording();
        self.stop_playing();
        self.focus = None;
        self.focus_fade = Ease::at(0.0);
        self.hint = None;
        self.word_hint = None;
        self.steps_cue = None;
        self.live_tip = None;
        self.tip_shown = None;
        self.tip_drag = None;
        self.feedback_cache.1.clear();
        self.wrong_rect_cache.1.clear();
        self.premise_pick = None;
        self.hint_open = Ease::at(0.0);
        self.player = None;
        self.live = None;
        self.live_ribbon = None;
        self.selection = None;
        self.fling = None;
        self.travel = None;
        self.menu = None;
        self.sure = None;
        self.pad = None;
        self.dropper = false;
        self.reading = false;
        self.panel = false;
        self.panel_y = 0.0;
        self.picked = Picked::default();
        self.chrome = Ease::at(1.0);
        self.chrome_at = None;
        self.dock = Dock::new(self.tool);
        self.aid = Aid::default();
        self.pressed = None;
        self.held = None;
        self.touches = Touches::default();
        self.pinch = None;
        self.hits.clear();
        self.spent = None;
        self.ink_cache.clear();
        self.ink_cache_bytes = 0;
        self.ink_order.clear();
        self.ink_view = None;
        self.ink_faded = 0.0;
        self.ink_stale = true;
        self.dirty = true;
        self.invalidate_reader(false);
        self.read.ink_changed(None, self.now);
    }

    /// Shows a short notice. Its time starts with the first frame that has
    /// it: the shell often speaks to an app whose last frame was long ago.
    pub(crate) fn say(&mut self, s: &str) {
        self.toast = Some((s.into(), None));
        self.dirty = true;
    }

    // ---- saving ----

    /// Writes whatever changed. Shells call this before they close.
    pub fn save(&mut self) {
        self.save_at = None;
        let Some(dir) = self.store.clone() else { return };
        let mut failed = false;
        let mut wrote_any = false;
        for n in self.notes.iter_mut().filter(|n| n.unsaved) {
            let err = store::save_note_nosync_dir(&dir, n).is_err();
            n.unsaved = err;
            wrote_any |= !err;
            failed |= err;
        }
        if self.shelf_unsaved {
            let err = store::save_shelf(&dir, &self.shelf).is_err();
            self.shelf_unsaved = err;
            if !err {
                // `save_shelf` already synced the directory.
                wrote_any = false;
            }
            failed |= err;
        }
        if self.progress_dirty {
            self.progress_dirty = crate::progress::save(&dir, &mut self.progress).is_err();
            wrote_any |= !self.progress_dirty;
            failed |= self.progress_dirty;
        }
        if wrote_any {
            store::sync_dir(&dir);
        }
        if failed {
            self.say("Couldn't save. Is the tablet full?");
            self.save_at = Some(self.now + 10.0);
        }
    }

    /// Saves now what a later frame would have saved. For a shell with
    /// nothing on screen: no frame will come.
    pub fn save_pending(&mut self) {
        if self.save_at.is_some() {
            self.save();
        }
    }

    /// Note `i` changed.
    pub(crate) fn touch(&mut self, i: usize) {
        self.notes[i].unsaved = true;
        self.save_at = Some(self.now + 0.8);
        self.dirty = true;
    }

    pub(crate) fn shelf_changed(&mut self) {
        self.live_ribbon = None;
        self.shelf_unsaved = true;
        self.save_at = Some(self.now + 0.8);
        self.dirty = true;
    }

    pub(crate) fn new_id(&mut self) -> Id {
        let dir = self.store.clone();
        loop {
            self.shelf.next += 1;
            if dir.as_ref().is_none_or(|dir| !store::id_taken(dir, self.shelf.next)) {
                break;
            }
        }
        self.shelf_changed();
        self.shelf.next
    }

    // ---- time ----

    /// Advances animations and lays out the next frame.
    pub fn frame(&mut self, now: f64) -> &mut Scene {
        self.now = now;
        self.expire_explain_flight();
        self.expire_reader_flight();
        let note = match self.screen {
            Screen::Note(i) => Some(&self.notes[i]),
            _ => None,
        };
        self.read.frame(note, now);
        self.drain_exports();
        self.play();
        self.hold();
        self.aid_frame();
        if self.save_at.is_some_and(|t| now >= t) {
            self.save();
        }
        if let Some((_, until)) = &mut self.toast {
            if now >= *until.get_or_insert(now + 2.4) {
                self.toast = None;
            }
        }
        let want = (self.dark(), self.shelf.prefs.awake && self.note().is_some(), self.full);
        let retell = std::mem::take(&mut self.retell);
        if retell || want.0 != self.told.0 {
            self.asks.push(Ask::Dark(want.0));
        }
        if retell || want.1 != self.told.1 {
            self.asks.push(Ask::Awake(want.1));
        }
        if retell || want.2 != self.told.2 {
            self.asks.push(Ask::Full(want.2));
        }
        self.told = want;
        if self.playing.is_some() {
            self.ink_stale = true;
        }
        if self.chrome_at.is_some_and(|t| now >= t) {
            self.chrome_at = None;
            self.chrome.go(1.0, now, 0.22);
        }
        if self.hint.is_some() && self.hint_open.to == 0.0 && !self.hint_open.moving(now) {
            self.hint = None;
            self.ink_stale = true;
        }
        if self.word_hint.is_some() && self.hint_open.to == 0.0 && !self.hint_open.moving(now) {
            self.word_hint = None;
        }
        if self.live_tip.is_some() && self.hint_open.to == 0.0 && !self.hint_open.moving(now) {
            self.live_tip = None;
        }
        self.refresh_word_hint();
        if let Some((from, to, start)) = self.travel {
            let k = ((now - start) / 0.38).clamp(0.0, 1.0) as f32;
            let e = 1.0 - (1.0 - k).powi(3);
            let m = |a: f32, b: f32| a + (b - a) * e;
            self.camera = Camera { x: m(from.x, to.x), y: m(from.y, to.y), zoom: m(from.zoom, to.zoom).max(0.1) };
            if k >= 1.0 {
                self.travel = None;
            }
        }
        if let Some((v, last)) = self.fling {
            let dt = (now - last).clamp(0.0, 0.05) as f32;
            let v = v.map(|v| v * (-4.0 * dt).exp());
            self.glide_camera(v[0] * dt, v[1] * dt);
            self.fling = (v[0].hypot(v[1]) > 12.0).then_some((v, now));
        }
        self.dirty = false;
        let typing = matches!(&self.typing, Some(t) if matches!(t.field, Field::Words(..)));
        self.dock.pick.go(place_of(self.tool) as f32, now, 0.34);
        self.dock.up.go(typing as u8 as f32, now, 0.24);
        if typing {
            self.dock.tuck.go(0.0, now, 0.22);
        }
        if self.menu != self.popped {
            if self.popped == Some(Menu::Colors) {
                self.keep_color();
            }
            self.popped = self.menu;
            self.pop = Ease::at(0.0);
            self.pop.go(1.0, now, 0.14);
        }
        self.lay_out();
        if std::mem::take(&mut self.scene.text.spilled) {
            self.ink_stale = true;
            self.lay_out();
        }
        &mut self.scene
    }

    /// Read jobs that are due, drained by the shell after a frame.
    pub fn take_reads(&mut self) -> Vec<crate::read::Job> {
        self.read.take()
    }

    /// Checks the open note's changed lines with this reader. The shell can
    /// pass a local reader here; without one, no handwriting is marked.
    pub fn read_due(&mut self, reader: &mut dyn crate::reader::LineReader) -> bool {
        self.reader_seen = true;
        let jobs = self.read.take();
        let Screen::Note(i) = self.screen else { return false };
        let id = self.notes[i].id;
        let mut questions = Vec::new();
        for job in jobs.iter().filter(|j| j.note == id) {
            if !questions.contains(&job.question) {
                questions.push(job.question);
            }
        }
        let mut read = false;
        for q in questions {
            let note = &self.notes[i];
            let Some(question) = note.questions.get(q) else { continue };
            if !question.alive || question.script.is_some() {
                continue;
            }
            let stamp = crate::read::stamp(note, q);
            let Some(job) = jobs.iter().find(|j| j.note == id && j.question == q && j.stamp == stamp).cloned() else {
                // If a job existed for this question with an older stamp (e.g.
                // the premise changed while queued), requeue so the question
                // is not stranded unread.
                if let Some(stale) = jobs.iter().find(|j| j.note == id && j.question == q) {
                    self.requeue_reader_job(stale);
                }
                continue;
            };
            let outcome = self.read_cache.read_question_with_text(note, q, reader);
            let crate::reader::Outcome { states, texts, answers, reads } = outcome;
            if self.apply_read(&job, states) {
                self.record_handwritten(i, q, &texts);
                self.hear(i, q, texts, answers, reads);
                self.maybe_auto_open_live_tip(q);
                read = true;
            }
        }
        read
    }

    /// Uses a reader's states only if they were made for exactly the ink on
    /// screen now. A late reply for another note or an older derivation is
    /// dropped rather than drawn.
    pub fn apply_read(&mut self, job: &crate::read::Job, states: Vec<LineState>) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        let note = &self.notes[i];
        if note.id != job.note {
            return false;
        }
        let Some(question) = note.questions.get(job.question) else { return false };
        if !question.alive || question.script.is_some() || note.lines(job.question).len() != states.len() || crate::read::stamp(note, job.question) != job.stamp {
            return false;
        }
        let sig = crate::read::signature(note, job.question);
        self.notes[i].line_sigs.insert(job.question, sig);
        self.notes[i].line_texts.remove(&job.question);
        self.notes[i].set_line_states(job.question, states);
        self.verdicts_changed(i, job.question);
        true
    }

    /// Question `q` was just judged. A verdict can settle a question just as
    /// ink does, so the closing animation follows it too.
    pub(crate) fn verdicts_changed(&mut self, i: usize, q: usize) {
        if self.notes[i].questions[q].alive && self.notes[i].solved(q) {
            self.solved.entry(q).or_insert(self.now);
        } else {
            self.solved.remove(&q);
        }
        self.live_tip = None;
        self.ink_stale = true;
        self.dirty = true;
    }

    /// Keeps the transcripts behind the verdicts question `q` now shows.
    pub(crate) fn hear(&mut self, i: usize, q: usize, texts: Vec<String>, answers: Vec<Option<String>>, reads: Vec<crate::reader::Read>) {
        let note = &mut self.notes[i];
        let stamp = crate::read::stamp(note, q);
        note.line_texts.insert(q, texts.clone());
        self.heard.insert((note.id, q), Heard { stamp, texts, answers, reads });
    }

    /// Drops waiting reader work whose ink is no longer on screen. A batch
    /// already out keeps its id until its reply lands, so only one batch is
    /// ever outstanding; a dropped job's lines become eligible again, since
    /// the scheduler already marked them seen. Work for ink that is still
    /// exactly as it was stays queued or in flight, so editing one question
    /// never strands or rereads a settled sibling. On navigation the next
    /// open schedules a fresh check.
    fn invalidate_reader(&mut self, retry: bool) {
        if !retry {
            self.reader_queue.clear();
            if let Some(flight) = &mut self.reader_flight {
                flight.job = None;
                self.reader_cancel_pending = true;
            }
            return;
        }
        let redo: Vec<(crate::model::Id, usize)> = {
            let current = self.note();
            let mut redo = Vec::new();
            let consider = |job: &crate::read::Job, redo: &mut Vec<(crate::model::Id, usize)>| {
                let stale = current.is_none_or(|n| {
                    n.id != job.note
                        || !n.questions.get(job.question).is_some_and(|q| q.alive && q.script.is_none())
                        || crate::read::stamp(n, job.question) != job.stamp
                });
                if stale {
                    redo.push((job.note, job.question));
                }
            };
            for job in &self.reader_queue {
                consider(job, &mut redo);
            }
            if let Some(job) = self.reader_flight.as_ref().and_then(|f| f.job.as_ref()) {
                consider(job, &mut redo);
            }
            redo
        };
        let mut at = 0;
        while at < self.reader_queue.len() {
            let job = &self.reader_queue[at];
            if redo.contains(&(job.note, job.question)) {
                let job = self.reader_queue.remove(at).expect("queued job");
                self.read.retry_question(&job);
            } else {
                at += 1;
            }
        }
        if let Some(flight) = &mut self.reader_flight {
            if flight.job.as_ref().is_some_and(|job| redo.contains(&(job.note, job.question))) {
                let job = flight.job.take().expect("the batch in flight");
                self.read.retry_question(&job);
                self.reader_cancel_pending = true;
            }
        }
    }

    /// Retires an unresponsive reader batch once its deadline passes so a
    /// wedged or panicked worker cannot block checking for the rest of the
    /// session.
    fn expire_reader_flight(&mut self) {
        let Some(id) = self
            .reader_flight
            .as_ref()
            .filter(|f| self.now >= f.deadline)
            .map(|f| f.id)
        else {
            return;
        };
        self.reader_cancel_pending = true;
        let _ = self.finish_reader_batch(id, Vec::new());
        self.dirty = true;
    }

    /// Records what the shell's reader is doing, for the AI page. Setting
    /// the same note again changes nothing and schedules no wake.
    /// The shell-reported reader note shown on the AI page, if any.
    pub fn reader_note(&self) -> Option<&str> {
        self.reader_note.as_deref()
    }

    pub fn set_reader_note(&mut self, note: Option<String>) {
        if self.reader_note != note {
            self.reader_note = note;
            self.dirty = true;
        }
    }

    /// The shell has a handwriting worker. Report it before opening notes
    /// so saved ink gets checked without waiting for another stroke. A
    /// shell with a locally configured reader (desktop, the test fixture)
    /// is ready from here; the download offer decides for itself from
    /// `set_reader_installed` instead.
    /// A writer who turned reading off finds it still off.
    pub fn reader_available(&mut self) {
        if self.reader_download == ReaderDownload::Off {
            self.reader_download = if self.shelf.prefs.reader_on { ReaderDownload::Ready } else { ReaderDownload::Disabled };
        }
        self.reader_seen = self.reader_download != ReaderDownload::Disabled;
    }

    /// Whether no batch may leave: the writer turned reading off, or a
    /// download-capable shell has no installed bundle yet.
    fn reader_off(&self) -> bool {
        self.reader_download == ReaderDownload::Disabled || (self.can.reader_download && !self.reader_active())
    }

    /// Whether handwritten lines may be handed to a reader now. On a
    /// download-capable shell that is a ready bundle, or the previous
    /// bundle while its replacement downloads; everywhere else it is
    /// whether a reader has been reported at all.
    pub fn reader_active(&self) -> bool {
        if self.can.reader_download {
            self.reader_download == ReaderDownload::Ready
                || (matches!(self.reader_download, ReaderDownload::Downloading(_)) && self.reader_was_installed)
        } else {
            self.reader_seen
        }
    }

    /// Drops every reader verdict and queued read, so lines go grey at
    /// once. Notes themselves are never touched.
    fn reader_cleared(&mut self) {
        for n in &mut self.notes {
            n.forget_verdicts();
        }
        self.read_cache = crate::reader::Cache::new();
        self.heard.clear();
        self.invalidate_reader(false);
        // Clear any stuck in-flight batch on disable/delete so re-enabling
        // or re-downloading the reader starts cleanly without waiting on a
        // reply that may never arrive.
        if self.reader_flight.take().is_some() {
            self.reader_cancel_pending = true;
        }
        self.live_tip = None;
        self.dirty = true;
    }

    /// Queues the open (or came-from) note for a fresh read, for the
    /// moment a reader becomes ready or is turned back on.
    fn reader_reopen(&mut self) {
        let at = match self.screen {
            Screen::Note(i) => Some(i),
            _ => self.came.and_then(|id| self.notes.iter().position(|n| n.id == id)),
        };
        if let Some(i) = at {
            if i < self.notes.len() {
                if self.notes[i].adopt_blank_pages() {
                    self.ink_stale = true;
                    self.dirty = true;
                }
                let n = &self.notes[i];
                self.read.reopen(n, self.now);
            }
        }
    }

    /// The shell reports whether a verified bundle is installed, as on
    /// launch or a manual provisioning. A download already in flight
    /// keeps its say until it ends.
    pub fn set_reader_installed(&mut self, installed: bool) {
        if matches!(self.reader_download, ReaderDownload::Downloading(_)) {
            return;
        }
        if installed {
            if self.shelf.prefs.reader_on {
                self.reader_download = ReaderDownload::Ready;
                self.reader_seen = true;
                self.reader_reopen();
            } else {
                self.reader_download = ReaderDownload::Disabled;
                self.reader_seen = false;
            }
        } else {
            self.reader_download = ReaderDownload::Off;
            self.reader_seen = false;
        }
        self.dirty = true;
    }

    /// Asks the shell to download the reader bundle. A second ask while
    /// one is already running changes nothing.
    pub fn start_reader_download(&mut self) {
        if matches!(self.reader_download, ReaderDownload::Downloading(_)) {
            return;
        }
        self.reader_was_installed = matches!(
            self.reader_download,
            ReaderDownload::Ready | ReaderDownload::Disabled
        );
        self.reader_download = ReaderDownload::Downloading(0);
        self.asks.push(Ask::ReaderDownload);
        self.dirty = true;
    }

    /// The shell's download progress, in whole percent past 100 clamped.
    pub fn reader_download_progress(&mut self, percent: u8) {
        let percent = percent.min(100);
        if let ReaderDownload::Downloading(at) = self.reader_download {
            if percent != at {
                self.reader_download = ReaderDownload::Downloading(percent);
                self.dirty = true;
            }
        }
    }

    /// How a reader download ended, as the shell reports it: 0 installed
    /// and verified, 1 failed, 2 cancelled. A failure or cancellation
    /// keeps whatever bundle was installed before, and a cancelled
    /// download the writer already gave up on is simply ignored.
    pub fn reader_download_ended(&mut self, code: u8, message: &str) {
        match code {
            0 => {
                self.reader_download = ReaderDownload::Ready;
                self.reader_was_installed = true;
                self.reader_seen = true;
                if !self.shelf.prefs.reader_on {
                    self.shelf.prefs.reader_on = true;
                    self.shelf_changed();
                }
                self.reader_reopen();
            }
            2 => {
                if matches!(self.reader_download, ReaderDownload::Downloading(_)) {
                    self.reader_download = if self.reader_was_installed {
                        if self.shelf.prefs.reader_on {
                            ReaderDownload::Ready
                        } else {
                            ReaderDownload::Disabled
                        }
                    } else {
                        ReaderDownload::Off
                    };
                    self.reader_seen = self.reader_download == ReaderDownload::Ready;
                }
            }
            _ => {
                let message = if message.trim().is_empty() {
                    "The reader download failed. Nothing was changed."
                } else {
                    message
                };
                if matches!(self.reader_download, ReaderDownload::Downloading(_)) {
                    if self.reader_was_installed {
                        self.reader_download = if self.shelf.prefs.reader_on {
                            ReaderDownload::Ready
                        } else {
                            ReaderDownload::Disabled
                        };
                        self.reader_seen = self.reader_download == ReaderDownload::Ready;
                    } else {
                        self.reader_download = ReaderDownload::Failed(message.to_string());
                        self.reader_seen = false;
                    }
                }
                self.reader_note = Some(message.to_string());
            }
        }
        self.dirty = true;
    }

    /// Gives up on the download in flight, back to whatever was installed
    /// before it. The shell confirms the stop; a late arrival that still
    /// finished installs honestly as ready.
    pub fn cancel_reader_download(&mut self) {
        if !matches!(self.reader_download, ReaderDownload::Downloading(_)) {
            return;
        }
        self.reader_download = if self.reader_was_installed {
            if self.shelf.prefs.reader_on {
                ReaderDownload::Ready
            } else {
                ReaderDownload::Disabled
            }
        } else {
            ReaderDownload::Off
        };
        self.reader_seen = self.reader_download == ReaderDownload::Ready;
        self.asks.push(Ask::ReaderDownloadCancel);
        self.dirty = true;
    }

    /// Turns reading off but keeps the downloaded files. Lines go grey
    /// and the shell is told to release the reader session.
    pub fn disable_reader(&mut self) {
        if self.reader_download != ReaderDownload::Ready {
            return;
        }
        self.reader_download = ReaderDownload::Disabled;
        self.reader_seen = false;
        self.shelf.prefs.reader_on = false;
        self.shelf_changed();
        self.reader_cleared();
        self.asks.push(Ask::ReaderEnabled(false));
    }

    /// Turns reading back on with the files already downloaded.
    pub fn enable_reader(&mut self) {
        if self.reader_download != ReaderDownload::Disabled {
            return;
        }
        self.reader_download = ReaderDownload::Ready;
        self.reader_seen = true;
        self.shelf.prefs.reader_on = true;
        self.shelf_changed();
        self.asks.push(Ask::ReaderEnabled(true));
        self.reader_reopen();
        self.dirty = true;
    }

    /// Deletes the downloaded reader files and turns reading off. Notes
    /// are never touched, and typed checking is unaffected.
    pub fn delete_reader(&mut self) {
        self.reader_download = ReaderDownload::Off;
        self.reader_was_installed = false;
        self.reader_seen = false;
        self.reader_note = None;
        self.shelf.prefs.reader_on = true;
        self.shelf_changed();
        self.reader_cleared();
        self.asks.push(Ask::ReaderDelete);
    }

    /// Takes one settled question for a caller that answers with exact-format
    /// transcripts. A shell transport goes through `pump_reader`, which uses
    /// the one format its sink declares. Queued and in-flight work never
    /// schedules a wake.
    pub fn take_reader_batch(&mut self) -> Option<crate::reader::Batch> {
        self.take_reader_batch_in(crate::reader::TextFormat::Exact)
    }

    fn take_reader_batch_in(&mut self, format: crate::reader::TextFormat) -> Option<crate::reader::Batch> {
        // Nothing leaves while reading is off, or on a download-capable
        // shell until an installed bundle says so; due jobs stay queued
        // for the ready moment.
        if self.reader_off() {
            return None;
        }
        if !self.can.reader_download {
            self.reader_seen = true;
        }
        let current = match self.screen {
            Screen::Note(i) => Some(self.notes[i].id),
            _ => None,
        };
        for job in self.read.take() {
            if Some(job.note) != current {
                continue;
            }
            if let Some(at) = self
                .reader_queue
                .iter()
                .position(|j| j.note == job.note && j.question == job.question)
            {
                self.reader_queue.remove(at);
            }
            self.reader_queue.push_back(job);
        }
        self.expire_reader_flight();
        if self.reader_flight.is_some() {
            return None;
        }
        loop {
            let job = self.reader_queue.pop_front()?;
            let Screen::Note(i) = self.screen else { continue };
            let note = &self.notes[i];
            if note.id != job.note {
                continue;
            }
            let Some(question) = note.questions.get(job.question) else { continue };
            if !question.alive || question.script.is_some() {
                continue;
            }
            if crate::read::stamp(note, job.question) != job.stamp {
                // The ink moved after this job was queued, for example mid
                // grab. Its lines were already marked seen, so read the
                // question again once it rests, even if the ink comes back
                // to exactly where it was and no edit is recorded.
                self.requeue_reader_job(&job);
                continue;
            }
            let (lines, scaffold, freeform_blocks, stated) = match crate::reader::scaffold_batch(note, job.question) {
                Some((cell_inputs, scaffold)) => (cell_inputs, Some(scaffold), None, Vec::new()),
                None => {
                    let Some((lines, blocks)) = crate::reader::inputs_and_blocks(note, job.question) else { continue };
                    (lines, None, blocks, note.stated(job.question))
                }
            };
            let missing: Vec<bool> = lines.iter().map(|l| l.is_none()).collect();
            self.reader_serial = self.reader_serial.wrapping_add(1);
            let id = self.reader_serial;
            let freeform = question.auto;
            let premise = if freeform { None } else { note.premise_text(job.question).map(str::to_owned) };
            self.reader_flight = Some(ReaderFlight {
                id,
                job: Some(job.clone()),
                missing,
                format,
                premise: premise.clone(),
                scaffold: scaffold.clone(),
                freeform,
                freeform_blocks: freeform_blocks.clone(),
                stated: stated.clone(),
                deadline: self.now + READER_FLIGHT_TIMEOUT_SECS,
            });
            return Some(crate::reader::Batch { id, lines, premise, scaffold, freeform, freeform_blocks, stated });
        }
    }

    /// Hands settled questions to a shell transport, one batch at a time.
    /// A refused batch is retired as unsure so the next one can be taken;
    /// the transport never chooses a verdict, only whether it can accept work.
    pub fn pump_reader(&mut self, sink: &dyn crate::reader::BatchSink) {
        if std::mem::take(&mut self.reader_cancel_pending) {
            sink.cancel();
        }
        let format = sink.format();
        while let Some(batch) = self.take_reader_batch_in(format) {
            let id = batch.id;
            if sink.send(batch) {
                break;
            }
            self.finish_reader_batch(id, Vec::new());
        }
    }

    /// Delivers one batch's reads. Only a reply for the batch now in flight,
    /// on exactly the ink it was taken for, can mark lines, and core's
    /// checker decides every verdict from the transcripts. The checking
    /// itself runs here, on the caller's thread; a shell that has a reader
    /// worker should run [`crate::reader::outcome_from_batch_cached`] there
    /// instead and deliver the outcome with `apply_checked_batch`, so this
    /// thread never waits on the checker.
    pub fn finish_reader_batch(&mut self, id: u64, mut reads: Vec<crate::reader::Read>) -> bool {
        let Some(flight) = self.reader_flight.as_ref().filter(|flight| flight.id == id) else {
            return false;
        };
        let (missing, format, premise, scaffold, freeform, freeform_blocks, stated) = (
            flight.missing.clone(),
            flight.format,
            flight.premise.clone(),
            flight.scaffold.clone(),
            flight.freeform,
            flight.freeform_blocks.clone(),
            flight.stated.clone(),
        );
        if reads.len() != missing.len() {
            reads = vec![crate::reader::Read::unsure(); missing.len()];
        } else {
            for (read, miss) in reads.iter_mut().zip(&missing) {
                if *miss {
                    *read = crate::reader::Read::unsure();
                }
            }
        }
        // A scaffold question is judged cell by cell (CHK-10); every other
        // question goes through the derivation, with its accepted premise and
        // the lines the writer typed.
        let outcome = match scaffold {
            Some(scaffold) => crate::reader::scaffold_outcome(&reads, format, &scaffold),
            None => crate::reader::outcome_with_options_and_blocks_cached(
                &crate::reader::with_stated(&reads, format, &stated),
                crate::reader::TextFormat::Exact,
                &mut crate::check::CheckCache::new(),
                premise.as_deref(),
                freeform,
                freeform_blocks.as_ref(),
            ),
        };
        self.apply_checked_batch(id, outcome)
    }

    /// Applies states a reader worker already checked for the batch now in
    /// flight. This is the cheap half of `finish_reader_batch` — the stamp
    /// check and the insert — so it is safe on the UI thread: the expensive
    /// checking happened off-thread in
    /// [`crate::reader::outcome_from_reads_cached`]. A checked reply for
    /// ink that changed while it was being checked is dropped exactly as a
    /// late read is, and the question is queued to be read again once its
    /// ink rests. The batch stays in flight until its checked reply lands
    /// (or is dropped), so only one batch is ever outstanding, and queued
    /// or in-flight checking schedules no wake: the shell's reply event is
    /// what wakes the app.
    pub fn apply_checked_batch(&mut self, id: u64, outcome: crate::reader::Outcome) -> bool {
        if self.reader_flight.as_ref().is_none_or(|flight| flight.id != id) {
            return false;
        }
        // A reply landing after the reader was turned off or deleted
        // marks nothing; its flight still ends here.
        if self.reader_off() {
            self.reader_flight = None;
            return false;
        }
        let ReaderFlight { job, stated, scaffold, .. } = self.reader_flight.take().expect("the batch in flight");
        let Some(job) = job else { return false };
        // A line typed over, or cleared, since the batch was taken: these
        // verdicts were made without it.
        if scaffold.is_none() && self.note().is_some_and(|n| n.id == job.note && n.stated(job.question) != stated) {
            self.requeue_reader_job(&job);
            return false;
        }
        let crate::reader::Outcome { states, texts, answers, reads } = outcome;
        if self.apply_read(&job, states) {
            if let Screen::Note(i) = self.screen {
                self.record_handwritten(i, job.question, &texts);
                self.hear(i, job.question, texts, answers, reads);
                self.maybe_auto_open_live_tip(job.question);
            }
            true
        } else {
            self.requeue_reader_job(&job);
            false
        }
    }

    /// A job dropped because its question's ink no longer matches is read
    /// again after the pause. Only a live, unscripted question on the open
    /// note is retried; other notes recheck when they are next opened.
    fn requeue_reader_job(&mut self, job: &crate::read::Job) {
        let Screen::Note(i) = self.screen else { return };
        let note = &self.notes[i];
        if note.id != job.note || !note.questions.get(job.question).is_some_and(|q| q.alive && q.script.is_none()) {
            return;
        }
        self.read.retry_question(job);
        self.read.ink_changed(Some(note), self.now);
    }

    /// How long a line must rest before it is read.
    pub fn set_read_pause(&mut self, seconds: f64) {
        self.read.set_pause(seconds);
    }

    /// When the next frame is due. None means nothing will change until input.
    pub fn wake(&self) -> Option<f64> {
        let t = self.now;
        let moving = self.dirty
            || self.chrome.moving(t)
            || self.dock.moving(t)
            || self.drawn.moving(t)
            || self.enter.moving(t)
            || self.pop.moving(t)
            || self.rise.moving(t)
            || self.flip.is_some_and(|f| f.1.moving(t))
            || self.focus_fade.moving(t)
            || self.hint_open.moving(t)
            || ((self.hint.is_some() || self.word_hint.is_some() || self.live_tip.is_some()) && self.hint_open.to == 0.0)
            || self.aid.moving()
            || self.travel.is_some()
            || self.fling.is_some()
            || self.solved.values().any(|s| t < s + 1.2)
            || self.player.as_ref().is_some_and(|p| p.writing.is_some());
        if moving {
            return Some(t);
        }
        let still = match &self.live {
            Some((_, Live::Draw { still, held: false, .. })) if self.shelf.prefs.tidy => Some(still.2 + HOLD),
            _ => None,
        };
        [
            self.chrome_at,
            self.player.as_ref().map(|p| p.at),
            self.held.map(|h| h.3 + HOLD),
            still.filter(|s| *s > t && s.is_finite()),
            self.toast.as_ref().and_then(|t| t.1),
            self.save_at,
            self.aid.wake(),
            // The clock on a recording ticks, and ink comes back as one plays.
            (self.exports_pending > 0).then_some(t + 0.05),
            self.recording.and_then(|(_, s)| s.map(|s| s + (t - s).floor() + 1.0)),
            self.playing.map(|(_, s)| s + ((t - s) * 4.0).floor() / 4.0 + 0.25),
            self.read.due(),
            // A flight the shell never answers ends at its deadline, so the
            // app wakes for it even though nothing moves meanwhile.
            self.explain_flight.as_ref().map(|f| f.deadline),
            self.explain_models_flight.as_ref().map(|f| f.3),
        ]
        .into_iter()
        .flatten()
        .reduce(f64::min)
    }

    fn lay_out(&mut self) {
        self.hits.clear();
        self.verdicts.clear();
        self.spent = None;
        let d = self.scene.density;
        self.scene.ui.clear(d, true);
        self.scene.pictures.clear();
        self.scene.ui_pictures.clear();
        match self.screen {
            Screen::Library => self.draw_library(),
            Screen::Settings => self.draw_settings(),
            Screen::Progress => self.draw_progress(),
            Screen::Note(_) => {
                self.draw_note();
                self.draw_question_panel();
            }
        }
        self.draw_menu();
        self.draw_dialog();
        self.draw_sure();
        self.draw_pad();
        self.draw_toast();
        self.draw_press();
        if self.enter.moving(self.now) {
            let c = alpha(BASE, 1.0 - self.enter.now(self.now));
            self.scene.ui.fill(rect(0.0, 0.0, self.w, self.h), c);
        }
        if self.dark() {
            let s = &mut self.scene;
            s.ui.dim();
            // On a note's page these are the page.
            if !matches!(self.screen, Screen::Note(_)) {
                s.under.dim();
                s.mid.dim();
            }
        }
    }

    pub(crate) fn dark(&self) -> bool {
        match self.shelf.prefs.theme {
            Theme::Light => false,
            Theme::Dark => true,
            Theme::Tablet => self.night,
        }
    }

    /// A shell has a new surface or window (an Android activity made again,
    /// a desktop window opened). It starts out not knowing dark, awake or
    /// full screen, so the next frame says all three again.
    pub fn shell_attached(&mut self) {
        self.retell = true;
        self.dirty = true;
    }

    /// The shell's window entered or left full screen by itself (the
    /// system's own control), so the app follows instead of asking again.
    pub fn shell_full(&mut self, on: bool) {
        // An ask still on its way is not a change by the system.
        if self.retell || self.told.2 != self.full {
            return;
        }
        if on != self.full {
            self.set_full(on);
        }
        self.told.2 = on;
    }

    /// F11 on a desktop: full screen on or off, in a note.
    pub fn toggle_full(&mut self) {
        if self.note().is_some() {
            self.set_full(!self.full);
        }
    }

    /// Gives the page the whole window, or brings the header and the
    /// system's bars back.
    pub(crate) fn set_full(&mut self, on: bool) {
        let head = self.head();
        (self.full, self.panel, self.menu) = (on, false, None);
        self.chrome.go(1.0, self.now, 0.2);
        // What was just under the header stays at the top, not behind it. A
        // stroke being drawn keeps the page still under the pen.
        if self.note().is_some() && self.live.as_ref().is_none_or(|l| l.0 < 0) {
            self.end_travel();
            self.camera.y += self.head() - head;
            self.settle_view();
        }
        self.ink_stale = true;
        self.dirty = true;
    }

    /// The tablet went into dark mode, or came out of it.
    pub fn set_night(&mut self, on: bool) {
        self.night = on;
        self.dirty = true;
    }

    /// Shades whatever is under the finger.
    fn draw_press(&mut self) {
        let Some((_, h, x, y, _)) = self.pressed else { return };
        // Notes in the grid pop out instead.
        // A tip on the page follows the finger instead of greying under it.
        if matches!(h, Hit::Chrome | Hit::Dismiss | Hit::Line(..) | Hit::Hue | Hit::Shade | Hit::Weight | Hit::LiveTipCard(..) | Hit::LiveTipGhost(..)) || matches!(h, Hit::Card(_)) && self.shelf.view == View::Grid {
            return;
        }
        if let Some((Area::Box(r), _)) = self.hits.iter().rev().find(|(a, _)| a.has(x, y)) {
            let c = alpha(TEXT, 0.08);
            self.scene.ui.round(*r, (r.w.min(r.h) / 2.0).min(16.0), 0.0, c, c);
        }
    }

    pub(crate) fn hit(&mut self, r: Rect, h: Hit) {
        self.hits.push((Area::Box(r), h));
    }

    /// How many things can be tapped so far.
    pub(crate) fn hits_now(&self) -> usize {
        self.hits.len()
    }

    /// Takes back all but the first `keep`.
    pub(crate) fn forget_hits(&mut self, keep: usize) {
        self.hits.truncate(keep);
    }

    /// Somewhere to tap to get this, if it's on screen.
    pub fn place(&self, h: Hit) -> Option<[f32; 2]> {
        self.hits.iter().enumerate().find_map(|(k, (a, o))| match a {
            Area::Box(r) if *o == h => {
                let (x, y) = (r.x + r.w / 2.0, r.y + r.h / 2.0);
                // Not if something else is on top.
                self.hits[k + 1..].iter().all(|(a, _)| !a.has(x, y)).then_some([x, y])
            }
            _ => None,
        })
    }

    pub(crate) fn hit_hex(&mut self, p: [[f32; 2]; 6], h: Hit) {
        self.hits.push((Area::Hex(p), h));
    }

    // ---- input ----

    pub fn pointer(&mut self, p: &Pointer) {
        self.now = self.now.max(p.time);
        let finger = p.kind == Kind::Finger;
        if finger && p.phase != Phase::Cancel && self.pinch.is_some_and(|pinch| pinch.drained) {
            // Consume the rest of this contact sequence, including any
            // new fingers, until the last finger leaves the page.
            match p.phase {
                Phase::Down => self.touch_down(p),
                Phase::Up => self.touch_up(p),
                _ => {}
            }
            return;
        }
        if p.phase == Phase::Down && !finger && self.pinch.is_some() {
            // The pen takes over even on a line that first waits to see
            // whether the contact is a tap or a stroke.
            self.forget_touches();
            self.dirty = true;
        }
        if p.phase == Phase::Down && !finger {
            self.forget_palm(p.id);
        }
        if self.aid_pointer(p) {
            return;
        }
        match p.phase {
            Phase::Down => {
                self.down(p);
                if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.dock.low = self.under_dock(p.x, p.y);
                    if self.dock.low {
                        self.dock.tuck.go(1.0, self.now, 0.16);
                    }
                }
            }
            Phase::Move => {
                let far = |x: f32, y: f32, d: f32| (p.x - x).hypot(p.y - y) > d;
                if let Some((_, h @ (Hit::Hue | Hit::Shade | Hit::Weight), ..)) = self.pressed.filter(|h| h.0 == p.id) {
                    return self.slide_on(h, p.x, p.y);
                }
                // A stroke that starts inside a line is writing, not a tap
                // that wandered, whether or not the line has a verdict yet:
                // the reader marks a line as soon as the hand pauses, and
                // the next stroke of that line, or a correction to it, must
                // still land. While the press could still become either,
                // keep its path, so once it moves like a stroke it can begin
                // where the pointer came down. A tap that stays put still
                // opens the line's feedback.
                let pressed = self.pressed.filter(|h| h.0 == p.id).map(|h| (h.1, h.2, h.3));
                let write = pressed.is_some_and(|(h, ..)| self.press_may_write(h, p.kind));
                if write {
                    self.pressed_path.push(*p);
                }
                if pressed.is_some_and(|(h, x, y)| far(x, y, self.tap_slop(h, p.kind))) {
                    self.pressed = None;
                    self.dirty = true;
                    if write {
                        self.write_press();
                    }
                }
                if self.held.is_some_and(|(id, x, y, _)| id == p.id && far(x, y, 10.0)) {
                    self.held = None;
                }
                if self.handle_tip_drag(p) {
                    return;
                }
                if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    let was_low = self.dock.low;
                    self.dock.low |= self.under_dock(p.x, p.y);
                    if self.dock.low && !was_low {
                        self.dock.tuck.go(1.0, self.now, 0.16);
                    }
                    self.extend(p);
                } else if self.pressed.is_none_or(|h| h.0 != p.id) {
                    self.touch_move(p);
                }
            }
            Phase::Up => {
                self.held = None;
                let dragged_tip = self.tip_drag.is_some_and(|td| {
                    td.id == p.id
                        && (td.moved
                            || (td.start_reveal.is_some()
                                && td.from_card
                                && self.pressed.is_none_or(|h| h.0 != p.id)))
                });
                if self.tip_drag.is_some_and(|td| td.id == p.id) {
                    self.tip_drag = None;
                    self.tip_pull = 0.0;
                    self.dirty = true;
                }
                if dragged_tip {
                    self.pressed = None;
                    self.touches = Touches::default();
                    return;
                }
                if finger && self.pinch.is_some() {
                    self.pressed = None;
                    self.touch_up(p);
                } else if self.pressed.is_some_and(|(id, h, x, y, _)| id == p.id && self.press_is_ink(h, [x, y], p)) {
                    self.pressed = None;
                    self.touches = Touches::default();
                    self.pinch = None;
                    self.write_press();
                    self.lift(p);
                } else if let Some((_, h, _, _, k)) = self.pressed.filter(|h| h.0 == p.id) {
                    self.pressed = None;
                    if finger && self.touches.most > 1 && matches!(h, Hit::ExplainSend | Hit::ExplainCancel) {
                        // Consent controls require a single-finger tap.
                        self.touches.tapped = true;
                        self.touch_up(p);
                        return;
                    }
                    self.touches = Touches::default();
                    self.pinch = None;
                    match h {
                        Hit::Hue | Hit::Shade => return self.mixed(),
                        Hit::Weight => return self.shelf_changed(),
                        _ => {}
                    }
                    // This button already acted before the layout changed:
                    // deliver its tap once, not again.
                    if self.spent != Some(k) {
                        self.spent = Some(k);
                        self.tap(h);
                    }
                } else if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.lift(p);
                } else {
                    self.touch_up(p);
                }
            }
            Phase::Cancel => {
                // Scope cancellation to `p.id` so Android palm rejection
                // (`ACTION_POINTER_UP | FLAG_CANCELED` on a palm finger)
                // never aborts an active stylus stroke on another pointer ID.
                self.dirty = true;
                if self.pressed.is_some_and(|h| h.0 == p.id) {
                    self.pressed = None;
                    self.pressed_path.clear();
                }
                if self.held.is_some_and(|h| h.0 == p.id) {
                    self.held = None;
                }
                if self.tip_drag.is_some_and(|td| td.id == p.id) {
                    self.tip_drag = None;
                    self.tip_pull = 0.0;
                }
                if let Some(pos) = self.touches.down.iter().position(|d| d.0 == p.id) {
                    self.touches.down.remove(pos);
                    let empty = self.touches.down.is_empty();
                    if empty {
                        self.touches = Touches::default();
                    }
                    if self.pinch.is_some_and(|pr| pr.ids.contains(&p.id)) {
                        self.pinch = if empty {
                            None
                        } else {
                            self.pinch.map(|pr| PinchRoom { claimed: false, drained: true, extra: 0.0, ..pr })
                        };
                    }
                }
                self.drop_plot_pointer(p.id);
                if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.cancel();
                }
            }
        }
        if !finger {
            self.last_pen = self.now;
        }
    }

    /// True when a pointer of `kind` writes or erases ink on the page, matching
    /// `App::begin`'s tool resolution (including stylus eraser/button overrides).
    fn pointer_writes_ink(&self, kind: Kind) -> bool {
        if self.reading || (kind == Kind::Finger && !self.shelf.kit.finger) {
            return false;
        }
        let tool = self.tool_of(kind);
        matches!(tool, Tool::Pen | Tool::Marker | Tool::Eraser)
            || (tool == Tool::Shape && self.shelf.kit.shape == Shape::Any)
    }

    fn tool_of(&self, kind: Kind) -> Tool {
        match (kind, self.shelf.prefs.button) {
            (Kind::Eraser, _) | (Kind::Button, crate::settings::Button::Erase) => Tool::Eraser,
            (Kind::Button, crate::settings::Button::Select) => Tool::Lasso,
            (Kind::Button, crate::settings::Button::Highlight) => Tool::Marker,
            _ => self.tool,
        }
    }

    /// Whether a press on `h` can still turn into ink or rubbing out.
    fn press_may_write(&self, h: Hit, kind: Kind) -> bool {
        if !self.pointer_writes_ink(kind) {
            return false;
        }
        match h {
            // A typeset line hides its ink, so there is nothing to add to.
            Hit::LiveStep(q, l) => !self.shows_typeset(q, l),
            Hit::LiveFix(..) | Hit::PrintLine(..) => true,
            _ => false,
        }
    }

    /// How far a press on `h` may wander and still be a tap. Where writing
    /// goes it is only a hand's tremble: a minus or a small exponent is a
    /// few dp long, and the pen draws it like any other stroke.
    fn tap_slop(&self, h: Hit, kind: Kind) -> f32 {
        match kind {
            _ if matches!(h, Hit::LiveFix(..) | Hit::PrintLine(..)) || !self.press_may_write(h, kind) => 18.0,
            Kind::Finger => 8.0,
            _ => 4.0,
        }
    }

    /// Whether the press on `h` that `p` now lifts was ink all along: a
    /// decimal point or the dot of an i beside a line's ink. Only a tap on
    /// the ink itself, or on the line's verdict, asks for its feedback, and
    /// an eraser never asks.
    fn press_is_ink(&self, h: Hit, [x, y]: [f32; 2], p: &Pointer) -> bool {
        if !self.press_may_write(h, p.kind) || matches!(h, Hit::LiveFix(..)) {
            return false;
        }
        if (p.x - x).hypot(p.y - y) > self.tap_slop(h, p.kind) {
            return true;
        }
        // On print, only a dot beside handwriting is more of that writing. A
        // typeset line hides its ink, so there is none to add to.
        let line = self.hits.iter().rev().find_map(|(a, h)| match h {
            Hit::LiveStep(q, l) if a.has(x, y) => Some((*q, *l)),
            _ => None,
        });
        if line.is_none_or(|(q, l)| self.shows_typeset(q, l)) {
            return false;
        }
        if self.tool_of(p.kind) == Tool::Eraser {
            return true;
        }
        let reach = if p.kind == Kind::Finger { 5.0 } else { 3.0 };
        !self.verdicts.iter().any(|r| r.grow(reach).has(x, y)) && !self.on_writing(x, y, reach)
    }

    /// Whether handwriting is drawn within `reach` of here on screen.
    fn on_writing(&self, x: f32, y: f32, reach: f32) -> bool {
        let ([wx, wy], gap) = (self.camera.to_world(x, y), self.gap());
        self.note().is_some_and(|n| {
            n.live_items().filter(|i| i.is_writing()).any(|i| {
                let [mx, my] = i.middle();
                i.touches(wx, wy - gap.shift(i.question, mx, my), reach / self.camera.zoom)
            })
        })
    }

    /// Writes what a press has drawn so far, from where it went down.
    fn write_press(&mut self) {
        let path = std::mem::take(&mut self.pressed_path);
        let Some(start) = path.first() else { return };
        // A palm never takes the page from the pen.
        if start.kind == Kind::Finger && self.live.as_ref().is_some_and(|l| l.0 >= 0 && l.0 != start.id) {
            return;
        }
        self.begin(start);
        if self.live.as_ref().is_some_and(|l| l.0 == start.id) {
            self.dock.low = self.under_dock(start.x, start.y);
            if self.dock.low {
                self.dock.tuck.go(1.0, self.now, 0.16);
            }
            path[1..].iter().for_each(|p| self.extend(p));
        }
    }

    /// The pen landed. A palm already resting on the page, on a row or a tip,
    /// asked for nothing: drifting or lifting, it no longer taps, holds,
    /// scrolls or writes. A finger on a button still presses it.
    fn forget_palm(&mut self, pen: i32) {
        let on_button = self.pressed.is_some_and(|(id, h, ..)| {
            id != pen && !matches!(h, Hit::LiveStep(..) | Hit::LiveFix(..) | Hit::LiveTipGhost(..) | Hit::LiveTipCard(..) | Hit::PrintLine(..) | Hit::Line(..) | Hit::Word(..))
        });
        if self.note().is_none() || on_button {
            return;
        }
        self.dirty |= self.pressed.is_some() || self.tip_drag.is_some();
        self.forget_touches();
        self.tip_drag = None;
        self.tip_pull = 0.0;
    }

    /// Whether the pen, not a finger, is on the page: drawing, or about to.
    fn pen_writes(&self) -> bool {
        let finger = |id: i32| self.touches.down.iter().any(|d| d.0 == id);
        self.live.as_ref().is_some_and(|l| l.0 >= 0 && !finger(l.0))
            || self.pressed.is_some_and(|(_, h, ..)| self.pressed_path.first().is_some_and(|p| p.kind != Kind::Finger && self.press_may_write(h, p.kind)))
    }

    /// The pointer drawing on the page came off it.
    fn lift(&mut self, p: &Pointer) {
        if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
            self.extend(p);
            // Only tuck the bottom dock when the stroke actually ran under it.
            self.dock.tuck.go(self.dock.low as u8 as f32, self.now, 0.22);
            self.end();
        }
    }

    fn down(&mut self, p: &Pointer) {
        let finger = p.kind == Kind::Finger;
        // A palm resting beside the pen is not a gesture.
        if finger && (self.live.as_ref().is_some_and(|l| l.0 >= 0) && !self.shelf.kit.finger || self.pen_writes() || self.now - self.last_pen < 0.35) {
            return;
        }
        self.player = None;
        self.fling = None;
        self.dirty = true;
        let hit = self
            .hits
            .iter()
            .enumerate()
            .rev()
            .find(|(_, (a, _))| a.has(p.x, p.y))
            .map(|(k, (_, h))| (k, *h))
            .filter(|(_, h)| {
                !(matches!(h, Hit::LiveStep(..) | Hit::PrintLine(..))
                    && !self.reading
                    && self.selection.is_some()
                    && self.on_selection(p.x, p.y))
            });
        if let Some((k, h)) = hit {
            self.menu_at = [p.x, p.y];
            // Two taps on one button can be queued before the next frame.
            // The layout has not changed, but the button has already acted;
            // the press still starts so a hold on it can open its menu.
            self.pressed = Some((p.id, h, p.x, p.y, k));
            self.pressed_path.clear();
            self.pressed_path.push(*p);
            if matches!(h, Hit::Hue | Hit::Shade | Hit::Weight) {
                return self.slide_on(h, p.x, p.y);
            }
            if matches!(h, Hit::Card(_) | Hit::Section(Section::Folder(_)) | Hit::GoPage(_)) {
                self.held = Some((p.id, p.x, p.y, self.now));
            }
            if let Hit::LiveStep(q, l) | Hit::LiveTipGhost(q, l) | Hit::LiveTipCard(q, l) = h {
                // Only start a tip drag from the ink row itself when the
                // pointer is not writing or erasing ink, so a pen/eraser
                // stroke starting on a wrong line still writes or erases.
                let on_ink_writing = matches!(h, Hit::LiveStep(..)) && self.pointer_writes_ink(p.kind);
                let is_wrong = !on_ink_writing
                    && self.note().is_some_and(|n| {
                        n.lines(q).get(l).is_some_and(|line| line.state == State::Wrong)
                    });
                if is_wrong {
                    let start_reveal = self
                        .live_tip
                        .as_ref()
                        .filter(|t| t.q == q && t.line == l && self.hint_open.to == 1.0)
                        .map(|t| t.reveal);
                    self.tip_pull = 0.0;
                    self.tip_drag = Some(TipDrag {
                        id: p.id,
                        q,
                        line: l,
                        start_y: p.y,
                        start_reveal,
                        from_card: matches!(h, Hit::LiveTipCard(..) | Hit::LiveTipGhost(..)),
                        moved: false,
                        advanced: false,
                        closed: false,
                    });
                }
            }
            // Always register the finger with `touch_down` so a second finger
            // arriving over a wrong step still starts a two-finger pinch/zoom.
            if finger || self.note().is_none() {
                self.touch_down(p);
            }
            return;
        }
        if self.menu.take().is_some() && self.note().is_none() {
            return;
        }
        let wrote = matches!(&self.typing, Some(t) if matches!(t.field, Field::Words(..)));
        self.stop_typing(true);
        if self.note().is_none() {
            return self.touch_down(p);
        }
        if std::mem::take(&mut self.dropper) {
            return self.drop_at(p);
        }
        if self.aid_down(p) {
            return;
        }
        // The tap that puts a text box down doesn't start another.
        if wrote && self.tool == Tool::Words {
            if finger {
                self.touch_down(p);
                self.touches.tapped = true;
            }
            return;
        }
        let fresh = self.touches.down.is_empty() && self.live.is_none();
        let draws = !self.reading && (!finger || fresh && (self.shelf.kit.finger || self.on_selection(p.x, p.y)));
        if draws {
            self.touches = Touches::default();
            self.begin(p);
            if finger {
                self.touch_down(p);
            }
        } else {
            // A second finger means a gesture, not a stroke.
            if finger && self.shelf.kit.finger {
                self.cancel();
                self.chrome.go(1.0, self.now, 0.2);
            }
            if self.touches.down.is_empty() && !self.aid.lifting() {
                self.held = Some((p.id, p.x, p.y, self.now));
            }
            self.touch_down(p);
        }
    }

    /// Long presses.
    fn hold(&mut self) {
        if self.shelf.prefs.tidy {
            self.hold_shape(HOLD);
        }
        let Some((_, x, y, since)) = self.held else { return };
        if self.now < since + HOLD {
            return;
        }
        self.held = None;
        let target = self.pressed.take().map(|p| p.1);
        self.touches = Touches::default();
        self.pinch = None;
        self.menu_at = [x, y];
        match target {
            Some(Hit::Card(i)) => self.menu = Some(Menu::Note(i)),
            Some(Hit::GoPage(i)) => self.menu = Some(Menu::Page(i)),
            Some(Hit::Section(Section::Folder(id))) => self.menu = self.shelf.folders.iter().position(|f| f.id == id).map(Menu::Folder),
            None if self.note().is_some() && !self.reading => {
                self.paste_at = self.camera.to_world(x, y);
                self.menu = Some(Menu::Paste);
            }
            _ => {}
        }
        self.dirty = true;
    }

    pub fn tap(&mut self, h: Hit) {
        self.dirty = true;
        // A palm lifting off a line or its tip while the pen is on the page
        // asks for nothing, and never cuts the pen short.
        let line = matches!(h, Hit::LiveStep(..) | Hit::LiveFix(..) | Hit::LiveTipGhost(..) | Hit::LiveTipCard(..) | Hit::PrintLine(..) | Hit::Line(..) | Hit::Word(..));
        if line && self.live.as_ref().is_some_and(|l| l.0 >= 0) {
            return;
        }
        self.settle();
        if self.pad.is_some() {
            return self.tap_pad(h);
        }
        if self.sure.take().is_some() && h == Hit::Dismiss {
            return;
        }
        let setting = matches!(
            h,
            Hit::Nib(_) | Hit::Size(_) | Hit::Color(_) | Hit::Marker(_) | Hit::MarkerSize(_) | Hit::Straight(_) | Hit::Rub(_) | Hit::RubSize(_) | Hit::LassoBox(_) | Hit::Words(_) | Hit::Bold | Hit::Shape(_) | Hit::Template(_) | Hit::Tint(_) | Hit::Clip(_) | Hit::Chrome | Hit::Finger
                | Hit::RubMarker | Hit::Set(_) | Hit::Style(_) | Hit::Ink(_) | Hit::UsePen(_) | Hit::SavePen | Hit::FolderColor(..)
        );
        let menu = if setting { self.menu } else { self.menu.take() };
        if !matches!(h, Hit::Chrome | Hit::Save | Hit::Dismiss | Hit::Words(_) | Hit::Bold | Hit::Color(_) | Hit::Style(_) | Hit::Ink(_)) {
            self.stop_typing(true);
        }
        if h == Hit::Scan {
            // One tap, one camera request. From the library the photo starts
            // a note; inside one it joins that note.
            if !matches!(self.screen, Screen::Note(_)) {
                self.new_note();
            }
            self.scan();
        } else {
            self.tap_library(h);
            self.tap_settings(h);
            self.tap_progress(h);
            self.tap_note(h, menu);
        }
        self.keep_picked_visible();
    }
    fn keep_picked_visible(&mut self) {
        // A fresh bar is shown once; the next tap filters or closes it.
        if !self.picked.active || std::mem::take(&mut self.picked.fresh) {
            return;
        }
        let needle = (!self.search.trim().is_empty()).then(|| self.search.trim().to_lowercase());
        let mut notes = std::mem::take(&mut self.picked.notes);
        notes.retain(|&i| self.matches_view(i, needle.as_deref()));
        self.picked = Picked { active: !notes.is_empty(), notes, fresh: false };
    }

    /// Whether the star action will star the picked notes.
    pub(crate) fn star_picked_on(&self) -> bool {
        self.picked.notes.iter().any(|&i| !self.notes[i].starred)
    }

    fn tap_library(&mut self, h: Hit) {
        match h {
            Hit::Drawer => self.slide_drawer(!self.drawer),
            Hit::Section(s) => {
                if self.w < ROOMY {
                    self.slide_drawer(false);
                }
                (self.section, self.scroll_y, self.picked) = (s, 0.0, Picked::default());
                self.tag = None;
            }
            Hit::Tag(i) => {
                if self.w < ROOMY { self.slide_drawer(false); }
                self.tag = self.tags().get(i).cloned();
                (self.section, self.scroll_y, self.picked) = (Section::Tag, 0.0, Picked::default());
            }
            Hit::NewFolder => self.type_into(Field::NewFolder(None), String::new()),
            Hit::SubFolder(i) => self.type_into(Field::NewFolder(Some(self.shelf.folders[i].id)), String::new()),
            Hit::FolderColor(i, c) => {
                self.shelf.folders[i].color = BLOCKS[c as usize % BLOCKS.len()];
                self.shelf_changed();
            }
            Hit::RenameFolder(i) => self.type_into(Field::FolderName(i), self.shelf.folders[i].name.clone()),
            Hit::DropFolder(i) => {
                if i >= self.shelf.folders.len() {
                    return;
                }
                let f = self.shelf.folders.remove(i);
                self.shelf.folders.iter_mut().filter(|o| o.parent == Some(f.id)).for_each(|o| o.parent = f.parent);
                for k in 0..self.notes.len() {
                    if self.notes[k].folder == Some(f.id) {
                        self.notes[k].folder = None;
                        self.touch(k);
                    }
                }
                (self.section, self.tag) = (Section::All, None);
                self.shelf_changed();
                self.say("Folder removed. Its notes are in All notes.");
            }
            Hit::Search => self.type_into(Field::Search, self.search.clone()),
            Hit::Look(v) => {
                (self.shelf.view, self.scroll_y) = (v, 0.0);
                if v == View::Blocks {
                    self.rise = Ease::at(0.0);
                    self.rise.go(1.0, self.now, 0.7);
                }
                self.shelf_changed();
            }
            Hit::Card(i) if self.picked.active => match self.picked.notes.iter().position(|&k| k == i) {
                Some(at) => {
                    self.picked.notes.remove(at);
                }
                None => self.picked.notes.push(i),
            },
            Hit::Card(i) if self.section == Section::Trash => self.menu = Some(Menu::Note(i)),
            Hit::Card(i) => self.visit(i),
            Hit::SelectNone => self.picked = Picked { active: true, notes: Vec::new(), fresh: true },
            Hit::PickAll => self.picked = Picked { active: true, notes: self.shown(), fresh: true },
            Hit::Tags(i) => {
                let t: Vec<String> = self.notes[i].tags.iter().map(|t| format!("#{t}")).collect();
                self.type_into(Field::Tags(i), t.join(" "));
            }
            Hit::LockNote(i) => self.lock_note(i),
            Hit::ImportPdf => self.import_pdf(),
            Hit::Sure(s) => self.sure = Some(s),
            Hit::New if self.can.pdfs || self.can.camera => self.menu = Some(Menu::New),
            Hit::New | Hit::BlankNote => self.new_note(),
            Hit::Select(i) => self.picked = Picked { active: true, notes: vec![i], fresh: false },
            Hit::DoneSelecting => self.picked = Picked::default(),
            Hit::StarPicked => {
                let on = self.star_picked_on();
                for i in std::mem::take(&mut self.picked).notes {
                    self.notes[i].starred = on;
                    self.touch(i);
                }
            }
            Hit::MovePicked => self.menu = Some(Menu::Move),
            Hit::TrashPicked if self.section == Section::Trash => self.sure = Some(Sure::DestroyPicked),
            Hit::TrashPicked => std::mem::take(&mut self.picked).notes.into_iter().for_each(|i| self.trash(i)),
            Hit::DestroyPicked => {
                let picked = std::mem::take(&mut self.picked).notes;
                self.destroy_all(picked);
            }
            Hit::EmptyTrash => {
                let gone: Vec<usize> = (0..self.notes.len()).filter(|&i| self.notes[i].trashed.is_some()).collect();
                self.destroy_all(gone);
            }
            Hit::OpenNote(i) => self.visit(i),
            Hit::Rename(i) => self.type_into(Field::NoteName(i), self.notes[i].name.clone()),
            Hit::Star(i) => {
                self.notes[i].starred ^= true;
                self.touch(i);
            }
            Hit::CopyNote(i) => {
                let id = self.new_id();
                let mut n = self.notes[i].tidy();
                (n.id, n.edited, n.made, n.name) = (id, store::now(), store::now(), format!("{} copy", n.name));
                n.demo = false;
                n.items_mut().iter_mut().for_each(|i| i.heard = None);
                // Recordings stay with the original.
                n.clips.clear();
                n.done.clear();
                n.undone.clear();
                self.notes.push(n);
                self.touch(self.notes.len() - 1);
            }
            Hit::Trash(i) => {
                self.trash(i);
                if self.note().is_some() {
                    self.go_home();
                }
                self.say("Moved to Trash");
            }
            Hit::Restore(i) => {
                self.notes[i].trashed = None;
                self.touch(i);
            }
            Hit::Destroy(i) => self.destroy(i),
            Hit::MoveNote(i) => {
                if self.note().is_none() {
                    self.picked = Picked { active: true, notes: vec![i], fresh: false };
                }
                self.menu = Some(Menu::Move);
            }
            Hit::MoveTo(f) => {
                let moving = match self.screen {
                    Screen::Note(i) => vec![i],
                    _ => std::mem::take(&mut self.picked).notes,
                };
                for i in moving {
                    self.notes[i].folder = f;
                    self.touch(i);
                }
            }
            _ => {}
        }
    }

    fn tap_note(&mut self, h: Hit, menu: Option<Menu>) {
        let kit = &mut self.shelf.kit;
        match h {
            Hit::Nib(n) if n != Nib::Marker => kit.nib = n,
            Hit::Size(s) => kit.sizes[kit.nib as usize % 4] = s,
            Hit::Marker(m) => kit.marker = MARKERS[m as usize],
            Hit::MarkerSize(s) => kit.marker_size = s,
            Hit::Straight(on) => kit.straight = on,
            Hit::Rub(on) => kit.rub = on,
            Hit::RubSize(s) => kit.rub_size = s,
            Hit::RubMarker => kit.rub_marker ^= true,
            Hit::LassoBox(on) => kit.lasso_box = on,
            Hit::Shape(s) => kit.shape = s,
            Hit::Finger => kit.finger ^= true,
            Hit::Color(c) => self.use_color(PALETTE[c as usize]),
            Hit::Ink(c) => self.use_color(c),
            Hit::UsePen(k) => {
                if let Some(p) = self.shelf.prefs.pens.get(k as usize) {
                    let nib = if p.nib == Nib::Marker { Nib::Ball } else { p.nib };
                    (kit.nib, kit.color) = (nib, p.color);
                    if !App::is_quick(p.color) {
                        kit.extra = p.color;
                    }
                    kit.sizes[nib as usize % 4] = p.size.min(SIZES.len() as u8 - 1);
                    self.tool = Tool::Pen;
                }
            }
            Hit::SavePen => self.save_pen(),
            Hit::Words(s) => {
                kit.words = s;
                self.style_words();
            }
            Hit::Bold => {
                kit.look.bold ^= true;
                self.style_words();
            }
            Hit::Style(l) => {
                kit.look = l;
                self.style_words();
            }
            _ => {}
        }
        match h {
            Hit::Nib(_) | Hit::Size(_) | Hit::Marker(_) | Hit::MarkerSize(_) | Hit::Straight(_) | Hit::Rub(_) | Hit::RubSize(_) | Hit::LassoBox(_) | Hit::Shape(_) | Hit::Finger | Hit::Color(_) | Hit::Words(_) | Hit::Bold | Hit::RubMarker | Hit::Style(_) | Hit::Ink(_) | Hit::UsePen(_) | Hit::SavePen => return self.shelf_changed(),
            Hit::Home => return self.leave_for_home(),
            Hit::Save => return self.stop_typing(true),
            Hit::Dismiss if self.typing.is_some() => return self.stop_typing(false),
            Hit::Dismiss if menu.is_none() => return self.search.clear(),
            Hit::Menu(m) => {
                self.menu = (menu != Some(m)).then_some(m);
                if m == Menu::Colors {
                    self.hsv = hsv(self.color_now());
                }
                return;
            }
            _ => {}
        }
        let Screen::Note(i) = self.screen else { return };
        match h {
            Hit::Untuck => self.dock.tuck.go(0.0, self.now, 0.22),
            Hit::Tool(t) => {
                let again = self.tool == t;
                self.tool = t;
                self.selection = None;
                self.menu = match t {
                    Tool::Pen => Some(Menu::Pen),
                    Tool::Marker => Some(Menu::Marker),
                    Tool::Eraser => Some(Menu::Eraser),
                    Tool::Lasso => Some(Menu::Lasso),
                    Tool::Shape => Some(Menu::Shape),
                    Tool::Words => Some(Menu::Words),
                    Tool::Question => None,
                }
                .filter(|m| again && menu != Some(*m));
            }
            Hit::ClearPage => {
                let page = page_at(self.camera.to_world(0.0, self.h / 2.0)[1]);
                let n = &mut self.notes[i];
                let ids: Vec<usize> = (0..n.items().len()).filter(|&k| n.items()[k].alive && page_at(n.items()[k].middle()[1]) == page).collect();
                let items = n.items_mut();
                ids.iter().for_each(|&k| items[k].alive = false);
                if !ids.is_empty() {
                    n.record(Undo::Flip(ids));
                }
                self.selection = None;
                self.ink_changed();
            }
            Hit::Undo => self.undo(),
            Hit::Redo => self.redo(),
            Hit::Replay => self.replay(),
            Hit::DivKind(kind) => {
                self.div_kind = kind;
                self.shelf_changed();
            }
            Hit::FindQuestions => {
                let old = self.notes[i].keep();
                let (found, unlaid) = self.box_questions(i, 0);
                if found > 0 {
                    self.notes[i].changed_since(old);
                    self.ink_changed();
                }
                if unlaid {
                    self.say("This page couldn't be laid out with room");
                } else {
                    self.say(&match found {
                        0 => "No new questions found".to_string(),
                        1 => "Boxed 1 question".to_string(),
                        k => format!("Boxed {k} questions"),
                    });
                }
            }
            Hit::Question(q) if self.tool == Tool::Eraser && self.focus.is_none() => {
                self.notes[i].unframe(q);
                self.check_unread();
                self.ink_changed();
            }
            Hit::Question(q) => self.look_at(if self.focus == Some(q) { None } else { Some(q) }),
            Hit::QuestionRoom(q) => {
                self.add_room(q, crate::room::ROOM_STEP);
            }
            Hit::QuestionPanel(q) => self.open_question_panel(q),
            Hit::QuestionPanelClose => self.close_question_panel(),
            Hit::QuestionPanelShow => self.show_corrected_step(),
            Hit::QuestionDone(q) => {
                let done = !self.notes[i].completed(q);
                if self.notes[i].set_completed(q, done) {
                    self.notes[i].edited = store::now();
                    self.touch(i);
                    self.say(if done { "Marked done" } else { "Not done" });
                }
            }
            Hit::Format(q) => self.toggle_format(i, q),
            Hit::PrintLine(q, span) => {
                self.premise_pick = Some((q, span));
                self.dirty = true;
            }
            Hit::UsePremise(q) => self.use_premise(i, q),
            Hit::DropPremise(q) => self.drop_premise(i, q),
            Hit::CleanCopy(q) => self.clean_copy(i, q),
            Hit::Line(q, l) => {
                if self.hint == Some((q, l)) && self.hint_open.to == 1.0 {
                    self.hint_open.go(0.0, self.now, 0.25);
                } else {
                    self.open_hint(q, l);
                }
            }
            Hit::LiveStep(q, l) => {
                // On a wrong step a tap shows one more level, then closes.
                let open = self.live_tip.as_ref().filter(|t| t.q == q && t.line == l && self.hint_open.to == 1.0);
                let wrong = self.note().is_some_and(|n| n.lines(q).get(l).is_some_and(|line| line.state == State::Wrong));
                if wrong && open.is_some_and(|t| Self::next_tip_level(t) > t.reveal) {
                    self.advance_live_tip(q, l);
                } else if open.is_some() {
                    self.dismiss_live_tip(q, l);
                } else {
                    self.open_live_tip(q, l);
                    // A wrong step with a fix says nothing at rest, so the
                    // tap that opens it shows the fix straight away.
                    if wrong {
                        self.advance_live_tip(q, l);
                    }
                }
            }
            Hit::LiveFix(q, l) => {
                if let Some(target) = self.tip_target(q, l) {
                    self.open_reading(target);
                }
            }
            // A tap shows one more level, the same as a pull down.
            Hit::LiveTipGhost(q, l) | Hit::LiveTipCard(q, l) => self.advance_live_tip(q, l),
            Hit::Word(k, para) => {
                if self.typing.is_some() {
                    self.stop_typing(true);
                }
                let Some(item) = self.notes[i].items().get(k) else { return };
                let (bounds, body) = (item.bounds, item.body.clone());
                let open = self.word_hint.as_ref().is_some_and(|h| h.item == k && h.para == para);
                if open {
                    // The card is in the way: put it out and edit at the end
                    // of the line that was tapped, so a backspace changes that
                    // line rather than whichever line is last.
                    self.word_hint = None;
                    self.hint_open.go(0.0, self.now, 0.25);
                    self.tool = Tool::Words;
                    let b = bounds;
                    let Body::Words { text, .. } = body else { return };
                    let start: usize = text.split('\n').take(para).map(|p| p.chars().count() + 1).sum();
                    let end = text.split('\n').nth(para).map_or(0, |p| p.chars().count());
                    let caret = (start + end).min(text.chars().count());
                    self.words_edit_at(b.x + 12.0, b.y + 12.0, Some(caret));
                } else if !self.ignored(k, para) {
                    self.open_word_hint(k, para);
                }
            }
            Hit::Ignore => {
                if let Some(h) = self.word_hint.take() {
                    // Left grey, not marked wrong again: the writer chose to move on.
                    self.ignore_word(h.item, h.para);
                    self.hint_open.go(0.0, self.now, 0.25);
                } else if let Some((q, _)) = self.hint {
                    if let Some(s) = self.notes[i].questions[q].script.as_mut() {
                        s.ignored = true;
                    }
                    self.ink_changed();
                }
            }
            Hit::ExplainOnline => self.open_explain_consent(),
            Hit::ExplainSend => self.send_explanation(),
            Hit::ExplainCancel => self.cancel_explanation(),
            Hit::Full => self.set_full(!self.full),
            Hit::ReadMode => {
                self.reading ^= true;
                self.selection = None;
                self.panel = false;
                self.chrome.go(1.0, self.now, 0.2);
                if self.reading {
                    // Reading is for looking. A hint card left open would keep
                    // an Ignore action that changes the note.
                    self.hint = None;
                    self.word_hint = None;
                    self.live_tip = None;
                    self.hint_open = Ease::at(0.0);
                }
            }
            Hit::Panel => {
                self.panel ^= true;
                self.panel_y = 0.0;
                if self.panel {
                    self.close_question_panel();
                }
            }
            Hit::GoPage(p) => self.go_page(p),
            Hit::AddPage => {
                let last = self.notes[i].pages.len();
                self.arrange(|v| v.push(None));
                self.go_page(last);
            }
            Hit::PageBefore(p) => self.arrange(|v| v.insert(p, None)),
            Hit::PageCopy(p) => self.arrange(|v| v.insert(p + 1, Some(p))),
            Hit::PageUp(p) if p > 0 => self.arrange(|v| v.swap(p, p - 1)),
            Hit::PageDown(p) if p + 1 < self.notes[i].pages.len() => self.arrange(|v| v.swap(p, p + 1)),
            Hit::PageGone(p) => self.arrange(|v| {
                v.remove(p);
                if v.is_empty() {
                    v.push(None);
                }
            }),
            Hit::StarPage(p) => {
                if let Some(page) = self.notes[i].pages.get_mut(p) {
                    page.starred ^= true;
                    self.touch(i);
                }
            }
            Hit::Dropper => {
                self.dropper = true;
                self.say("Tap a color on the page");
            }
            Hit::Template(t) => {
                self.notes[i].template = t;
                self.touch(i);
            }
            Hit::Tint(t) => {
                self.notes[i].tint = t;
                self.ink_stale = true;
                self.touch(i);
            }
            Hit::Picture => {
                let id = self.new_id();
                self.asks.push(Ask::Picture(id));
            }
            Hit::Camera => {
                let id = self.new_id();
                self.asks.push(Ask::Camera(id));
            }
            Hit::Pdf => self.import_pdf(),
            Hit::Export | Hit::Share | Hit::Print | Hit::SavePicture => self.export(i, h),
            Hit::Record => {
                self.stop_playing();
                let id = self.new_id();
                self.recording = Some((id, None));
                self.asks.push(Ask::Record(id));
            }
            Hit::StopRecording => self.stop_recording(),
            Hit::Clip(k) => {
                let Some(clip) = self.notes[i].clips.get(k).map(|c| c.id) else { return };
                let same = self.playing.is_some_and(|p| p.0 == k);
                self.stop_playing();
                if !same {
                    self.playing = Some((k, self.now));
                    self.asks.push(Ask::Play(clip));
                }
            }
            Hit::DropClip(k) => self.sure = Some(Sure::DropClip(i, k)),
            Hit::DropClipSure(i, k) => {
                self.stop_playing();
                let Some(c) = self.notes.get(i).and_then(|n| n.clips.get(k)).copied() else { return };
                let n = &mut self.notes[i];
                n.clips.remove(k);
                n.items_mut().iter_mut().filter(|i| i.heard.is_some_and(|h| h.0 == c.id)).for_each(|i| i.heard = None);
                let shared = self.notes.iter().any(|o| o.clips.iter().any(|x| x.id == c.id));
                if !shared {
                    if let Some(dir) = &self.store {
                        store::discard_clip(dir, c.id);
                    }
                }
                if self.notes[i].clips.is_empty() {
                    self.menu = None;
                }
                self.touch(i);
            }
            Hit::Cut => {
                self.copy_selected();
                self.delete_selected();
            }
            Hit::Copy => {
                if self.copy_selected() {
                    self.say("Copied");
                }
            }
            Hit::Twin => {
                if self.copy_selected() {
                    self.paste([28.0, 28.0], true);
                }
            }
            Hit::Tidy => {
                if !self.tidy_selection() {
                    self.say("Already tidy");
                }
            }
            Hit::Delete => self.delete_selected(),
            Hit::Paste => self.paste(self.paste_at, false),
            Hit::SelectAll => {
                // The page that was held, or the one you're on.
                let y = if menu == Some(Menu::Paste) { self.paste_at[1] } else { self.camera.to_world(0.0, self.h / 2.0)[1] };
                let page = page_at(y);
                let n = &self.notes[i];
                let ids = (0..n.items().len()).filter(|&k| n.items()[k].alive && page_at(n.items()[k].middle()[1]) == page).collect();
                self.tool = Tool::Lasso;
                self.select(ids);
            }
            _ => self.tap_aid(h),
        }
    }

    // ---- library ----

    fn slide_drawer(&mut self, out: bool) {
        self.drawer = out;
        self.drawn.go(out as u8 as f32, self.now, 0.24);
    }

    /// The drawer covers the notes instead of sitting beside them.
    pub(crate) fn drawer_over(&self) -> bool {
        self.w < ROOMY
    }

    /// `start`, with a number after it if another note has that name.
    pub(crate) fn free_name(&self, start: &str) -> String {
        let mut n = 1;
        let mut name = start.to_string();
        while self.notes.iter().any(|o| o.name == name && o.trashed.is_none()) {
            n += 1;
            name = format!("{start} {n}");
        }
        name
    }

    pub fn new_note(&mut self) {
        let id = self.new_id();
        let prefs = &self.shelf.prefs;
        let (template, tint) = (prefs.template, prefs.tint);
        let name = self.free_name(&if prefs.dated { store::date(store::now()) } else { "Untitled".into() });
        let mut note = Note::blank(id, &name, BLOCKS[id as usize % BLOCKS.len()]);
        if let Section::Folder(f) = self.section {
            note.folder = Some(f);
        }
        if self.section == Section::Tag { note.tags = self.tag.clone().into_iter().collect(); }
        if self.section == Section::Trash { (self.section, self.tag) = (Section::All, None); }
        (note.template, note.tint) = (template, tint);
        (note.edited, note.made) = (store::now(), store::now());
        self.notes.push(note);
        let i = self.notes.len() - 1;
        self.touch(i);
        self.open(i);
    }

    fn trash(&mut self, i: usize) {
        self.notes[i].trashed = Some(store::now());
        self.touch(i);
    }

    fn clipboard_pictures(&self) -> Vec<Id> {
        self.clipboard
            .iter()
            .filter_map(|i| if let Body::Picture(id) = i.body { Some(id) } else { None })
            .collect()
    }

    fn destroy(&mut self, i: usize) {
        if i >= self.notes.len() {
            return;
        }
        let n = self.notes.remove(i);
        if let Some(dir) = &self.store {
            let extra = self.clipboard_pictures();
            if !store::remove_with_extra(dir, &n, &self.notes, &extra) {
                self.notes.insert(i, n);
                return self.say("Couldn't delete that note.");
            }
        }
        if self.came == Some(n.id) {
            self.came = None;
        }
        if self.shelf.ignored.remove(&n.id).is_some() {
            self.shelf_changed();
        }
        self.names.borrow_mut().remove(&n.id);
        self.read.forget_note(n.id);
        self.prune_note_caches(n.id);
        self.picked = Picked::default();
    }

    /// Drops every per-note cached value for `id` after the note is deleted.
    fn prune_note_caches(&mut self, id: Id) {
        self.read_cache.forget_note(id);
        self.heard.retain(|(note, _), _| *note != id);
        self.dismissed_tips.retain(|(note, _, _, _)| *note != id);
        self.typeset_cache.retain(|(note, _, _), _| *note != id);
        self.typeset_order.retain(|(note, _, _)| *note != id);
        let mini_keys: Vec<(Id, usize)> = self
            .minis
            .keys()
            .filter(|(note, _)| *note == id)
            .copied()
            .collect();
        for key in mini_keys {
            if let Some(old) = self.minis.remove(&key) {
                self.minis_bytes = self.minis_bytes.saturating_sub(old.bytes());
            }
        }
        self.mini_order.retain(|(note, _)| *note != id);
        let ink_keys: Vec<(Id, usize)> = self
            .ink_cache
            .keys()
            .filter(|(note, _)| *note == id)
            .copied()
            .collect();
        for key in ink_keys {
            if let Some(old) = self.ink_cache.remove(&key) {
                self.ink_cache_bytes = self.ink_cache_bytes.saturating_sub(old.bytes);
            }
        }
        self.ink_order.retain(|(note, _)| *note != id);
    }

    /// Destroys a batch of notes in one pass so shared assets and clips are
    /// scanned at most once across the remaining library.
    fn destroy_all(&mut self, mut ids: Vec<usize>) {
        ids.retain(|&i| i < self.notes.len());
        ids.sort_unstable();
        ids.dedup();
        if ids.is_empty() {
            return;
        }
        if ids.len() == 1 {
            self.destroy(ids[0]);
            return;
        }
        let doomed_set: std::collections::HashSet<usize> = ids.iter().copied().collect();
        let mut kept_notes = Vec::with_capacity(self.notes.len() - ids.len());
        let mut kept_idx = Vec::with_capacity(self.notes.len() - ids.len());
        let mut doomed_notes = Vec::with_capacity(ids.len());
        let mut doomed_idx = Vec::with_capacity(ids.len());
        for (idx, note) in self.notes.drain(..).enumerate() {
            if doomed_set.contains(&idx) {
                doomed_idx.push(idx);
                doomed_notes.push(note);
            } else {
                kept_idx.push(idx);
                kept_notes.push(note);
            }
        }
        let removed = if let Some(dir) = &self.store {
            let extra = self.clipboard_pictures();
            store::remove_many(dir, &doomed_notes, &kept_notes, &extra)
        } else {
            vec![true; doomed_notes.len()]
        };
        let mut failed = false;
        let mut ignored_changed = false;
        let mut survivors: Vec<(usize, Note)> = kept_idx.into_iter().zip(kept_notes).collect();
        for ((idx, n), ok) in doomed_idx.into_iter().zip(doomed_notes).zip(removed) {
            if ok {
                if self.came == Some(n.id) {
                    self.came = None;
                }
                if self.shelf.ignored.remove(&n.id).is_some() {
                    ignored_changed = true;
                }
                self.names.borrow_mut().remove(&n.id);
                self.read.forget_note(n.id);
                self.prune_note_caches(n.id);
            } else {
                failed = true;
                survivors.push((idx, n));
            }
        }
        survivors.sort_unstable_by_key(|(idx, _)| *idx);
        self.notes = survivors.into_iter().map(|(_, n)| n).collect();
        if ignored_changed {
            self.shelf_changed();
        }
        if failed {
            self.say("Couldn't delete that note.");
        }
        self.picked = Picked::default();
    }

    /// The notes on screen, in order.
    pub fn shown(&self) -> Vec<usize> {
        self.shown_and_counts(false).0
    }

    /// Picks the page's notes and, when the drawer is visible, tallies every
    /// drawer count in the same pass over `self.notes`. Also reports whether
    /// any live note still carries the active tag when `self.section == Section::Tag`.
    pub(crate) fn shown_and_counts(&self, drawer: bool) -> (Vec<usize>, DrawerCounts, bool) {
        let searching = !self.search.trim().is_empty();
        // The needle is lowered once for the whole scan, not once per note.
        let needle = searching.then(|| self.search.trim().to_lowercase());
        let mut tally = Tally::default();
        let mut tag_live = false;
        let mut v = Vec::new();
        for (i, n) in self.notes.iter().enumerate() {
            if drawer {
                tally.add(i, n);
                #[cfg(test)]
                self.scanned.set(self.scanned.get() + 1);
            }
            let here = match self.section {
                Section::All => n.trashed.is_none(),
                Section::Starred => n.trashed.is_none() && n.starred,
                Section::Folder(f) => n.trashed.is_none() && n.folder.is_some_and(|o| self.inside(o, f)),
                Section::Tag => {
                    let wears = n.trashed.is_none() && self.tag.as_ref().is_some_and(|t| n.tags.contains(t));
                    tag_live |= wears;
                    wears
                }
                Section::Trash => n.trashed.is_some(),
            };
            if here && needle.as_deref().is_none_or(|w| n.mentions(w)) {
                v.push(i);
            }
        }
        match self.shelf.sort {
            Sort::Name => v.sort_by_cached_key(|&i| self.sort_name(i)),
            Sort::Edited => v.sort_by_key(|&i| std::cmp::Reverse((self.notes[i].edited, self.notes[i].id))),
            Sort::Made => v.sort_by_key(|&i| std::cmp::Reverse((self.notes[i].made, self.notes[i].id))),
        }
        if self.shelf.flipped {
            v.reverse();
        }
        if self.shelf.prefs.stars_first {
            v.sort_by_key(|&i| !self.notes[i].starred);
        }
        (v, tally.finish(), tag_live)
    }

    fn matches_view(&self, i: usize, needle: Option<&str>) -> bool {
        let n = &self.notes[i];
        let here = match self.section {
            Section::All => n.trashed.is_none(),
            Section::Starred => n.trashed.is_none() && n.starred,
            Section::Folder(f) => n.trashed.is_none() && n.folder.is_some_and(|o| self.inside(o, f)),
            Section::Tag => n.trashed.is_none() && self.tag.as_ref().is_some_and(|t| n.tags.contains(t)),
            Section::Trash => n.trashed.is_some(),
        };
        here && needle.is_none_or(|w| n.mentions(w))
    }

    /// The lowered name `Sort::Name` orders by. It is computed once per
    /// name and kept, so a frame only reads it.
    fn sort_name(&self, i: usize) -> std::sync::Arc<str> {
        let n = &self.notes[i];
        if let Some((name, lowered)) = self.names.borrow().get(&n.id) {
            if *name == n.name {
                return lowered.clone();
            }
        }
        let lowered: std::sync::Arc<str> = n.name.to_lowercase().into();
        self.names.borrow_mut().insert(n.id, (n.name.clone(), lowered.clone()));
        lowered
    }

    /// Every tag in use, in order. Each tag is copied once, not once per
    /// note that wears it.
    pub fn tags(&self) -> Vec<String> {
        let all = self.notes.iter().filter(|n| n.trashed.is_none()).flat_map(|n| n.tags.iter().map(String::as_str));
        all.collect::<std::collections::BTreeSet<_>>().into_iter().map(str::to_string).collect()
    }

    /// Whether folder `f` is `outer`, or somewhere inside it.
    fn inside(&self, f: Id, outer: Id) -> bool {
        let mut at = Some(f);
        // However they're nested, this many steps is enough.
        for _ in 0..=self.shelf.folders.len() {
            match at {
                Some(a) if a == outer => return true,
                Some(a) => at = self.shelf.folders.iter().find(|o| o.id == a).and_then(|o| o.parent),
                None => break,
            }
        }
        false
    }

    /// Folders as the drawer lists them: how deep, and which.
    pub(crate) fn tree(&self) -> Vec<(usize, usize)> {
        let all = &self.shelf.folders;
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::with_capacity(all.len());
        let mut todo: Vec<(usize, usize)> = (0..all.len())
            .rev()
            .filter(|&i| all[i].parent.is_none_or(|p| all.iter().all(|o| o.id != p)))
            .map(|i| (0, i))
            .collect();
        while let Some((deep, i)) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            out.push((deep, i));
            todo.extend(
                (0..all.len())
                    .rev()
                    .filter(|&k| !seen.contains(&k) && all[k].parent == Some(all[i].id))
                    .map(|k| (deep + 1, k)),
            );
        }
        out
    }

    /// Opens a note, asking for the PIN if it's locked.
    pub fn visit(&mut self, i: usize) {
        if self.notes[i].locked {
            self.ask_pin(Goal::Open(i));
        } else {
            self.open(i);
        }
    }

    /// Clears out what has been in the trash too long.
    fn sweep(&mut self) {
        let keep = self.shelf.prefs.keep as u64 * 86400;
        if keep == 0 {
            return;
        }
        let now = store::now();
        let doomed: Vec<usize> = self
            .notes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.trashed.is_some_and(|t| t.saturating_add(keep) < now))
            .map(|(i, _)| i)
            .collect();
        self.destroy_all(doomed);
    }

    /// Saves before going out of view. Back in view, locked notes may shut.
    pub fn hide(&mut self) {
        self.save();
        self.left = Some(store::now());
    }

    pub fn show(&mut self) {
        let long = self.left.take().is_some_and(|t| store::now() > t + 60);
        if !long {
            return;
        }
        if self.came.is_some_and(|id| self.notes.iter().find(|n| n.id == id).is_none_or(|n| n.locked)) {
            self.came = None;
        }
        if self.note().is_some_and(|n| n.locked) {
            self.go_home();
        }
    }

    // ---- colours and pens ----

    /// The colour a colour menu starts from.
    pub(crate) fn color_now(&self) -> Rgba {
        let first = self.selection.as_ref().and_then(|s| s.ids.first()).and_then(|&i| self.note().map(|n| &n.items()[i].body));
        match first {
            Some(Body::Ink { color, .. } | Body::Words { color, .. } | Body::Graph(Graph { color, .. })) => *color,
            _ => self.shelf.kit.color,
        }
    }

    fn use_color(&mut self, c: Rgba) {
        if self.selection.is_some() {
            return self.recolor(c);
        }
        self.shelf.kit.color = c;
        if !App::is_quick(c) {
            self.shelf.kit.extra = c;
        }
        // Picking a colour means wanting to write with it.
        if matches!(self.tool, Tool::Eraser | Tool::Lasso | Tool::Question) {
            self.tool = Tool::Pen;
        }
        self.style_words();
    }

    /// Mixing: a touch on the hue bar or the shade box. Or sliding along sizes.
    fn slide_on(&mut self, h: Hit, x: f32, y: f32) {
        let Some(r) = self.hits.iter().rev().find_map(|(a, o)| match a {
            Area::Box(r) if *o == h => Some(*r),
            _ => None,
        }) else { return };
        let (u, v) = (((x - r.x) / r.w).clamp(0.0, 1.0), ((y - r.y) / r.h).clamp(0.0, 1.0));
        if h == Hit::Weight {
            // The knob stops short of the ends.
            let u = ((x - r.x - 16.0) / (r.w - 32.0)).clamp(0.0, 1.0);
            return self.weigh_to(u);
        }
        if h == Hit::Hue {
            self.hsv[0] = u;
        } else {
            (self.hsv[1], self.hsv[2]) = (u, 1.0 - v);
        }
        self.dirty = true;
        // What's selected changes once, when the finger lifts.
        if self.selection.is_none() {
            self.use_color(from_hsv(self.hsv));
        }
    }

    fn mixed(&mut self) {
        self.use_color(from_hsv(self.hsv));
        self.shelf_changed();
    }

    /// Remembers a colour that isn't one of the usual ones.
    fn keep_color(&mut self) {
        let c = self.color_now();
        let kept = &mut self.shelf.prefs.inks;
        if !PALETTE.contains(&c) && kept.first() != Some(&c) {
            kept.retain(|k| *k != c);
            kept.insert(0, c);
            kept.truncate(4);
            self.shelf_changed();
        }
    }

    /// Takes the colour of whatever is under the pen.
    fn drop_at(&mut self, p: &Pointer) {
        let [x, y] = self.camera.to_world(p.x, p.y);
        let color = |i: &Item| match &i.body {
            Body::Ink { color, .. } | Body::Words { color, .. } | Body::Graph(Graph { color, .. }) => Some(*color),
            _ => None,
        };
        match self.note().and_then(|n| n.live_items().filter(|i| i.touches(x, y, 8.0)).filter_map(color).last()) {
            Some(c) => {
                self.toast = None;
                self.use_color(c);
                self.keep_color();
                self.shelf_changed();
            }
            None => self.say("No color there"),
        }
    }

    /// The pen as it is now.
    pub(crate) fn pen_now(&self) -> Saved {
        let k = self.shelf.kit;
        Saved { nib: k.nib, color: k.color, size: k.sizes[k.nib as usize % 4] }
    }

    /// Keeps this pen for later, or lets it go if it was kept.
    fn save_pen(&mut self) {
        let pen = self.pen_now();
        let pens = &mut self.shelf.prefs.pens;
        match pens.iter().position(|p| *p == pen) {
            Some(at) => {
                pens.remove(at);
            }
            None if pens.len() < MOST_PENS => pens.push(pen),
            None => {}
        }
    }

    // ---- typing ----

    pub(crate) fn type_into(&mut self, field: Field, text: String) {
        let caret = text.chars().count();
        self.type_into_at(field, text, caret);
    }

    /// Starts typing with the caret at a character, so a tapped line is the
    /// line the next key changes.
    pub(crate) fn type_into_at(&mut self, field: Field, text: String, caret: usize) {
        self.stop_typing(true);
        let caret = caret.min(text.chars().count());
        let keys = match field {
            Field::ExplainerEndpoint | Field::ExplainerModel | Field::ExplainerModelFilter | Field::ExplainerKey => Keys::Address,
            // One line of the working: `x=2`, never `X=2`.
            Field::ReadingCorrection => Keys::Literal,
            _ => Keys::Text,
        };
        self.typing = Some(Typing { field, text, caret });
        self.asks.push(Ask::Keyboard(keys));
        self.dirty = true;
    }

    pub fn is_typing(&self) -> bool {
        self.typing.is_some()
    }

    /// Escape from a hardware keyboard. Returns true when it dismissed something.
    pub fn escape(&mut self) -> bool {
        if self.pad.is_none() && self.typing.is_none() && self.qpanel.is_none() {
            return false;
        }
        self.key('\u{1b}');
        true
    }

    /// A key from any keyboard. Backspace is '\u{8}', Escape '\u{1b}'.
    pub fn key(&mut self, c: char) {
        if self.pad.is_some() {
            return self.pad_key(c);
        }
        if c == '\u{1b}' && self.typing.is_none() && self.qpanel.is_some() {
            return self.close_question_panel();
        }
        let Some(t) = &mut self.typing else { return };
        self.dirty = true;
        match c {
            '\u{8}' if matches!(t.field, Field::Words(..)) => {
                if t.caret > 0 {
                    let at = t.caret - 1;
                    if let Some((byte, _)) = t.text.char_indices().nth(at) {
                        t.text.remove(byte);
                    }
                    t.caret = at;
                }
            }
            '\u{8}' => {
                t.text.pop();
            }
            '\u{1b}' => return self.stop_typing(false),
            '\n' | '\r' if self.aid.equation || !matches!(t.field, Field::Words(..)) => return self.stop_typing(true),
            '\r' => Self::put(t, '\n'),
            c if c == '\n' || !c.is_control() => Self::put(t, c),
            _ => {}
        }
        match &t.field {
            Field::Search => {
                self.search = t.text.clone();
                self.scroll_y = 0.0;
            }
            Field::Words(k, _) => {
                let (k, text) = (*k, t.text.clone());
                self.set_words(k, text);
            }
            _ => {}
        }
    }

    /// Puts a character where a text box's caret is, or at the end of any
    /// other field.
    fn put(t: &mut Typing, c: char) {
        if !matches!(t.field, Field::Words(..)) {
            t.text.push(c);
            return;
        }
        let at = t.caret.min(t.text.chars().count());
        let byte = t.text.char_indices().nth(at).map_or(t.text.len(), |(i, _)| i);
        t.text.insert(byte, c);
        t.caret = at + 1;
    }

    /// The on-screen keyboard was put away by hand.
    pub fn keyboard_gone(&mut self) {
        if matches!(&self.typing, Some(t) if matches!(t.field, Field::Search | Field::Words(..))) {
            self.stop_typing(true);
            self.keep_picked_visible();
        }
    }

    pub(crate) fn stop_typing(&mut self, keep: bool) {
        let Some(t) = self.typing.take() else { return };
        self.asks.push(Ask::Keyboard(Keys::Off));
        self.dirty = true;
        let text = t.text.trim().to_string();
        match t.field {
            Field::NoteName(i) if keep && !text.is_empty() => {
                self.notes[i].name = text;
                self.touch(i);
            }
            Field::FolderName(i) if keep && !text.is_empty() => {
                self.shelf.folders[i].name = text;
                self.shelf_changed();
            }
            Field::Tags(i) if keep => {
                let mut tags: Vec<String> = Vec::new();
                for t in text.split(|c: char| c.is_whitespace() || c == ',' || c == '#').filter(|t| !t.is_empty()) {
                    if !tags.iter().any(|o| o.eq_ignore_ascii_case(t)) {
                        tags.push(t.into());
                    }
                }
                // The drawer's list of tags is about to change under it.
                if self.section == Section::Tag { (self.section, self.tag) = (Section::All, None); }
                self.notes[i].tags = tags;
                self.touch(i);
            }
            Field::NewFolder(parent) if keep && !text.is_empty() => {
                let id = self.new_id();
                let color = BLOCKS[self.shelf.folders.len() % BLOCKS.len()];
                self.shelf.folders.push(Folder { id, name: text, color, parent });
            }
            Field::ExplainerEndpoint if keep => {
                self.explain_endpoint = Some(text);
                // A key typed while no address was set belongs to the first
                // address given after it.
                if !self.explain_key.is_empty() && self.explain_key_for.is_none() {
                    self.explain_key_for = explainer::parse_endpoint(self.explain_shown_base()).ok().map(|e| e.origin());
                }
            }
            Field::ExplainerModel if keep => self.explain_model = Some(text),
            Field::ExplainerModelFilter if keep => {
                self.explain_models_filter = text;
                self.explain_models_limit = FIRST_MODELS;
                self.dirty = true;
            }
            Field::ExplainerKey if keep => {
                self.explain_key = text;
                self.explain_key_for = explainer::parse_endpoint(self.explain_shown_base()).ok().map(|e| e.origin());
            }
            Field::ReadingCorrection => self.finish_reading(keep, &text),
            Field::Search if !keep => self.search.clear(),
            Field::Words(k, was) => {
                let equation = std::mem::take(&mut self.aid.equation);
                self.finish_words(k, was, text.is_empty() || equation && text == "y =");
                if let Screen::Note(i) = self.screen {
                    if let Some(text) = crate::progress::words_text(&self.notes[i], k).map(str::to_string) {
                        if self.notes[i].items().get(k).is_some_and(|it| it.alive) {
                            self.record_typed(i, k, &text);
                        }
                    }
                }
                if equation && keep {
                    self.graph_it(k);
                }
            }
            _ => {}
        }
    }

    // ---- pictures, PDFs, sound ----

    fn arrange(&mut self, change: impl FnOnce(&mut Vec<Option<usize>>)) {
        let Screen::Note(i) = self.screen else { return };
        let mut order = (0..self.notes[i].pages.len()).map(Some).collect();
        change(&mut order);
        self.notes[i].arrange(&order);
        self.aid = Aid::default();
        self.selection = None;
        // Every page move renumbers the questions it touched. Close the
        // panels and hints pinned to a question number rather than leave
        // one showing the question that now holds that number.
        self.close_question_panel();
        self.focus = None;
        self.faded = None;
        self.focus_fade = Ease::at(0.0);
        self.hint = None;
        self.word_hint = None;
        self.live_tip = None;
        self.tip_shown = None;
        self.tip_drag = None;
        self.feedback_cache.1.clear();
        self.wrong_rect_cache.1.clear();
        self.premise_pick = None;
        self.hint_open = Ease::at(0.0);
        self.check_unread();
        self.ink_changed();
        // Pages that went away take their room with them.
        self.clamp();
    }

    /// A picture the person chose is now in the notes folder.
    fn scan(&mut self) {
        let id = self.new_id();
        let note = match self.screen {
            Screen::Note(i) => Some(self.notes[i].id),
            _ => None,
        };
        self.scanning = Some(Scan { id, note });
        self.asks.push(Ask::Camera(id));
    }

    pub fn picture_ready(&mut self, id: Id) {
        if self.scanning.as_ref().is_some_and(|s| s.id == id) {
            // A photo of a worksheet becomes a page of its own, in the note
            // that asked for it even if the writer has moved on.
            let scan = self.scanning.take().expect("checked above");
            let Some(dir) = self.store.clone() else { return };
            let Some(b) = store::picture(&dir, id) else { return self.say("That photo won't open") };
            // Fitted to a page once, here. The oversized original is
            // dropped, and the fitted page is kept decoded for boxing
            // and drawing, so the saved page-size picture is the only
            // copy the note holds.
            let fitted = store::on_page(&b);
            drop(b);
            if store::save_picture(&dir, id, &fitted).is_err() {
                return self.say("That photo won't open");
            }
            self.scene.remember(id, &fitted);
            if !self.commit_pages(scan.note, id, 1, "", &[]) {
                store::discard_picture(&dir, id);
                self.say("That note is gone");
            }
            return;
        }
        let Some((w, h)) = self.store.as_deref().and_then(|d| store::picture_size(d, id)) else { return };
        let [cx, cy] = self.camera.to_world(self.w / 2.0, self.h / 2.0);
        let k = (520.0 / w as f32).min(520.0 / h as f32);
        let (w, h) = (w as f32 * k, h as f32 * k);
        let r = rect((cx - w / 2.0).clamp(0.0, PAGE_W - w), (cy - h / 2.0).max(20.0), w, h);
        let Some(n) = self.note_mut() else { return };
        let k = n.add(Item::new(crate::model::Body::Picture(id), r));
        self.ink_changed();
        self.tool = Tool::Lasso;
        self.select(vec![k]);
    }

    /// Starts a PDF request. The destination is captured now, so navigating
    /// or opening another note while the shell fetches cannot retarget it.
    pub fn import_pdf(&mut self) {
        self.menu = None;
        let note = match self.screen {
            Screen::Note(i) => Some(self.notes[i].id),
            _ => None,
        };
        // Room for one picture per page. The shell answers `Ask::Pdf` with this
        let first = loop {
            let first = self.new_id();
            let Some(dir) = &self.store else { break first };
            if (0..MAX_IMPORT_PAGES).all(|k| !store::id_taken(dir, first + k)) {
                break first;
            }
        };
        self.shelf.next += MAX_IMPORT_PAGES;
        self.imports.push(Import { first, note });
        self.asks.push(Ask::Pdf(first));
    }

    /// A PDF request finished: `count` pages were staged at `first`, out of
    /// `total` pages in the source. A partial or over-limit import changes
    /// nothing and removes what was staged.
    pub fn pdf_ready(&mut self, first: Id, count: u64, total: u64, name: &str) {
        self.pdf_ready_with_text(first, count, total, name, &[]);
    }

    /// As [`pdf_ready`](Self::pdf_ready), with the source PDF's extracted
    /// text layers aligned to its pages by index (`first` page first).
    /// A born-digital page's rows are stored on the page as its proven
    /// text layer; pages without one get none, exactly as a scan would.
    /// The picture remains the page: print is never redrawn from text.
    pub fn pdf_ready_with_text(
        &mut self,
        first: Id,
        count: u64,
        total: u64,
        name: &str,
        layers: &[crate::pdftext::ExtractedPage],
    ) {
        let Some(at) = self.imports.iter().position(|i| i.first == first) else {
            return;
        };
        let import = self.imports.remove(at);
        let total = total.max(count);
        if total > MAX_IMPORT_PAGES {
            self.discard(first, count);
            return self.say(&format!("That PDF has {total} pages; the limit is {MAX_IMPORT_PAGES}."));
        }
        if count == 0 || count != total {
            self.discard(first, count);
            let message = if total == 0 {
                "That PDF won't open".to_string()
            } else {
                format!("Nothing imported: only {count} of {total} pages could be read.")
            };
            return self.say(&message);
        }
        let Some(dir) = self.store.clone() else {
            return self.say("That PDF won't open");
        };
        if (0..count).any(|k| store::picture_size(&dir, first + k).is_none()) {
            self.discard(first, count);
            return self.say("Nothing imported: a page couldn't be read.");
        }
        if !self.commit_pages(import.note, first, count, name, layers) {
            self.discard(first, count);
            self.say("That PDF's note is gone.");
        }
    }

    /// The shell could not read a PDF. Remove its request and say why.
    pub fn pdf_failed(&mut self, first: Id, problem: PdfProblem) {
        let Some(at) = self.imports.iter().position(|i| i.first == first) else { return };
        self.imports.remove(at);
        self.discard(first, MAX_IMPORT_PAGES);
        self.say(match problem {
            PdfProblem::Tools => "This desktop needs Poppler's pdfinfo and pdftoppm to open PDFs.",
            PdfProblem::Unreadable => "That PDF won't open. It may be protected or damaged.",
            PdfProblem::Empty => "That PDF has no pages.",
            PdfProblem::Keep => "Couldn't keep a rendered page.",
        });
    }

    /// The picker was cancelled. Nothing changes, and any staged pages go.
    pub fn pdf_cancelled(&mut self, first: Id) {
        let Some(at) = self.imports.iter().position(|i| i.first == first) else { return };
        self.imports.remove(at);
        self.discard(first, MAX_IMPORT_PAGES);
    }

    /// Pages the shell already staged for a fixture. The destination is the
    /// note that is open now.
    pub fn pages_ready(&mut self, first: Id, count: u64, name: &str) {
        if count == 0 {
            return self.say("That picture won't open");
        }
        let note = match self.screen {
            Screen::Note(i) => Some(self.notes[i].id),
            _ => None,
        };
        if !self.commit_pages(note, first, count, name, &[]) {
            self.say("That note is gone");
        }
    }

    fn discard(&self, first: Id, count: u64) {
        let Some(dir) = &self.store else { return };
        for k in 0..count.min(MAX_IMPORT_PAGES) {
            store::discard_picture(dir, first + k);
        }
    }

    /// Appends staged pages to `note`, or to a new note, as one undo step.
    fn commit_pages(
        &mut self,
        note: Option<Id>,
        first: Id,
        count: u64,
        name: &str,
        layers: &[crate::pdftext::ExtractedPage],
    ) -> bool {
        let i = match note {
            Some(id) => match self.notes.iter().position(|n| n.id == id && n.trashed.is_none()) {
                Some(i) => i,
                None => return false,
            },
            None => {
                self.new_note();
                let Screen::Note(i) = self.screen else { return false };
                i
            }
        };
        // Still called what it was called when it was made.
        let fresh = { let n = &self.notes[i].name; n.starts_with("Untitled") || n.starts_with(&store::date(self.notes[i].made)) };
        let blank = { let n = &self.notes[i]; n.live_items().next().is_none() && n.alive().all(|q| n.questions[q].auto) && n.pages.iter().all(|p| p.back.is_none()) };
        let order: Vec<Option<usize>> = (0..self.notes[i].pages.len()).map(Some).chain(vec![None; count as usize]).collect();
        if self.screen == Screen::Note(i) {
            self.stop_typing(true);
            self.cancel();
            self.selection = None;
            self.hint = None;
            self.word_hint = None;
            self.close_question_panel();
            self.focus = None;
            self.hint_open = Ease::at(0.0);
            self.premise_pick = None;
        }
        self.aid = Aid::default();
        let n = &mut self.notes[i];
        n.arrange(&order[if blank { n.pages.len() } else { 0 }..]);
        let from = n.pages.len() - count as usize;
        for k in 0..count {
            n.pages[from + k as usize].back = Some(first + k);
        }
        // The proven text layer of each imported page, stored with the
        // page it was extracted from. A layer whose page size could not
        // be read stores nothing (its spans list is empty anyway).
        for (k, layer) in layers.iter().enumerate().take(count as usize) {
            if layer.width > 0.0 && layer.height > 0.0 {
                n.pages[from + k].text = Some(crate::pdftext::to_page_text(layer));
            }
        }
        if blank && fresh && !name.is_empty() {
            n.name = name.into();
        }
        // Part of the same undo step as the pages.
        let (found, unlaid) = if self.shelf.prefs.find { self.box_questions(i, from) } else { (0, false) };
        if self.screen == Screen::Note(i) {
            self.ink_changed();
            self.go_page(from);
        } else {
            self.notes[i].edited = store::now();
            self.touch(i);
        }
        if unlaid {
            self.say("This page couldn't be laid out with room");
        } else {
            match found {
                0 if self.shelf.prefs.find => self.say("No questions found. Draw a box with the Question tool."),
                0 => {}
                1 => self.say("Boxed 1 question"),
                k => self.say(&format!("Boxed {k} questions")),
            }
        }
        // Out of view no frame comes to save these pages, and the next start
        // deletes pictures no saved note names.
        if self.left.is_some() {
            self.save();
        }
        true
    }

    /// The folder pictures live in, if this shell gave the app one.
    pub(crate) fn store_dir(&self) -> Option<PathBuf> {
        self.store.clone()
    }

    /// The picture behind a page or in a note. Each picture is decoded
    /// once and kept in the scene's small cache, so importing, boxing
    /// and drawing a page never decode it twice.
    pub(crate) fn picture(&mut self, id: Id) -> Option<store::Bitmap> {
        if let Some(b) = self.scene.decoded(id) {
            return Some(b);
        }
        let b = if id >= demo::BUILT_IN {
            demo::built_in(id)?
        } else {
            store::picture(self.store.as_deref()?, id)?
        };
        self.scene.remember(id, &b);
        Some(b)
    }

    /// Boxes the questions printed on note `i`'s pages, from page `from` on.
    /// Makes no undo step. The flag says a page holding questions was left
    /// as it was because no safe layout with room opened for it: no blank
    /// band to cut in, questions in columns, or a band taller than a page.
    /// The caller tells the writer, instead of leaving the page unlaid in
    /// silence.
    fn box_questions(&mut self, i: usize, from: usize) -> (usize, bool) {
        // Boxing renumbers the questions, so remember each box's ink first:
        // verdicts and seen lines follow their ink to the new numbers, and
        // boxes holding newly adopted ink start unseen instead of primed.
        let before: Vec<Option<crate::read::Sig>> = (0..self.notes[i].questions.len())
            .map(|q| self.notes[i].questions[q].alive.then(|| crate::read::signature(&self.notes[i], q)))
            .collect();
        let mut made = 0;
        let mut unlaid = false;
        let mut k = from;
        while k < self.notes[i].pages.len() {
            let back = self.notes[i].pages[k].back;
            let Some(b) = back.and_then(|id| self.picture(id)) else {
                k += 1;
                continue;
            };
            if self.shelf.prefs.room {
                // One pass over the print serves both the room layout
                // and, if no safe layout opens, the plain boxes.
                let (found, occ) = crate::find::survey(&b, k == 0);
                match self.lay_out_room(i, k, &b, &found, &occ) {
                    Some(laid) => {
                        made += laid.boxes;
                        k += laid.pages;
                    }
                    None => {
                        unlaid |= !found.is_empty() && crate::room::plan_found(&found, &occ, crate::room::ROOM_UNDER).is_none();
                        let frames: Vec<_> = found.iter().map(|f| f.frame).collect();
                        made += self.notes[i].box_found(k, &frames);
                        k += 1;
                    }
                }
            } else {
                let found = crate::find::questions(&b, k == 0);
                made += self.notes[i].box_found(k, &found);
                k += 1;
            }
        }
        if made > 0 {
            self.notes[i].remap_verdicts(&before);
            let note = &self.notes[i];
            self.read.remap(note, &before);
            retarget_jobs(&mut self.reader_queue, &mut self.reader_flight, note);
            if self.screen == Screen::Note(i) {
                self.close_question_panel();
                self.focus = None;
            }
        }
        (made, unlaid)
    }

    /// Another app handed over a PDF. It comes in as a new worksheet; the
    /// shell answers the `Ask::Pdf` with that file rather than asking.
    pub fn worksheet_in(&mut self) {
        self.go_home();
        self.import_pdf();
    }

    /// The ZIP is readable outside the app. This is an extra screen-lock
    /// check, not encryption; never export stale files after a failed save.
    pub(crate) fn backup_notes(&mut self) {
        self.save();
        if self.shelf_unsaved || self.notes.iter().any(|n| n.unsaved) {
            self.say("Couldn't save the notes for backup. Try again.");
            return;
        }
        self.asks.push(Ask::Backup);
    }

    /// A backup is now unpacked.
    pub fn restored(&mut self) {
        let Some(dir) = self.store.clone() else { return };
        let from = dir.join("restore");
        // Whatever is counted in memory is written first, so the merge
        // below sees it.
        self.save();
        let had_pin = self.shelf.prefs.pin.is_some();
        match store::restore(&dir, &from, &mut self.shelf, &self.notes) {
            Ok(store::Restored { notes: v, shut, trashed }) => {
                let n = v.len();
                // Anything the save above could not write is still in memory.
                let held = std::mem::replace(&mut self.progress, crate::progress::load(&dir));
                self.progress_dirty = self.progress.absorb(held) > 0;
                self.notes.extend(v);
                self.shelf_changed();
                self.save();
                let count = |n: usize| if n == 1 { "1 note".into() } else { format!("{n} notes") };
                let pin_note = !had_pin && self.shelf.prefs.pin.is_some();
                let msg = match (n, shut, trashed) {
                    (0, 0, 0) => "You already have everything in that backup".into(),
                    (0, 0, 1) => "1 note in that backup is in Trash".into(),
                    (0, 0, t) => format!("{t} notes in that backup are in Trash"),
                    (0, s, _) => format!("{} in that backup won't open", count(s)),
                    (n, 0, 0) => format!("Brought back {}", count(n)),
                    (n, 0, t) => format!("Brought back {}. {t} more in Trash.", count(n)),
                    (n, s, _) => format!("Brought back {}. {s} more won't open.", count(n)),
                };
                if pin_note && n > 0 {
                    let extra = match (shut, trashed) {
                        (0, 0) => String::new(),
                        (s, 0) => format!(" {s} more won't open."),
                        (0, t) => format!(" {t} more in Trash."),
                        (s, t) => format!(" {s} more won't open and {t} more in Trash."),
                    };
                    self.say(&format!("Brought back {n} notes. Use the backup's PIN.{extra}"));
                } else {
                    self.say(&msg);
                }
            }
            Err(store::RestoreError::MissingPin) => self.say("Backup has locked notes but no PIN. Set a PIN and retry."),
            Err(store::RestoreError::NotBackup) => self.say("That isn't a SmartNotes backup"),
            Err(store::RestoreError::Copy(_)) => self.say("Couldn't bring back the backup. Is the tablet full?"),
        }
        let _ = std::fs::remove_dir_all(from);
        self.measure();
    }

    /// Works out how much room the notes take up.
    pub(crate) fn measure(&mut self) {
        self.room = self.store.as_deref().map_or(0, store::room);
    }

    fn export(&mut self, i: usize, how: Hit) {
        let Some(dir) = self.store.clone() else { return };
        self.save();
        let path = self.next_export(&dir);
        match crate::export::pdf(&self.notes[i], &self.scene.text, self.shelf.prefs.sums, &dir).and_then(|b| std::fs::write(&path, b)) {
            Ok(()) => {
                let name = self.notes[i].name.clone();
                let page = page_at(self.camera.to_world(0.0, self.h / 2.0)[1]).min(self.notes[i].pages.len() - 1);
                self.asks.push(match how {
                    Hit::Share => Ask::Share(path, name),
                    Hit::Print => Ask::Print(path, name),
                    Hit::SavePicture => Ask::Shot(path, name, page),
                    _ => Ask::Export(path, name),
                });
            }
            Err(_) => self.say("Couldn't make the PDF"),
        }
    }

    fn stop_recording(&mut self) {
        let Some((id, since)) = self.recording.take() else { return };
        self.asks.push(Ask::StopRecording);
        if let (Screen::Note(i), Some(since)) = (self.screen, since) {
            self.notes[i].clips.push(Clip { id, seconds: (self.now - since).round() as u32 });
            self.touch(i);
        }
    }

    /// The shell stopped an active recording itself (for example when the
    /// Android activity went into `onStop`), finalizing the clip on disk.
    /// Saved at once: out of view no frame comes, and the next start deletes
    /// the sound of a clip no saved note names.
    pub fn recording_stopped(&mut self) {
        let Some((id, since)) = self.recording.take() else { return };
        if let (Screen::Note(i), Some(since)) = (self.screen, since) {
            self.notes[i].clips.push(Clip { id, seconds: (self.now - since).round() as u32 });
            self.touch(i);
            self.save();
        }
        self.dirty = true;
    }

    /// The recorder really started, after any permission or setup wait.
    pub fn recording_started(&mut self, id: Id, at: f64) {
        if self.recording.is_some_and(|(r, _)| r == id) {
            self.recording = Some((id, Some(at)));
            self.dirty = true;
        }
    }

    /// The microphone isn't available. A late answer about an earlier
    /// recording says nothing about the one running now.
    pub fn recording_failed(&mut self, id: Id) {
        if self.recording.is_none_or(|(r, _)| r != id) {
            return;
        }
        self.recording = None;
        self.say("SmartNotes needs the microphone to record");
    }

    fn stop_playing(&mut self) {
        if self.playing.take().is_some() {
            self.asks.push(Ask::StopPlaying);
            self.ink_stale = true;
        }
    }

    /// The recording reached its end.
    pub fn played(&mut self) {
        self.playing = None;
        self.ink_stale = true;
        self.dirty = true;
    }

    // ---- undo ----

    pub fn undo(&mut self) {
        self.live_ribbon = None;
        self.step(false);
    }

    pub fn redo(&mut self) {
        self.live_ribbon = None;
        self.step(true);
    }

    /// Undoes the last step, or redoes the next one.
    fn step(&mut self, forward: bool) {
        self.cancel();
        self.cancel_aid();
        self.tip_drag = None;
        self.selection = None;
        // A completion mark is metadata, not ink: undoing it must not throw
        // away the checker's marks on every other line. The typeset choice
        // is the same kind of mark, and needs the ink redrawn either way.
        // Undoing or redoing a reading correction changes what the checker
        // was told, so old verdicts must be dropped and read again.
        let (mark, frame, whole, corrections, touches_typing) = {
            let undo = self.note().and_then(|n| if forward { n.undone.last() } else { n.done.last() });
            let mark = matches!(undo, Some(Undo::Completed(_) | Undo::Formatted(_)));
            let frame = match undo { Some(Undo::Frame(q)) => Some(*q), _ => None };
            let whole = matches!(undo, Some(Undo::All(_)));
            let corrections = matches!(undo, Some(Undo::Corrections(_)));
            let touches_typing = match (&self.typing, undo) {
                (Some(Typing { field: Field::Words(k, _), .. }), Some(u)) => match u {
                    Undo::Flip(ids) => ids.contains(k),
                    Undo::Swap(old) => old.iter().any(|(i, _)| i == k),
                    Undo::All(_) => true,
                    _ => false,
                },
                _ => false,
            };
            (mark, frame, whole, corrections, touches_typing)
        };
        let pages = self.note().and_then(|n| if forward { n.undone.last() } else { n.done.last() }).is_some_and(|u| matches!(u, Undo::All(_)));
        let places = |app: &App| {
            [app.shown_question_panel(), app.focus].map(|q| {
                let (n, q) = (app.note()?, q?);
                // Only a step that may move pages compares what a box holds:
                // any other can change the writing of the same box.
                Some((n.box_place(q)?, if pages { n.box_holds(q) } else { None }))
            })
        };
        let before = places(self);
        let moved = self.note_mut().is_some_and(|n| if forward { n.redo() } else { n.undo() });
        if !moved {
            return;
        }
        // Undoing a page move or found questions renumbers the boxes. Let go
        // of a number that now stands for another one.
        let after = places(self);
        if after[0] != before[0] {
            self.close_question_panel();
        }
        if after[1] != before[1] && after[1].is_some() {
            self.focus = None;
            self.focus_fade.go(0.0, self.now, 0.2);
        }
        // An undo can take away or alter the item a text box is editing, so
        // the box is closed rather than left holding stale `was`/text state.
        if let Some(Typing { field: Field::Words(k, _), .. }) = &self.typing {
            let k = *k;
            let kept = !touches_typing
                && self.note().is_some_and(|n| matches!(n.items().get(k), Some(i) if i.alive && matches!(i.body, Body::Words { .. })));
            if !kept {
                self.typing = None;
                self.aid.equation = false;
                self.asks.push(Ask::Keyboard(Keys::Off));
                self.dirty = true;
            }
        }
        if mark {
            self.ink_stale = true;
            if let Screen::Note(i) = self.screen {
                self.touch(i);
            }
        } else if corrections {
            if let Screen::Note(i) = self.screen {
                let note_id = self.notes[i].id;
                let qs: Vec<usize> = (0..self.notes[i].questions.len()).collect();
                for q in qs {
                    self.read.invalidate_question(note_id, q);
                }
                self.notes[i].forget_verdicts();
            }
            self.invalidate_reader(false);
            self.ink_changed();
        } else if let Some(q) = frame {
            self.check_unread();
            self.question_ink_changed(q);
        } else {
            if whole {
                self.check_unread();
            }
            self.ink_changed();
        }
    }

    /// After boxes went, came back or changed their numbers: blank pages
    /// without a box check their ink on their own again, and a question that
    /// has no marks is read. The scheduler may have seen the same ink under
    /// that number before, and would take it for old news.
    fn check_unread(&mut self) {
        let reader = self.reader_active();
        let Screen::Note(i) = self.screen else { return };
        let n = &mut self.notes[i];
        if reader {
            n.adopt_blank_pages();
        }
        for q in n.alive().filter(|q| !n.line_sigs.contains_key(q)) {
            self.read.invalidate_question(n.id, q);
        }
    }

    /// The pen is hovering, so a palm may be down.
    pub fn hover(&mut self, now: f64) {
        self.last_pen = now;
    }

    /// The system back button. False means the app should close.
    pub fn back(&mut self) -> bool {
        self.dirty = true;
        if self.live.is_some() {
            self.cancel();
            self.cancel_aid();
            return true;
        }
        self.cancel_aid();
        if self.pad.take().is_some() || self.sure.take().is_some() {
        } else if self.typing.is_some() {
            self.stop_typing(false);
        } else if self.menu.take().is_some() || self.selection.take().is_some() || std::mem::take(&mut self.picked).active {
        } else if self.qpanel.is_some() {
            self.close_question_panel();
        } else if self.reading || self.panel {
            (self.reading, self.panel) = (false, false);
        } else if self.focus.is_some() {
            self.look_at(None);
        } else if self.full {
            self.set_full(false);
        } else if self.screen != Screen::Library {
            self.leave_for_home();
        } else if self.drawer && self.drawer_over() {
            self.slide_drawer(false);
        } else if self.section != Section::All {
            (self.section, self.tag) = (Section::All, None);
        } else {
            return false;
        }
        true
    }

    pub(crate) fn question_ink_changed(&mut self, q: usize) {
        if let Some(note) = self.note() {
            self.read.reframe(note.id, q);
        }
        self.ink_changed();
    }

    /// Call after any change to the page.
    pub(crate) fn ink_changed(&mut self) {
        self.ink_stale = true;
        self.dirty = true;
        if let Screen::Note(i) = self.screen {
            let dropped = prune_verdicts(&mut self.notes[i]);
            for q in dropped {
                self.read.invalidate_question(self.notes[i].id, q);
            }
        }
        self.live_tip = None;
        self.invalidate_reader(true);
        let Screen::Note(i) = self.screen else {
            self.read.ink_changed(None, self.now);
            return;
        };
        self.read.ink_changed(Some(&self.notes[i]), self.now);
        self.notes[i].edited = store::now();
        self.touch(i);
        let n = &self.notes[i];
        let (now, solved) = (self.now, &mut self.solved);
        solved.retain(|&q, _| q < n.questions.len());
        for q in 0..n.questions.len() {
            if n.questions[q].alive && n.solved(q) {
                solved.entry(q).or_insert(now);
            } else {
                solved.remove(&q);
            }
        }
        let gone = |q: usize| n.questions.get(q).is_none_or(|q| !q.alive);
        match self.hint {
            Some((q, _)) if gone(q) => self.hint = None,
            Some((q, l)) if n.lines(q).get(l).is_none_or(|l| l.state != State::Wrong) => self.hint_open.go(0.0, now, 0.3),
            _ => {}
        }
        if self.focus.is_some_and(gone) {
            self.look_at(None);
        }
        self.refresh_word_hint();
    }

    /// How many proved steps the focused question has left, for the quiet
    /// dot cue: None when there is no plan the checker proves end to end.
    /// Cached by ink and verdict revision, so drawing a settled page does
    /// no checker work and schedules no wake.
    pub(crate) fn steps_left(&mut self, q: usize) -> Option<usize> {
        let Screen::Note(i) = self.screen else { return None };
        let (rev, states) = (self.notes[i].rev(), self.notes[i].states_rev());
        if let Some((cq, cr, cs, left)) = self.steps_cue {
            if cq == q && cr == rev && cs == states {
                return left;
            }
        }
        let left = self.plan_left(q);
        self.steps_cue = Some((q, rev, states, left));
        left
    }

    /// The plan behind the cue, or None. Only a question whose written lines
    /// are all proved (its premise included) has one; the plan itself is
    /// checked step by step in `crate::steps`.
    fn plan_left(&self, q: usize) -> Option<usize> {
        let Screen::Note(i) = self.screen else { return None };
        let n = &self.notes[i];
        if n.questions.get(q).is_none_or(|question| !question.alive) {
            return None;
        }
        let states = n.line_states().get(&q)?;
        let texts = n.line_texts.get(&q)?;
        if texts.is_empty() || states.len() != texts.len() {
            return None;
        }
        // Every written line must be proved; the premise is the given.
        let proved = states
            .iter()
            .all(|state| matches!(state, LineState::Premise) || crate::model::verdict(state) == State::Right);
        if !proved {
            return None;
        }
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        crate::steps::steps_left(&texts)
    }

    fn open_hint(&mut self, q: usize, l: usize) {
        if self.note().is_none_or(|n| n.questions.get(q).is_none_or(|q| q.script.is_none())) {
            return;
        }
        self.word_hint = None;
        self.live_tip = None;
        self.hint = Some((q, l));
        self.hint_open = Ease::at(0.0);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    fn open_live_tip(&mut self, q: usize, l: usize) {
        let Screen::Note(i) = self.screen else { return };
        if self.notes[i].questions.get(q).is_none_or(|q| !q.alive || q.script.is_some()) {
            return;
        }
        let Some(line) = self.notes[i].lines(q).get(l).copied() else { return };
        let frame = self.notes[i].questions[q].frame;
        let fb = self.live_feedback(i, q, l);
        self.note_help_handwritten(i, q, l);
        let x = line.left.max(frame.x + 16.0);
        let w = (frame.right() - x - 24.0).max(180.0);
        // Adaptively attach an already-cached AI explanation (zero network call).
        let cached_explain = self
            .explain_context_for(i, q, l)
            .filter(|_| self.explainer.can_send())
            .and_then(|ctx| self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)).map(str::to_string))
            .map(ExplainUi::Done);
        self.hint = None;
        self.word_hint = None;
        self.tip_shown = None;
        self.live_tip = Some(LiveTip {
            q,
            line: l,
            bottom: line.bottom,
            x,
            w,
            size: line.bottom - line.top,
            message: fb.message,
            answer: fb.answer,
            wrong_text: fb.wrong_text,
            wrong_span: fb.wrong_span,
            ghost_text: fb.ghost_text,
            ghost_changed: fb.ghost_changed,
            final_answer: fb.final_answer,
            reveal: TipReveal::Issue,
            explain: cached_explain,
        });
        self.hint_open = Ease::at(0.0);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    /// The level a tip shows next: the corrected step, then the answer. A
    /// tip with no corrected step but an answer goes straight to it.
    pub(crate) fn next_tip_level(tip: &LiveTip) -> TipReveal {
        let has_answer = Self::tip_has_distinct_answer(tip);
        match tip.reveal {
            TipReveal::Issue if tip.ghost_text.is_some() => TipReveal::Equation,
            TipReveal::Issue | TipReveal::Equation if has_answer => TipReveal::Answer,
            r => r,
        }
    }

    /// Whether a tip's answer says more than its corrected step does.
    pub(crate) fn tip_has_distinct_answer(tip: &LiveTip) -> bool {
        let norm = |s: &str| s.chars().filter(|c| !c.is_whitespace()).collect::<String>();
        // Under a corrected step only `final_answer` is drawn as a row, so
        // only it makes a further level there; with no step the short
        // answer shows as words.
        let answer = match tip.ghost_text {
            Some(_) => tip.final_answer.as_deref(),
            None => tip.final_answer.as_deref().or(tip.answer.as_deref()),
        }
        .filter(|a| !a.trim().is_empty());
        match (tip.ghost_text.as_deref(), answer) {
            (Some(eq), Some(ans)) => norm(eq) != norm(ans),
            (None, Some(_)) => true,
            _ => false,
        }
    }

    /// How far the open tip is being pulled right now (0 when no finger is).
    pub(crate) fn tip_pulling(&self) -> f32 {
        if self.tip_drag.is_some() { self.tip_pull } else { 0.0 }
    }

    /// Shows one more level of an open tip, if it has one.
    fn advance_live_tip(&mut self, q: usize, l: usize) {
        if let Some(tip) = self.live_tip.as_mut().filter(|t| t.q == q && t.line == l) {
            let next = Self::next_tip_level(tip);
            if next > tip.reveal {
                tip.reveal = next;
                self.dirty = true;
            }
        }
    }

    /// Closes an open live tip and records its dismissal so adaptive auto-open
    /// won't pop the same mistake right back up until the line is edited.
    fn dismiss_live_tip(&mut self, q: usize, l: usize) {
        let Screen::Note(i) = self.screen else { return };
        if self.live_tip.as_ref().is_some_and(|t| t.q == q && t.line == l) {
            if let Some(note) = self.notes.get(i) {
                if let Some(text) = note.line_texts.get(&q).and_then(|ts| ts.get(l)) {
                    let trimmed = text.trim();
                    if !trimmed.is_empty() {
                        self.dismissed_tips.insert((note.id, q, l, trimmed.to_string()));
                    }
                }
            }
            self.hint_open.go(0.0, self.now, 0.25);
            self.dirty = true;
        }
    }

    /// Advances or closes a wrong-step tip during a single-finger/mouse drag.
    /// - Drag down on closed/Issue -> Equation (proved corrected equation).
    /// - Drag down on Equation (especially the equation row) -> Answer.
    /// - Drag up anywhere on an open tip -> close immediately.
    fn handle_tip_drag(&mut self, p: &Pointer) -> bool {
        if self.pinch.is_some() || self.touches.down.len() > 1 {
            self.tip_drag = None;
            return false;
        }
        let Some(mut td) = self.tip_drag.filter(|td| td.id == p.id) else {
            return false;
        };
        if td.closed {
            return true;
        }
        let dy = p.y - td.start_y;
        const DRAG_UP_CLOSE: f32 = -22.0;
        const DRAG_DOWN_EXPAND: f32 = 26.0;
        // How far a finger may wobble and still tap.
        const SLOP: f32 = 12.0;
        if dy <= DRAG_UP_CLOSE && td.start_reveal.is_some() {
            td.moved = true;
            td.closed = true;
            self.pressed = None;
            self.held = None;
            self.tip_drag = Some(td);
            self.dismiss_live_tip(td.q, td.line);
            return true;
        }
        if dy >= DRAG_DOWN_EXPAND && !td.advanced {
            td.moved = true;
            td.advanced = true;
            self.pressed = None;
            self.held = None;
            if td.start_reveal.is_none() {
                self.open_live_tip(td.q, td.line);
            }
            self.advance_live_tip(td.q, td.line);
            self.tip_pull = 0.0;
            td.start_y = p.y;
            self.tip_drag = Some(td);
            return true;
        }
        // Until a level is reached, the tip follows the finger: the next
        // level shows through on the way down, the tip fades on the way up.
        // Past a small slop it is a pull, not a tap, so letting go short of
        // a level leaves the tip as it was.
        let open = td.start_reveal.is_some() && !td.advanced;
        // The slop matches a finger tap's usual wobble, so a slightly shaky
        // tap still shows the next level or closes the tip.
        if open && dy.abs() > SLOP && !td.moved {
            td.moved = true;
            self.pressed = None;
            self.tip_drag = Some(td);
        }
        // Nothing moves under the finger until it is a pull, so a release
        // inside the slop is a plain tap on an unchanged tip.
        let pull = if open && td.moved {
            // Measured from the slop's edge, so the tip starts to move from
            // where it stood instead of jumping.
            let past = (dy.abs() - SLOP).max(0.0).copysign(dy);
            (past / if dy < 0.0 { -(DRAG_UP_CLOSE + SLOP) } else { DRAG_DOWN_EXPAND - SLOP }).clamp(-1.0, 1.0)
        } else {
            0.0
        };
        if (pull - self.tip_pull).abs() > 0.02 {
            self.tip_pull = pull;
            self.dirty = true;
        }
        // Consume vertical drag motion inside an open tip card/equation row so
        // dragging up to close or down to expand never scrolls the canvas
        // underneath even after `self.pressed` clears at 18px.
        td.moved || (open && dy.abs() > 6.0) || (td.start_reveal.is_some() && td.from_card)
    }

    /// Adaptively opens the local wrong-step explanation for the newest
    /// un-dismissed root `Wrong` line in question `q` (never carried or grey,
    /// and never while actively drawing/typing/browsing a menu).
    fn maybe_auto_open_live_tip(&mut self, q: usize) {
        if self.reading
            || self.live.is_some()
            || self.typing.is_some()
            || self.menu.is_some()
            || self.sure.is_some()
            || self.pad.is_some()
        {
            return;
        }
        let Screen::Note(i) = self.screen else { return };
        let Some(note) = self.notes.get(i) else { return };
        if note.questions.get(q).is_none_or(|qq| !qq.alive || qq.script.is_some()) {
            return;
        }
        let note_id = note.id;
        let Some(states) = note.line_states().get(&q) else { return };
        let texts = note.line_texts.get(&q);
        let target = (0..states.len()).rev().find(|&l| {
            if !matches!(states.get(l), Some(LineState::Wrong { .. })) {
                return false;
            }
            let text = texts.and_then(|t| t.get(l)).map(String::as_str).unwrap_or("").trim();
            !text.is_empty() && !self.dismissed_tips.contains(&(note_id, q, l, text.to_string()))
        });
        if let Some(l) = target {
            self.open_live_tip(q, l);
        }
    }

    // ---- online explanations of a proven-wrong step ----
    //
    // Decoration only. These methods read checker output, hand one bounded
    // request to the shell transport, and show the reply labelled as the
    // model's words. Nothing here writes a line state, so no reply can
    // change a verdict, rewrite a step or mark a question solved.

    /// The provider settings core knows: address, model, and whether the
    /// shell holds a key. Never the key itself.
    pub fn explainer_settings(&self) -> &ExplainerSettings {
        &self.explainer
    }

    /// The shell loads its saved provider settings at startup. Changing them
    /// retires any reply still in flight for the old provider.
    pub fn apply_explainer_settings(&mut self, settings: ExplainerSettings) {
        self.explainer = settings;
        // The applied settings replace the old ones in fact, not only in
        // the copy: cached words, a shown explanation or consent card,
        // and any queued or in-flight request for the old provider go.
        self.revoke_explainer_cache();
        self.explain_endpoint = None;
        self.explain_model = None;
        self.explain_key.clear();
        self.explainer_error.clear();
        self.explainer_pending = None;
        self.explainer_before = None;
        self.clear_explainer_models();
        self.dirty = true;
    }

    fn clear_explainer_models(&mut self) {
        self.explain_models.clear();
        self.explain_models_for.clear();
        self.explain_models_note.clear();
        // A list still queued never reaches the shell. One the shell already
        // took stays, and the button keeps saying Loading, until it answers
        // or its deadline passes; its reply is dropped if the address has
        // changed.
        let queued = self.explain_request.as_ref().map(|r| r.id);
        if self.explain_models_flight.as_ref().is_some_and(|f| Some(f.0) == queued) {
            self.explain_request = None;
            self.explain_models_flight = None;
        }
        self.explain_models_loading = self.explain_models_flight.is_some();
        self.explain_models_filter.clear();
        self.explain_models_scope = explainer::ModelScope::Free;
        self.explain_models_limit = FIRST_MODELS;
    }

    /// Turning online explaining off in fact: forget every cached answer,
    /// take down anything on screen, and retire the flight and any queued
    /// request, so removing the key, changing the destination or revoking
    /// consent leaves nothing behind to show and nothing still to send.
    /// A reply the shell already took can still land, but with no flight
    /// left it is dropped without touching a newer tip.
    fn revoke_explainer_cache(&mut self) {
        self.explain_cache.clear();
        self.explainer_gen += 1;
        self.explain_flight = None;
        // A model list still queued here never reaches the shell, so it is
        // retired with the request. One the shell already took stays: its
        // reply is still wanted while the same address is shown, and the
        // shell stays busy with it until it answers or its deadline passes.
        let queued = self.explain_request.take().map(|r| r.id);
        if queued.is_some() && self.explain_models_flight.as_ref().map(|f| f.0) == queued {
            self.explain_models_flight = None;
            self.explain_models_loading = false;
        }
        if let Some(tip) = &mut self.live_tip {
            tip.explain = None;
        }
    }

    /// The shell reports whether it durably took the last save: the settings
    /// write persisted and the key operation landed. A failure keeps the
    /// old settings and forgets cached answers; a removal confirmed here
    /// turns online explaining off in fact as well as in the copy.
    pub fn explainer_saved(&mut self, ok: bool) {
        let Some(pending) = self.explainer_pending.take() else { return };
        let before = self.explainer_before.take();
        if ok {
            match pending {
                ExplainerPending::Stored => {
                    self.explainer.key_saved = true;
                    self.say("Explainer settings saved");
                }
                ExplainerPending::Removed => {
                    self.explainer.key_saved = false;
                    self.revoke_explainer_cache();
                    self.say("Saved key removed");
                }
                ExplainerPending::SettingsOnly => self.say("Explainer settings saved"),
            }
        } else {
            // Keep the old state: the address, model and saved-key flag the
            // shell still holds are the ones restored here.
            if let Some(before) = before {
                self.explainer = before;
            }
            self.revoke_explainer_cache();
            match pending {
                ExplainerPending::Stored => self.say("Couldn't save the key securely"),
                ExplainerPending::Removed => self.say("Couldn't remove the saved key"),
                ExplainerPending::SettingsOnly => self.say("Couldn't save explainer settings"),
            }
        }
        self.dirty = true;
    }

    /// What the AI page shows for the address field.
    /// Fill the address and model fields from a free preset. Like typing
    /// them, this is only a draft until Save, and a new origin still drops
    /// a saved key there.
    pub(crate) fn pick_explainer_preset(&mut self, k: u8) {
        let Some(p) = explainer::FREE_PRESETS.get(k as usize) else { return };
        if self.explainer_preset_shown() == Some(k as usize) {
            // Already shown: keep whatever model was picked for it.
            return;
        }
        // A key typed on one provider's pane is that provider's; it never
        // follows the writer to another pane, where Save would send it.
        self.explain_key.clear();
        if self.explain_models_for != p.base_url {
            self.clear_explainer_models();
        }
        if self.explainer.base_url.trim().trim_end_matches('/') == p.base_url && self.explainer.configured() {
            // Back to the saved provider: show what is saved, model included.
            self.explain_endpoint = None;
            self.explain_model = None;
        } else {
            self.explain_endpoint = Some(p.base_url.to_string());
            self.explain_model = Some(p.model.to_string());
        }
        self.explainer_error.clear();
        self.say(p.note);
        self.dirty = true;
    }

    /// The active base URL shown on the AI page (unsaved draft or saved).
    pub(crate) fn explain_shown_base(&self) -> &str {
        self.explain_endpoint
            .as_deref()
            .unwrap_or(&self.explainer.base_url)
            .trim()
            .trim_end_matches('/')
    }

    /// The free preset whose base URL matches the shown address, if any.
    pub(crate) fn explainer_preset_shown(&self) -> Option<usize> {
        let base = self.explain_shown_base();
        explainer::FREE_PRESETS.iter().position(|p| p.base_url == base)
    }

    /// The models offered as tappable chips: live catalog results when fetched
    /// for the current endpoint, otherwise the active preset's curated list.
    pub(crate) fn explainer_model_choices(&self) -> (Vec<String>, bool) {
        let base = self.explain_shown_base();
        if !self.explain_models.is_empty() && self.explain_models_for == base {
            return (self.explain_models.clone(), true);
        }
        if let Some(p) = explainer::preset_for_url(base) {
            return (p.suggested_models.iter().map(|s| (*s).to_string()).collect(), false);
        }
        (Vec::new(), false)
    }

    /// Parsed entries for the active model list, mirroring `explainer_model_choices`.
    pub(crate) fn explainer_model_entries(&self) -> (Vec<explainer::ModelEntry>, bool) {
        let (choices, is_live) = self.explainer_model_choices();
        let entries = choices
            .into_iter()
            .map(|slug| explainer::parse_model_entry(&slug))
            .collect();
        (entries, is_live)
    }

    /// Deterministic tab list for the Models card (`0 = Free`, `1 = All`,
    /// `2.. = top sub-providers`). Used by both `draw_explainer_models` and
    /// `pick_explainer_model_tab` so indices always agree.
    pub(crate) fn explainer_model_tabs(&self, entries: &[explainer::ModelEntry]) -> Vec<(explainer::ModelScope, String, usize)> {
        let free_count = entries
            .iter()
            .filter(|e| e.tier != explainer::ModelTier::Standard && !e.is_variant_noise)
            .count();
        let mut tabs = Vec::new();
        if free_count > 0 {
            tabs.push((explainer::ModelScope::Free, format!("Auto & Free ({free_count})"), free_count));
        }
        tabs.push((explainer::ModelScope::All, format!("All ({})", entries.len()), entries.len()));
        let include_std = free_count == 0 || matches!(self.explain_models_scope, explainer::ModelScope::All);
        for (name, count) in explainer::model_sub_providers(entries, include_std).into_iter().take(8) {
            if name == "Auto" && free_count > 0 && !matches!(self.explain_models_scope, explainer::ModelScope::SubProvider(ref s) if s == "Auto") {
                continue;
            }
            tabs.push((explainer::ModelScope::SubProvider(name.clone()), format!("{name} ({count})"), count));
        }
        if let explainer::ModelScope::SubProvider(ref active) = self.explain_models_scope {
            if !tabs.iter().any(|(s, _, _)| s == &self.explain_models_scope) {
                let count = entries.iter().filter(|e| e.sub_provider == *active).count();
                tabs.push((self.explain_models_scope.clone(), format!("{active} ({count})"), count));
            }
        }
        tabs
    }

    pub(crate) fn pick_explainer_model_tab(&mut self, index: u16) {
        let (entries, _) = self.explainer_model_entries();
        let tabs = self.explainer_model_tabs(&entries);
        let Some((scope, _, _)) = tabs.get(index as usize) else { return };
        self.explain_models_scope = scope.clone();
        self.explain_models_limit = FIRST_MODELS;
        self.dirty = true;
    }

    pub(crate) fn clear_explainer_model_filter(&mut self) {
        self.explain_models_filter.clear();
        self.explain_models_limit = FIRST_MODELS;
        self.dirty = true;
    }

    /// Select one model chip from the displayed list.
    pub(crate) fn pick_explainer_model(&mut self, index: u16) {
        let (choices, _) = self.explainer_model_choices();
        // Pick from the list the row was drawn from; a list that changed
        // since then has no row for this tap.
        if !self.explain_models_drawn.is_empty() && self.explain_models_drawn != choices {
            return;
        }
        let Some(model) = choices.get(index as usize) else { return };
        self.explain_model = Some(model.clone());
        self.explainer_error.clear();
        self.say(&format!("Model set to {model}. Tap Save to keep it."));
        self.dirty = true;
    }

    /// Queue a `GET {base}/models` catalog request through the shell's
    /// existing explainer transport. Always uses `key_optional: true` so
    /// public catalogs (Kilo, OpenRouter) load even before entering a key,
    /// and carries the saved key only to the saved provider's own origin,
    /// and never while a save is still on its way.
    pub(crate) fn request_explainer_models(&mut self) {
        if self.explain_request.is_some()
            || self.explain_flight.is_some()
            || self.explain_models_flight.is_some()
        {
            self.say("Wait for the current request to finish.");
            return;
        }
        // Until a save is confirmed the shell may hold either key, so a list
        // would have to go without one and could fail for that alone.
        if self.explainer_pending.is_some() {
            self.say("Wait for the explainer settings to save");
            return;
        }
        let base = self.explain_shown_base().to_string();
        let endpoint = match explainer::parse_endpoint(&base) {
            Ok(endpoint) => endpoint,
            Err(message) => {
                self.explainer_error = message.clone();
                self.say(&message);
                return;
            }
        };
        let url = endpoint.models_url();
        // The saved key goes only to the saved provider's own origin. A
        // provider being browsed, or an address only typed, gets no key.
        let saved_origin = explainer::parse_endpoint(&self.explainer.base_url).ok().map(|e| e.origin());
        let with_key = saved_origin.is_some_and(|o| o == endpoint.origin()) && (self.explainer.key_saved || self.explainer.key_from_environment);
        self.explain_serial += 1;
        let id = self.explain_serial;
        self.explain_models_loading = true;
        self.explain_models_note.clear();
        let deadline = self.now + explainer::TIMEOUT_SECS as f64 + explainer::EXPIRY_SLACK_SECS;
        self.explain_models_flight = Some((id, base, self.explainer_gen, deadline, with_key));
        self.explain_request = Some(ExplainerRequest::catalog(id, url, with_key));
        self.dirty = true;
    }

    fn finish_models(&mut self, id: u64, reply: ExplainerReply) -> bool {
        let Some((fid, base, generation, deadline, sent_key)) = self.explain_models_flight.take() else {
            return false;
        };
        if fid != id {
            self.explain_models_flight = Some((fid, base, generation, deadline, sent_key));
            return false;
        }
        self.explain_models_loading = false;
        // A list for an address no longer shown is dropped: switching
        // providers or typing an address keeps the generation, so the
        // address alone decides.
        if self.explain_shown_base() != base {
            return false;
        }
        match explainer::parse_models_reply(&reply) {
            Ok(models) => {
                let count = models.len();
                let free_count = models
                    .iter()
                    .map(|id| explainer::parse_model_entry(id))
                    .filter(|e| e.tier != explainer::ModelTier::Standard && !e.is_variant_noise)
                    .count();
                self.explain_models_for = base;
                self.explain_models = models;
                self.explain_models_filter.clear();
                self.explain_models_scope = if free_count > 0 {
                    explainer::ModelScope::Free
                } else {
                    explainer::ModelScope::All
                };
                self.explain_models_note = if free_count > 0 {
                    format!("{count} models · {free_count} free & auto · grouped by provider")
                } else {
                    format!("{count} models · grouped by provider")
                };
            }
            // A list for a provider that is not the saved one went out with
            // no key, so a refusal says nothing about the key typed here.
            Err(explainer::ExplainerError::Unauthorized) if !sent_key => {
                self.explain_models_note = "This provider lists its models only with a key. Save its key, then load them.".into();
            }
            Err(err) => {
                self.explain_models_note = err.message();
            }
        }
        self.dirty = true;
        true
    }

    pub(crate) fn explain_endpoint_word(&self) -> String {
        match &self.explain_endpoint {
            Some(text) => text.clone(),
            None if self.explainer.base_url.is_empty() => "Not set".into(),
            None => self.explainer.base_url.clone(),
        }
    }

    /// What the AI page shows for the key field. The key is never shown.
    /// A key from the environment wins over a saved one, because the shell
    /// resolves it first; it is never persisted or removed by a save.
    pub(crate) fn explain_key_word(&self) -> String {
        if !self.explain_key.is_empty() {
            "Typed - not saved yet".into()
        } else if self.explainer.key_from_environment {
            "from environment".into()
        } else if self.explainer.key_saved && self.explainer_key_follows() {
            "Saved".into()
        } else if explainer::key_optional_for_url(self.explain_shown_base()) {
            "Optional - works without one".into()
        } else {
            "Needed - tap to add".into()
        }
    }

    /// Whether Remove key on the pane shown removes the saved key: it is
    /// that provider's own pane, or the saved address no longer parses and
    /// so belongs to no pane.
    pub(crate) fn explainer_key_owned(&self) -> bool {
        self.explainer.key_saved && (self.explainer_key_follows() || self.explainer.origin().is_none())
    }

    /// Whether the saved key belongs to the address shown. Saving a new
    /// origin drops the key, so another provider's draft never claims it.
    pub(crate) fn explainer_key_follows(&self) -> bool {
        let shown = explainer::parse_endpoint(self.explain_shown_base()).ok().map(|e| e.origin());
        shown.is_some() && shown == self.explainer.origin()
    }

    /// Whether the AI page shows anything Save would change.
    pub(crate) fn explainer_draft_changed(&self) -> bool {
        let base = self.explain_endpoint.as_deref().is_some_and(|e| e.trim().trim_end_matches('/') != self.explainer.base_url.trim().trim_end_matches('/'));
        let model = self.explain_model.as_deref().is_some_and(|m| m.trim() != self.explainer.model.trim());
        base || model || !self.explain_key.is_empty()
    }

    /// Show more of the loaded model list.
    pub(crate) fn more_explainer_models(&mut self) {
        self.explain_models_limit += MORE_MODELS;
        self.dirty = true;
    }

    /// Save the AI-page explainer fields. Validation failures stay on the
    /// page; a valid save goes to the shell's secure store and never calls
    /// the model. A new origin drops the old key, so a key is never silently
    /// sent to a new destination.
    pub(crate) fn save_explainer_settings(&mut self) {
        if self.explainer_pending.is_some() {
            self.say("Wait for the explainer settings to save");
            return;
        }
        let endpoint_raw = self
            .explain_endpoint
            .clone()
            .unwrap_or_else(|| self.explainer.base_url.clone());
        let model_raw = self.explain_model.clone().unwrap_or_else(|| self.explainer.model.clone());
        let endpoint = match explainer::parse_endpoint(&endpoint_raw) {
            Ok(endpoint) => endpoint,
            Err(message) => {
                self.explainer_error = message.clone();
                self.say(&message);
                return;
            }
        };
        let model = match explainer::validate_model(&model_raw) {
            Ok(model) => model,
            Err(message) => {
                self.explainer_error = message.clone();
                self.say(&message);
                return;
            }
        };
        let mut dropped_key = false;
        let new_key = if self.explain_key.trim().is_empty() {
            None
        } else if self.explain_key_for.as_deref() != Some(endpoint.origin().as_str()) {
            // The key was typed for another address than the one saved now:
            // it is never stored for (or sent to) this one. The address and
            // model still save; the key has to be typed again here.
            dropped_key = true;
            None
        } else {
            match explainer::validate_key(&self.explain_key) {
                Ok(key) => Some(key),
                Err(message) => {
                    self.explainer_error = message.clone();
                    self.say(&message);
                    return;
                }
            }
        };
        // A missing or unparseable old address has no origin to match, so
        // it counts as changed: the saved key comes out on any change
        // rather than being kept for an unknown destination. A key from
        // the environment is never removed; it follows the configured
        // address and is shown as such.
        // Removal takes only the shell's saved key out of its store; a key
        // from the environment is untouched by it and keeps following the
        // configured address.
        let origin_changed = self.explainer.origin() != Some(endpoint.origin());
        let remove_key = origin_changed && self.explainer.key_saved;
        // Moving to a new address takes the saved key out of the store. With
        // the typed key dropped, that would leave no key anywhere for an
        // address that needs one, so the save waits, keeping everything as
        // it was, until the key is typed for the new address.
        if dropped_key && remove_key && !explainer::key_optional_for_url(&endpoint_raw) {
            let message = "The key you typed was for another address. Type it again for this one, or clear the key to save without one.".to_string();
            self.explainer_error = message.clone();
            self.say(&message);
            self.dirty = true;
            return;
        }
        // Keep the old settings until the shell confirms the new ones
        // persisted, and forget cached answers when the destination (the
        // full address or the model) actually changes.
        let destination_changed = self.explainer.base_url.trim() != endpoint_raw.trim()
            || self.explainer.model.trim() != model.as_str();
        self.explainer_before = Some(self.explainer.clone());
        if destination_changed || remove_key {
            self.revoke_explainer_cache();
        }
        self.explainer.base_url = endpoint_raw.trim().to_string();
        self.explainer.model = model;
        if self.explain_models_for != self.explainer.base_url.trim_end_matches('/') {
            self.clear_explainer_models();
        }
        self.explainer_pending = Some(if new_key.is_some() {
            ExplainerPending::Stored
        } else if remove_key {
            ExplainerPending::Removed
        } else {
            ExplainerPending::SettingsOnly
        });
        self.explainer_gen += 1;
        self.explain_endpoint = None;
        self.explain_model = None;
        self.explain_key.clear();
        self.explainer_error.clear();
        self.asks.push(Ask::ExplainerSave(ExplainerSave {
            base_url: self.explainer.base_url.clone(),
            model: self.explainer.model.clone(),
            key: new_key,
            remove_key,
        }));
        if dropped_key {
            let message = if explainer::key_optional_for_url(&self.explainer.base_url) {
                "The key you typed was for another address, so it wasn't saved."
            } else {
                "The key you typed was for another address, so it wasn't saved. Type it again for this one."
            }
            .to_string();
            self.explainer_error = message.clone();
            self.say(&message);
        }
        self.dirty = true;
    }

    pub(crate) fn remove_explainer_key(&mut self) {
        // On a pane the saved key does not belong to, the button only
        // throws away a key typed there.
        if !self.explainer_key_owned() {
            self.explain_key.clear();
            self.dirty = true;
            return;
        }
        if self.explainer_pending.is_some() {
            self.say("Wait for the explainer settings to save");
            return;
        }
        // Revoke at the tap, not only when the shell confirms: cached
        // answers go and any reply still in flight is retired, so nothing
        // can land after the writer asked for the key to come out.
        self.explainer_before = Some(self.explainer.clone());
        self.explainer_pending = Some(ExplainerPending::Removed);
        self.revoke_explainer_cache();
        self.explain_key.clear();
        self.asks.push(Ask::ExplainerSave(ExplainerSave {
            base_url: self.explainer.base_url.clone(),
            model: self.explainer.model.clone(),
            key: None,
            remove_key: true,
        }));
        self.dirty = true;
    }

    /// Previous checked line in the same derivation as line `l`. On an
    /// invisible freeform (`auto`) page, stays within line `l`'s spatial block
    /// so side-by-side problems never cross-contaminate feedback or repair hints.
    fn previous_checked_line(n: &Note, q: usize, l: usize, include_extended: bool) -> Option<usize> {
        let states = n.line_states().get(&q)?;
        let blocks = n
            .questions
            .get(q)
            .is_some_and(|qq| qq.auto)
            .then(|| crate::lines::freeform_blocks(&n.rows(q).groups));
        let target_block = blocks.as_ref().and_then(|b| b.get(l).copied());
        (0..l).rev().find(|&j| {
            if let (Some(b), Some(tb)) = (blocks.as_ref(), target_block) {
                if b.get(j).copied() != Some(tb) {
                    return false;
                }
            }
            match states.get(j) {
                Some(LineState::Premise | LineState::Proven | LineState::Recovered) => true,
                Some(
                    LineState::Given
                    | LineState::Limit { .. }
                    | LineState::Derivative { .. }
                    | LineState::Trig { .. }
                    | LineState::Unit
                    | LineState::Application
                    | LineState::Integral { .. }
                    | LineState::Definite
                    | LineState::Improper { .. }
                    | LineState::Area
                    | LineState::Series { .. },
                ) => include_extended,
                _ => false,
            }
        })
    }

    /// The sendable context for one line: only a step the checker proved
    /// wrong, with the last checked step before it and the exact witness.
    fn explain_context_for(&self, i: usize, q: usize, l: usize) -> Option<ExplainContext> {
        let n = &self.notes[i];
        let state = n.line_states().get(&q)?.get(l)?;
        let LineState::Wrong { counterexample } = state else { return None };
        let lane = explainer::lane_of(counterexample);
        let texts = n.line_texts.get(&q)?;
        let current = texts.get(l)?.clone();
        if current.trim().is_empty() {
            return None;
        }
        let previous = Self::previous_checked_line(n, q, l, true)
            .and_then(|j| texts.get(j))
            .cloned()
            .filter(|text| !text.trim().is_empty());
        let raw_witness = self.live_message(i, q, l).0;
        let read_suffix = format!(" Read as {current}.");
        let witness = raw_witness.strip_suffix(&read_suffix).unwrap_or(&raw_witness).to_string();
        Some(ExplainContext {
            previous,
            current,
            witness,
            lane,
        })
    }

    /// Open the consent card: the full destination, the model and exactly
    /// the text that would be sent. Nothing leaves the device from here.
    fn open_explain_consent(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let Some(tip) = &self.live_tip else { return };
        let (q, l) = (tip.q, tip.line);
        let Some(ctx) = self.explain_context_for(i, q, l) else { return };
        let fingerprint = explainer::fingerprint(&self.explainer, &ctx);
        // A cache hit needs a key still present. The cache key binds the
        // full destination, model, checker version and context, so a hit
        // is only ever for the same destination the writer consented to
        // send that exact text to; with no key there is no hit at all and
        // the consent card (which then refuses to send) shows instead.
        if self.explainer.can_send() {
            if let Some(text) = self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)) {
                let text = text.to_string();
                if let Some(tip) = &mut self.live_tip {
                    tip.explain = Some(ExplainUi::Done(text));
                }
                self.dirty = true;
                return;
            }
        }
        let explain = match explainer::build(&self.explainer, &ctx) {
            Ok(built) => ExplainUi::Consent {
                host: built.url.clone(),
                model: self.explainer.model.trim().to_string(),
                ctx,
                preview: built.preview,
                fingerprint,
            },
            Err(_) => ExplainUi::Failed(ExplainerError::NotSetUp),
        };
        if let Some(tip) = &mut self.live_tip {
            tip.explain = Some(explain);
        }
        self.dirty = true;
    }

    /// Consent given. Queue exactly the shown request for the transport;
    /// without a saved key nothing is sent at all.
    fn send_explanation(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let consent = match &self.live_tip {
            Some(tip) => tip.explain.clone(),
            None => return,
        };
        let Some(ExplainUi::Consent {
            ctx,
            host,
            fingerprint,
            ..
        }) = consent
        else {
            return;
        };
        let (q, l) = (self.live_tip.as_ref().unwrap().q, self.live_tip.as_ref().unwrap().line);
        let refuse = |app: &mut App, explain: Option<ExplainUi>| {
            if let Some(tip) = &mut app.live_tip {
                tip.explain = explain;
            }
            app.dirty = true;
        };
        // Settings applied ahead of the shell's answer are not yet true: the
        // key the shell holds may still belong to the old address. Nothing
        // is sent until the save is confirmed or rolled back.
        if self.explainer_pending.is_some() {
            self.say("Wait for the explainer settings to save");
            return refuse(self, None);
        }
        if !self.explainer.can_send() {
            return refuse(self, Some(ExplainUi::Failed(ExplainerError::NoKey)));
        }
        let Some(now) = self.explain_context_for(i, q, l) else {
            return refuse(self, None);
        };
        if explainer::fingerprint(&self.explainer, &now) != fingerprint {
            return refuse(self, None);
        }
        let built = match explainer::build(&self.explainer, &ctx) {
            Ok(built) => built,
            Err(_) => return refuse(self, Some(ExplainUi::Failed(ExplainerError::NotSetUp))),
        };
        let cache_key = explainer::cache_key(&self.explainer, &ctx);
        if let Some(text) = self.explain_cache.get(cache_key) {
            let text = text.to_string();
            return refuse(self, Some(ExplainUi::Done(text)));
        }
        // The shell makes one call at a time; an explanation queued behind a
        // model list would spend its own time budget waiting. The card
        // stays up, so Send works once the list is in.
        if self.explain_models_flight.is_some() {
            self.say("Wait for the model list to load");
            return;
        }
        let note = self.notes[i].id;
        self.explain_serial += 1;
        let id = self.explain_serial;
        self.explain_flight = Some(ExplainFlight {
            id,
            note,
            q,
            line: l,
            fingerprint,
            cache_key,
            generation: self.explainer_gen,
            deadline: self.now + explainer::TIMEOUT_SECS as f64 + explainer::EXPIRY_SLACK_SECS,
        });
        self.explain_request = Some(ExplainerRequest::completion(
            id,
            built.url,
            built.body,
            self.explainer.key_optional(),
        ));
        refuse(self, Some(ExplainUi::Waiting { host, fingerprint }));
    }

    fn cancel_explanation(&mut self) {
        // Cancelling revokes the consent the card was asking for: cached
        // answers go with it and any stale flight is retired.
        let had_consent = matches!(
            self.live_tip.as_ref().and_then(|t| t.explain.as_ref()),
            Some(ExplainUi::Consent { .. })
        );
        if had_consent {
            self.revoke_explainer_cache();
        }
        self.dirty = true;
    }

    /// A flight whose deadline has passed ends here, with the grey timeout
    /// message, when the shell never answered. Runs from `frame`, which
    /// `wake` schedules at the deadline, so the app still goes idle after.
    fn expire_explain_flight(&mut self) {
        if let Some((id, _, _, deadline, _)) = &self.explain_models_flight {
            if self.now >= *deadline {
                let id = *id;
                if self.explain_request.as_ref().is_some_and(|r| r.id == id) {
                    self.explain_request = None;
                }
                self.finish_models(id, ExplainerReply::failed(explainer::Transport::Timeout));
            }
        }
        let expired = matches!(&self.explain_flight, Some(f) if self.now >= f.deadline);
        if !expired {
            return;
        }
        let flight = self.explain_flight.take().expect("checked above");
        if self.explain_request.as_ref().is_some_and(|r| r.id == flight.id) {
            self.explain_request = None;
        }
        let waiting = matches!(
            &self.live_tip,
            Some(tip) if tip.q == flight.q && tip.line == flight.line
                && matches!(&tip.explain, Some(ExplainUi::Waiting { fingerprint, .. }) if *fingerprint == flight.fingerprint)
        );
        if waiting {
            if let Some(tip) = &mut self.live_tip {
                tip.explain = Some(ExplainUi::Failed(ExplainerError::Timeout));
            }
        }
        self.dirty = true;
    }

    /// Hand the queued request to the shell transport, like the reader pump.
    /// A transport that cannot take it finishes the call as offline; the
    /// local hint and verdict are untouched either way.
    pub fn pump_explainer(&mut self, sink: &dyn ExplainerSink) {
        let Some(request) = self.explain_request.take() else { return };
        let id = request.id;
        // A model list's time starts when the shell takes it, not when it
        // was queued here.
        let deadline = self.now + explainer::TIMEOUT_SECS as f64 + explainer::EXPIRY_SLACK_SECS;
        if let Some(flight) = self.explain_models_flight.as_mut().filter(|f| f.0 == id) {
            flight.3 = deadline;
        }
        if !sink.send(request) {
            if self.explain_models_flight.as_ref().is_some_and(|f| f.0 == id) {
                self.finish_models(id, ExplainerReply::failed(explainer::Transport::Offline));
            } else {
                self.finish_explainer(id, ExplainerReply::failed(explainer::Transport::Offline));
            }
        }
    }

    /// The shell brings a reply back. It is shown only while the note, line,
    /// transcripts, verdict evidence and provider settings are still exactly
    /// what was sent; anything else drops it silently. Returns whether the
    /// reply was used. Verdicts never change here.
    pub fn finish_explainer(&mut self, id: u64, reply: ExplainerReply) -> bool {
        if self.explain_models_flight.as_ref().is_some_and(|f| f.0 == id) {
            return self.finish_models(id, reply);
        }
        let flight = match &self.explain_flight {
            Some(flight) if flight.id == id => self.explain_flight.take().expect("checked above"),
            _ => return false,
        };
        let clear = |app: &mut App| {
            if let Some(tip) = &mut app.live_tip {
                tip.explain = None;
            }
            app.dirty = true;
        };
        let waiting = matches!(
            &self.live_tip,
            Some(tip) if tip.q == flight.q && tip.line == flight.line
                && matches!(&tip.explain, Some(ExplainUi::Waiting { fingerprint, .. }) if *fingerprint == flight.fingerprint)
        );
        if !waiting {
            // The tip has moved on (or a newer one is up): this reply is
            // stale and must not clear what replaced it.
            return false;
        }
        if flight.generation != self.explainer_gen {
            clear(self);
            return false;
        }
        let Some(i) = self.notes.iter().position(|n| n.id == flight.note) else {
            clear(self);
            return false;
        };
        let Some(ctx) = self.explain_context_for(i, flight.q, flight.line) else {
            clear(self);
            return false;
        };
        if explainer::fingerprint(&self.explainer, &ctx) != flight.fingerprint {
            clear(self);
            return false;
        }
        if reply.transport == explainer::Transport::NoKey {
            // The shell found no key: online explaining is off, cached
            // answers included. The failure below still shows.
            self.explain_cache.clear();
            self.explainer.key_saved = false;
        }
        let explain = match explainer::parse_reply(&reply) {
            Ok(text) => {
                self.explain_cache.put(flight.cache_key, text.clone());
                ExplainUi::Done(text)
            }
            Err(error) => ExplainUi::Failed(error),
        };
        if let Some(tip) = &mut self.live_tip {
            tip.explain = Some(explain);
        }
        self.dirty = true;
        true
    }

    /// The model's shown words for the open tip, if any. Labelled in the
    /// drawing as the model's text, separate from the exact witness.
    pub fn shown_explanation(&self) -> Option<&str> {
        match self.live_tip.as_ref().and_then(|t| t.explain.as_ref()) {
            Some(ExplainUi::Done(text)) => Some(text),
            _ => None,
        }
    }

    /// The consent card's destination and exact payload, if it is showing.
    pub fn explain_consent(&self) -> Option<(&str, &str)> {
        match self.live_tip.as_ref().and_then(|t| t.explain.as_ref()) {
            Some(ExplainUi::Consent { host, preview, .. }) => Some((host, preview)),
            _ => None,
        }
    }

    /// The short failure message under a tip, when the last call failed.
    pub fn shown_explanation_error(&self) -> Option<String> {
        match self.live_tip.as_ref().and_then(|t| t.explain.as_ref()) {
            Some(ExplainUi::Failed(error)) => Some(error.message()),
            _ => None,
        }
    }

    /// The last explainer settings mistake, shown on the AI page.
    pub fn explainer_settings_error(&self) -> &str {
        &self.explainer_error
    }

    /// Whether a call is waiting on the shell right now.
    pub fn explain_waiting(&self) -> bool {
        matches!(
            self.live_tip.as_ref().and_then(|t| t.explain.as_ref()),
            Some(ExplainUi::Waiting { .. })
        )
    }

    /// What the writer should learn from one live line. The exact witness comes
    /// from the checker; the correction comes from the proven hint generator.
    fn live_message(&self, i: usize, q: usize, l: usize) -> (String, Option<String>) {
        let fb = self.live_feedback(i, q, l);
        (fb.message, fb.answer)
    }

    /// Feedback for one checked line, computed once per `(note slot, note
    /// id, states_rev)` so painting at 120 FPS does not re-run symbolic
    /// repairs or answer solvers on every frame. Ink edits are not in the
    /// key: a checked line's feedback reads only its verdict and transcript,
    /// and every path that changes those moves `states_rev`.
    pub(crate) fn cached_feedback(&mut self, i: usize, q: usize, l: usize) -> &LiveFeedback {
        let n = &self.notes[i];
        let stamp = (i, n.id, n.states_rev());
        if self.feedback_cache.0 != stamp {
            self.feedback_cache.0 = stamp;
            self.feedback_cache.1.clear();
        }
        let fb = self.feedback_cache.1.remove(&(q, l));
        let fb = fb.unwrap_or_else(|| self.live_feedback(i, q, l));
        self.feedback_cache.1.entry((q, l)).or_insert(fb)
    }

    /// The `(wrong_text, wrong_span)` to highlight on one wrong live line.
    pub(crate) fn cached_wrong_span(&mut self, i: usize, q: usize, l: usize) -> Option<(String, (usize, usize))> {
        let fb = self.cached_feedback(i, q, l);
        fb.wrong_text.clone().zip(fb.wrong_span)
    }

    /// The world rect of the wrong-term tint on live line `(q, l)` with ink
    /// `fingerprint`, or None when the line has no tint. One glyph match per
    /// line and verdict generation; later frames reuse the rect, so drawing
    /// a settled wrong line does no glyph matching.
    pub(crate) fn cached_wrong_rect(&mut self, i: usize, q: usize, l: usize, fingerprint: u64) -> Option<Rect> {
        let n = &self.notes[i];
        let stamp = (i, n.id, n.states_rev());
        if self.wrong_rect_cache.0 != stamp {
            self.wrong_rect_cache.0 = stamp;
            self.wrong_rect_cache.1.clear();
        }
        let key = (q, l, fingerprint);
        if let Some(&rect) = self.wrong_rect_cache.1.get(&key) {
            return rect;
        }
        let rect = match self.cached_wrong_span(i, q, l) {
            Some((cur, span)) => {
                #[cfg(test)]
                self.wrong_rect_matches.set(self.wrong_rect_matches.get() + 1);
                crate::paper::ink_wrong_rect(&self.notes[i], q, l, &cur, span)
            }
            None => None,
        };
        self.wrong_rect_cache.1.insert(key, rect);
        rect
    }

    /// Feedback for one live handwritten line, including source/ghost glyph
    /// spans derived strictly from a proven `hint::Repair` or minimal diff on
    /// a checker-proved correction.
    pub(crate) fn live_feedback(&self, i: usize, q: usize, l: usize) -> LiveFeedback {
        let n = &self.notes[i];
        let Some(state) = n.line_states().get(&q).and_then(|s| s.get(l)).cloned() else {
            let text = if self.reader_seen {
                "This line has not been checked yet."
            } else if self.reader_download == ReaderDownload::Disabled {
                "Reading handwriting is off. Turn it on in Settings."
            } else {
                "Handwriting checking is unavailable on this device."
            };
            return LiveFeedback {
                message: text.into(),
                answer: None,
                wrong_text: None,
                wrong_span: None,
                ghost_text: None,
                ghost_changed: None,
                final_answer: None,
            };
        };
        let texts = n.line_texts.get(&q);
        let previous = Self::previous_checked_line(n, q, l, false)
            .and_then(|k| texts.and_then(|t| t.get(k)))
            .map(String::as_str);
        let current = texts.and_then(|t| t.get(l)).map(String::as_str);
        let (mut message, answer, repair, unique_repair) = self.state_message_with_repair(&state, previous, current);
        // Name what was read on red lines and grey lines so a misread,
        // starting equation, or unparsed line is clear on tap.
        if matches!(state, LineState::Wrong { .. } | LineState::Carried { .. } | LineState::Premise | LineState::Unsupported(_)) {
            if let Some(current) = current.filter(|t| !t.trim().is_empty()) {
                message.push_str(&format!(" Read as {current}."));
            }
        }
        let (wrong_text, wrong_span, ghost_text, ghost_changed) = if let LineState::Wrong { counterexample } = &state {
            match (current, answer.as_deref(), repair) {
                (Some(cur), Some(ans), Some(rep)) => {
                    let g_end = rep.start + rep.to.chars().count();
                    (
                        Some(cur.to_string()),
                        // Only a unique repair can say which term is the slip.
                        unique_repair.then_some((rep.start, rep.end)),
                        Some(ans.to_string()),
                        (rep.start < g_end).then_some((rep.start, g_end)),
                    )
                }
                (Some(cur), Some(ans), None) => {
                    let (w_sp, g_sp) = crate::mathtext::minimal_diff_spans(cur, ans);
                    (Some(cur.to_string()), w_sp, Some(ans.to_string()), g_sp)
                }
                (Some(cur), None, _) => {
                    // For long-division cells we know the exact claimed wrong number.
                    if let Some(ev) = counterexample.long_division_evidence() {
                        let expected = match *ev {
                            crate::math::LongDivisionEvidence::Quotient { expected, .. }
                            | crate::math::LongDivisionEvidence::Product { expected, .. }
                            | crate::math::LongDivisionEvidence::Remainder { expected, .. }
                            | crate::math::LongDivisionEvidence::RunningRemainder { expected, .. }
                            | crate::math::LongDivisionEvidence::ChunkSum { expected, .. }
                            | crate::math::LongDivisionEvidence::FinalRemainder { expected, .. } => {
                                Some(expected.to_string())
                            }
                            _ => None,
                        };
                        let cur_chars = cur.chars().count();
                        let (w_sp, g_text, g_sp) = match expected {
                            Some(ans) => {
                                let (ws, gs) = crate::mathtext::minimal_diff_spans(cur, &ans);
                                (ws.or_else(|| (cur_chars > 0).then_some((0, cur_chars))), Some(ans), gs)
                            }
                            None => ((cur_chars > 0).then_some((0, cur_chars)), None, None),
                        };
                        (Some(cur.to_string()), w_sp, g_text, g_sp)
                    } else {
                        (Some(cur.to_string()), None, None, None)
                    }
                }
                _ => (None, None, None, None),
            }
        } else {
            (None, None, None, None)
        };
        // A dropped term leaves nothing to outline. When the exact locator
        // proves the gap, pass an empty char span so the paper draws a caret.
        let (wrong_text, wrong_span) = if wrong_span.is_none() && matches!(&state, LineState::Wrong { .. }) {
            previous
                .zip(current)
                .and_then(|(prev, cur)| {
                    let c = crate::insight::correction(prev, cur)?;
                    if !c.sure || !c.wrong.is_empty() || c.wrong.start > cur.len() || !cur.is_char_boundary(c.wrong.start) {
                        return None;
                    }
                    let at = cur[..c.wrong.start].chars().count();
                    Some((Some(cur.to_string()), Some((at, at))))
                })
                .unwrap_or((wrong_text, wrong_span))
        } else {
            (wrong_text, wrong_span)
        };
        let final_answer = ghost_text
            .as_deref()
            .and_then(crate::steps::proved_answer)
            .or_else(|| answer.clone());
        LiveFeedback { message, answer, wrong_text, wrong_span, ghost_text, ghost_changed, final_answer }
    }

    /// What the writer should learn from one checked line: the exact witness
    /// from the checker, plus a proven repair when `previous` is the last
    /// proven line before this one. Shared by the handwritten live tip and
    /// the typed evidence card, so a wrong claim reads the same way in ink
    /// and in words; the caller supplies each lane's own texts and neither
    /// path ever borrows the other's derivation.
    fn state_message(
        &self,
        state: &LineState,
        previous: Option<&str>,
        current_text: Option<&str>,
    ) -> (String, Option<String>) {
        let (message, answer, _, _) = self.state_message_with_repair(state, previous, current_text);
        (message, answer)
    }

    fn state_message_with_repair(
        &self,
        state: &LineState,
        previous: Option<&str>,
        current_text: Option<&str>,
    ) -> (String, Option<String>, Option<crate::hint::Repair>, bool) {
        let number = |c: crate::math::Rational| {
            if c.denom() == 1 {
                c.numer().to_string()
            } else {
                format!("{}/{}", c.numer(), c.denom())
            }
        };
        let radius_text = |radius: crate::math::RadiusValue| match radius {
            crate::math::RadiusValue::Finite(value) => number(value),
            crate::math::RadiusValue::Infinite => "infinity".to_string(),
        };
        let application_line = |slope: crate::math::Rational, intercept: crate::math::Rational| {
            let mut line = String::from("y = ");
            if slope.is_zero() {
                line.push_str(&number(intercept));
                return line;
            }
            if slope == crate::math::Rational::ONE {
                line.push('x');
            } else if slope == crate::math::Rational::from_int(-1) {
                line.push_str("-x");
            } else {
                line.push_str(&number(slope));
                line.push('x');
            }
            if !intercept.is_zero() {
                let negative = intercept.numer() < 0;
                let magnitude = if negative {
                    intercept.negated().unwrap_or(intercept)
                } else {
                    intercept
                };
                line.push_str(if negative { " - " } else { " + " });
                line.push_str(&number(magnitude));
            }
            line
        };
        let limit = |value: LimitValue| match value {
            LimitValue::Finite(value) => number(value),
            LimitValue::Constant(value) => value.text(),
            LimitValue::Symbolic(value) => value.as_str().to_string(),
            LimitValue::PositiveInfinity => "+∞".to_string(),
            LimitValue::NegativeInfinity => "-∞".to_string(),
            LimitValue::DoesNotExist => "DNE".to_string(),
        };
        let limit_phrase = |value: LimitValue| match value {
            LimitValue::DoesNotExist => "The limit does not exist.".to_string(),
            other => format!("The limit is {}.", limit(other)),
        };
        let continuity_note = |value: Continuity| match value {
            Continuity::ContinuousAt(at) => {
                format!(" It is defined at x = {}, so it is continuous there.", number(at))
            }
            Continuity::NotContinuousAt(at) => {
                format!(" It is undefined at x = {}, so it is not continuous there.", number(at))
            }
            Continuity::AtInfinity => String::new(),
        };
        let domain_note = |domain: &DerivativeDomain| match domain {
            DerivativeDomain::AllReals => " It holds for all real x.".to_string(),
            DerivativeDomain::Excludes(points) => format!(
                " It holds on the original domain: x ≠ {}.",
                points.iter().map(|value| number(*value)).collect::<Vec<_>>().join(", ")
            ),
            DerivativeDomain::Unlisted => " It holds on the original function's domain.".to_string(),
        };
        let integral_domain_note = |domain: &DerivativeDomain| match domain {
            DerivativeDomain::AllReals => " It holds for all real x.".to_string(),
            DerivativeDomain::Excludes(points) => format!(
                " It holds where the claimed primitive is defined: x ≠ {}.",
                points.iter().map(|value| number(*value)).collect::<Vec<_>>().join(", ")
            ),
            DerivativeDomain::Unlisted => {
                " It holds on the claimed primitive's written domain.".to_string()
            }
        };
        let trig_witness = |evidence: &TrigEvidence, name: char| match evidence {
            TrigEvidence::Value { actual, claimed } => {
                format!("the value is {}, not {}", actual.display(), claimed.display())
            }
            TrigEvidence::Identity { at, left, right } => format!(
                "at {name} = {}, the sides are {} and {}",
                at.display(),
                left.display(),
                right.display()
            ),
            TrigEvidence::Domain { at, left, right } => match (left, right) {
                (None, Some(value)) => format!(
                    "the left side is undefined at {name} = {}, where the right side is {}",
                    at.display(),
                    value.display()
                ),
                (Some(value), None) => format!(
                    "the right side is undefined at {name} = {}, where the left side is {}",
                    at.display(),
                    value.display()
                ),
                _ => format!("the written domains differ at {name} = {}", at.display()),
            },
            TrigEvidence::Undefined { at } => format!("the written derivative is undefined at x = {at}"),
            TrigEvidence::IdentityPair(pair) => format!(
                "at x = {}, y = {}, the sides are {} and {}",
                pair.at_x.display(),
                pair.at_y.display(),
                pair.left.display(),
                pair.right.display()
            ),
            TrigEvidence::DomainPair(pair) => match (pair.left, pair.right) {
                (None, Some(value)) => format!(
                    "the left side is undefined at x = {}, y = {}, where the right side is {}",
                    pair.at_x.display(),
                    pair.at_y.display(),
                    value.display()
                ),
                (Some(value), None) => format!(
                    "the right side is undefined at x = {}, y = {}, where the left side is {}",
                    pair.at_x.display(),
                    pair.at_y.display(),
                    value.display()
                ),
                _ => format!(
                    "the written domains differ at x = {}, y = {}",
                    pair.at_x.display(),
                    pair.at_y.display()
                ),
            },
            TrigEvidence::Angle { actual, claimed } => {
                format!("the angle is {}, not {}", actual.display(), claimed.display())
            }
            TrigEvidence::Solutions { missing, extra } => match (missing, extra) {
                (Some(at), _) => {
                    format!("{name} = {} is a solution, but it is missing", at.display())
                }
                (None, Some(at)) => format!("{name} = {} is not a solution", at.display()),
                _ => "the solution sets differ".to_string(),
            },
        };
        // A yellow tip names the exact point and the undefined side only;
        // the defined side's value adds nothing to a true claim.
        let implicit_domain_tip = |evidence: &crate::math::ImplicitEvidence| {
            let at = evidence
                .at
                .iter()
                .map(|(v, x)| format!("{v} = {}", number(*x)))
                .collect::<Vec<_>>()
                .join(", ");
            if at.is_empty() {
                "True wherever both sides are defined.".to_string()
            } else {
                format!("True wherever both sides are defined; the written domains differ at {at}.")
            }
        };
        let trig_domain_tip = |evidence: &TrigEvidence| match evidence {
            TrigEvidence::Domain { at, left, right } => {
                let side = if left.is_none() && right.is_some() {
                    "the left side is undefined"
                } else if right.is_none() && left.is_some() {
                    "the right side is undefined"
                } else {
                    "the written domains differ"
                };
                format!("True wherever both sides are defined; {side} at x = {}.", at.display())
            }
            TrigEvidence::DomainPair(pair) => {
                let side = if pair.left.is_none() && pair.right.is_some() {
                    "the left side is undefined"
                } else if pair.right.is_none() && pair.left.is_some() {
                    "the right side is undefined"
                } else {
                    "the written domains differ"
                };
                format!(
                    "True wherever both sides are defined; {side} at x = {}, y = {}.",
                    pair.at_x.display(),
                    pair.at_y.display()
                )
            }
            TrigEvidence::Undefined { at } => {
                format!("True wherever both sides are defined, but one of them is undefined at x = {at}.")
            }
            _ => "True wherever both sides are defined.".to_string(),
        };
        let witness = |c: &crate::math::Counterexample| {
            let name = c.written_name().unwrap_or('x');
            if let Some(evidence) = c.precalc_evidence() {
                use crate::math::PrecalcEvidence::*;
                return match evidence {
                    ConicPoint { at, premise, claimed } => format!(
                        "the point {at} is on one conic but not the other ({premise} against {claimed})"
                    ),
                    ConicValue { kind, actual, claimed } => {
                        format!("the {kind} is {actual}, not {claimed}")
                    }
                    PolarPoint { at, premise, claimed } => format!(
                        "the point {at} is on one curve but not the other ({premise} against {claimed})"
                    ),
                    PolarValue { actual, claimed } => {
                        format!("the exact value is {actual}, not {claimed}")
                    }
                    ParametricPoint { at, premise, claimed } => format!(
                        "the point {at} comes from the parametric curve ({premise}), but the claimed equation gives {claimed}"
                    ),
                    TriangleValue { name, actual, claimed } => {
                        format!("{name} is {actual}, not {claimed}")
                    }
                    SignSample { at, actual, claimed } => format!(
                        "at x = {}, the expression is {actual}, not {claimed}",
                        number(*at)
                    ),
                    SignEndpoint { at, actual, claimed } => format!(
                        "x = {} is {actual}, not {claimed}",
                        number(*at)
                    ),
                    RationalClaim { kind, actual, claimed } => {
                        format!("the {kind} is {actual}, not {claimed}")
                    }
                };
            }
            if let Some(evidence) = c.unit_evidence() {
                return match evidence {
                    crate::math::UnitEvidence::Values { actual, claimed } => {
                        format!("the left side is {actual}, not {claimed}")
                    }
                    crate::math::UnitEvidence::Dimensions { actual, claimed } => {
                        format!("the left side is {actual}, but the right side is {claimed}")
                    }
                    crate::math::UnitEvidence::Expression { left, right } => {
                        format!("the expression cannot add {left} and {right}")
                    }
                };
            }
            if let Some(evidence) = c.trig_evidence() {
                return trig_witness(evidence, name);
            }
            if let Some((actual, claimed)) = c.limit_pair() {
                return match (actual, claimed) {
                    (LimitValue::DoesNotExist, _) => {
                        format!("the limit does not exist, not {}", limit(claimed))
                    }
                    (_, LimitValue::DoesNotExist) => {
                        format!("the limit is {}, not DNE", limit(actual))
                    }
                    _ => format!("the limit is {}, not {}", limit(actual), limit(claimed)),
                };
            }
            if let Some(evidence) = c.long_division_evidence() {
                use crate::math::LongDivisionEvidence::*;
                return match evidence {
                    DivisorZero { dividend } => format!("division by zero: {dividend} divided by 0 is undefined"),
                    Quotient { expected, claimed } => format!("the quotient is {expected}, not {claimed}"),
                    Product { step, expected, claimed } => {
                        format!("step {}: the product is {expected}, not {claimed}", step + 1)
                    }
                    Remainder { step, expected, claimed } => {
                        format!("step {}: the remainder row is {expected}, not {claimed}", step + 1)
                    }
                    ExtraStep { step, claimed } => {
                        format!("step {}: the division was already finished, so {claimed} is extra work", step + 1)
                    }
                    ChunkNotMultiple { step, chunk, divisor, remainder } => format!(
                        "step {}: {chunk} is not a multiple of {divisor} ({divisor} leaves remainder {remainder})",
                        step + 1
                    ),
                    ChunkZero { step } => format!("step {}: this chunk subtracts nothing", step + 1),
                    ChunkTooLarge { step, chunk, remaining } => {
                        format!("step {}: {chunk} is more than the {remaining} that remains", step + 1)
                    }
                    RunningRemainder { step, expected, claimed } => {
                        format!("step {}: what remains is {expected}, not {claimed}", step + 1)
                    }
                    ChunkSum { expected, claimed } => {
                        format!("the chunks add up to quotient {expected}, not {claimed}")
                    }
                    FinalRemainder { expected, claimed } => {
                        format!("the final remainder is {expected}, not {claimed}")
                    }
                    RemainderTooLarge { claimed, divisor } => {
                        format!("the final remainder {claimed} is not below the divisor {divisor}")
                    }
                };
            }
            if let Some(evidence) = c.division_evidence() {
                return match evidence {
                    crate::math::DivisionEvidence::Point(at) => {
                        format!("the two sides differ at x = {}", number(*at))
                    }
                    crate::math::DivisionEvidence::Degree { remainder, divisor } => format!(
                        "the remainder has degree {remainder}, not below the divisor's degree {divisor}"
                    ),
                    crate::math::DivisionEvidence::Excluded(at) => {
                        format!("the divisor is zero at x = {}, and the claim does not say so", number(*at))
                    }
                    crate::math::DivisionEvidence::NotExcluded(at) => format!(
                        "the divisor is not zero at x = {}, so that exclusion is not part of the division",
                        number(*at)
                    ),
                };
            }
            if let Some(evidence) = c.integral_evidence() {
                return match evidence {
                    crate::math::IntegralEvidence::Antiderivative(evidence) => match evidence {
                        DerivativeEvidence::Value { at, actual, claimed } => format!(
                            "at x = {}, the derivative of the claimed antiderivative is {}, not {}",
                            number(*at),
                            number(*actual),
                            number(*claimed)
                        ),
                        DerivativeEvidence::TrigValue { at, actual, claimed } => format!(
                            "at x = {}, the derivative of the claimed antiderivative is {}, not {}",
                            at.display(),
                            actual.display(),
                            claimed.display()
                        ),
                        DerivativeEvidence::MixedTrigValue { at, actual, claimed } => format!(
                            "at x = {}, the derivative of the claimed antiderivative is {}, not {}",
                            at.display(),
                            actual,
                            claimed
                        ),
                        DerivativeEvidence::Symbolic { expected, claimed } => format!(
                            "the exact derivative of the claimed antiderivative is {expected}, not {claimed}"
                        ),
                        _ => "the claimed antiderivative does not differentiate to the integrand"
                            .to_string(),
                    },
                    crate::math::IntegralEvidence::Value { actual, claimed } => {
                        format!("the integral is {}, not {}", number(*actual), number(*claimed))
                    }
                    crate::math::IntegralEvidence::ValueConst { actual, claimed } => {
                        format!("the integral is {actual}, not {claimed}")
                    }
                    crate::math::IntegralEvidence::Unbounded { at } => {
                        format!("the function shoots off to infinity at x = {at}, so this integral has no value")
                    }
                    crate::math::IntegralEvidence::Area { actual, claimed } => {
                        format!("the area is {}, not {}", number(*actual), number(*claimed))
                    }
                    crate::math::IntegralEvidence::Method { at, actual, claimed } => format!(
                        "at x = {}, the written step does not match ({} against {})",
                        number(*at),
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::IntegralEvidence::MethodTrig { at, actual, claimed } => format!(
                        "at x = {}, the written terms give {claimed}, not {actual}",
                        at.display()
                    ),
                    crate::math::IntegralEvidence::MethodSymbolic { expected, claimed } => format!(
                        "the written terms give {claimed}, not {expected}"
                    ),
                    crate::math::IntegralEvidence::MethodDomain(at) => format!(
                        "the two sides are not defined at the same points (x = {})",
                        number(*at)
                    ),
                    crate::math::IntegralEvidence::TwoVariable { expected, claimed } => {
                        format!("the exact result is {expected}, not {claimed}")
                    }
                    crate::math::IntegralEvidence::Coord(evidence) => match evidence {
                        crate::math::CoordEvidence::Value { actual, claimed } => {
                            format!("the value is {actual}, not {claimed}")
                        }
                        crate::math::CoordEvidence::Point { actual, claimed } => {
                            format!("the point is {actual}, not {claimed}")
                        }
                        crate::math::CoordEvidence::UndefinedSlope {
                            actual,
                            claimed,
                        } => format!("the slope is {actual}, not {claimed}"),
                        crate::math::CoordEvidence::Formula {
                            at,
                            actual,
                            claimed,
                        } => {
                            let where_at = at
                                .iter()
                                .map(|(name, value)| format!("{name} = {}", number(*value)))
                                .collect::<Vec<_>>()
                                .join(", ");
                            if where_at.is_empty() {
                                format!("the two sides are {actual} and {claimed}")
                            } else {
                                format!(
                                    "at {where_at}, the two sides are {actual} and {claimed}"
                                )
                            }
                        }
                        crate::math::CoordEvidence::Domain { at } => {
                            let where_at = at
                                .iter()
                                .map(|(name, value)| format!("{name} = {}", number(*value)))
                                .collect::<Vec<_>>()
                                .join(", ");
                            format!(
                                "the two sides are not defined at the same points ({where_at})"
                            )
                        }
                        crate::math::CoordEvidence::Circle {
                            at,
                            premise,
                            claimed,
                        } => format!(
                            "the point {at} is on one circle but not the other ({premise} against {claimed})"
                        ),
                    },
                    crate::math::IntegralEvidence::Vector(evidence) => match evidence {
                        crate::math::VectorEvidence::Component {
                            index,
                            actual,
                            claimed,
                        } => format!(
                            "component {index} is {}, not {}",
                            number(*actual),
                            number(*claimed)
                        ),
                        crate::math::VectorEvidence::Dimension { actual, claimed } => {
                            format!("the vectors have {actual} components, not {claimed}")
                        }
                        crate::math::VectorEvidence::Vector { actual, claimed } => {
                            format!("the result is {actual}, not {claimed}")
                        }
                        crate::math::VectorEvidence::Value { actual, claimed } => format!(
                            "the value is {}, not {}",
                            number(*actual),
                            number(*claimed)
                        ),
                    },
                    crate::math::IntegralEvidence::Matrix(evidence) => match evidence {
                        crate::math::MatrixEvidence::Entry {
                            row,
                            col,
                            actual,
                            claimed,
                            expected,
                        } => format!(
                            "entry ({row}, {col}) is {}, not {}; the exact result is {expected}",
                            number(*actual),
                            number(*claimed)
                        ),
                        crate::math::MatrixEvidence::Shape { actual, claimed } => {
                            format!("the result is {actual}, not {claimed}")
                        }
                        crate::math::MatrixEvidence::Value { actual, claimed } => format!(
                            "the value is {}, not {}",
                            number(*actual),
                            number(*claimed)
                        ),
                    },
                    crate::math::IntegralEvidence::TwoVariableDifference {
                        at_x,
                        at_y,
                        actual,
                        claimed,
                    } => format!(
                        "at (x, y) = ({}, {}), the two sides are {} and {}",
                        number(*at_x),
                        number(*at_y),
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::IntegralEvidence::TwoVariableDomain { at_x, at_y } => format!(
                        "the two sides are not defined at the same points (x, y) = ({}, {})",
                        number(*at_x),
                        number(*at_y)
                    ),
                    crate::math::IntegralEvidence::MethodBounds {
                        expected_lo,
                        expected_hi,
                        written_lo,
                        written_hi,
                    } => format!(
                        "the transformed bounds are {} to {}, not {} to {}",
                        number(*expected_lo),
                        number(*expected_hi),
                        number(*written_lo),
                        number(*written_hi)
                    ),
                    crate::math::IntegralEvidence::Improper(evidence) => {
                        let crate::math::ImproperEvidence::Verdict { actual, claimed } = evidence;
                        let actual = match actual {
                            crate::math::ImproperVerdict::Converges { value } => {
                                format!("converges to {}", number(*value))
                            }
                            crate::math::ImproperVerdict::Diverges => "diverges".to_string(),
                        };
                        let claimed = match claimed {
                            crate::math::ImproperClaim::Value(value) => {
                                format!("converges to {}", number(*value))
                            }
                            crate::math::ImproperClaim::Converges => "converges".to_string(),
                            crate::math::ImproperClaim::Diverges => "diverges".to_string(),
                            crate::math::ImproperClaim::PositiveInfinity => "+inf".to_string(),
                            crate::math::ImproperClaim::NegativeInfinity => "-inf".to_string(),
                        };
                        format!("the improper integral {actual}, not {claimed}")
                    }
                    crate::math::IntegralEvidence::Precalc(_) => {
                        "the exact precalculus value differs".to_string()
                    }
                    crate::math::IntegralEvidence::Implicit(evidence) => {
                        let at = evidence
                            .at
                            .iter()
                            .map(|(v, x)| format!("{v} = {}", number(*x)))
                            .collect::<Vec<_>>()
                            .join(", ");
                        if at.is_empty() {
                            format!("{}, not {}", evidence.expected, evidence.claimed)
                        } else {
                            format!("at {at}, {}, not {}", evidence.expected, evidence.claimed)
                        }
                    }
                };
            }
            if let Some(evidence) = c.probability_evidence() {
                return match evidence {
                    crate::math::ProbabilityEvidence::Values { actual, claimed } => format!(
                        "the exact value is {}, not {}",
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::ProbabilityEvidence::Formula { expected, claimed } => {
                        format!("the exact formula is {expected}, not {claimed}")
                    }
                };
            }
            if let Some(evidence) = c.series_evidence() {
                return match evidence {
                    crate::math::SeriesEvidence::FiniteSum { actual, claimed } => {
                        format!("the finite sum is {}, not {}", number(*actual), number(*claimed))
                    }
                    crate::math::SeriesEvidence::NthTerm {
                        at,
                        actual,
                        claimed,
                    } => format!(
                        "at {at} the term is {}, not {}",
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::SeriesEvidence::NthTermParameter {
                        ratio,
                        actual,
                        claimed,
                    } => {
                        let what = if *ratio {
                            "common ratio"
                        } else {
                            "common difference"
                        };
                        format!("the {what} is {}, not {}", number(*actual), number(*claimed))
                    }
                    crate::math::SeriesEvidence::ClosedForm { at, actual, claimed } => format!(
                        "at {at} the sum is {}, not {}",
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::SeriesEvidence::Sequence { actual, claimed } => match claimed {
                        crate::math::SequenceClaim::Value(value) => match actual {
                            LimitValue::Finite(actual) => format!(
                                "the sequence converges to {}, not {}",
                                number(*actual),
                                number(*value)
                            ),
                            _ => "the sequence does not converge to that value".to_string(),
                        },
                        crate::math::SequenceClaim::Converges => match actual {
                            LimitValue::Finite(actual) => {
                                format!("the sequence converges to {}", number(*actual))
                            }
                            _ => "the sequence diverges".to_string(),
                        },
                        crate::math::SequenceClaim::Diverges => match actual {
                            LimitValue::Finite(actual) => {
                                format!("the sequence converges to {}", number(*actual))
                            }
                            _ => "the sequence does not diverge".to_string(),
                        },
                    },
                    crate::math::SeriesEvidence::Value { actual, claimed } => {
                        format!("the exact sum is {}, not {}", number(*actual), number(*claimed))
                    }
                    crate::math::SeriesEvidence::Verdict { actual, claimed } => {
                        let actual = match actual {
                            crate::math::SeriesVerdict::ConvergesAbsolutely => {
                                "converges absolutely"
                            }
                            crate::math::SeriesVerdict::ConvergesConditionally => {
                                "converges conditionally"
                            }
                            crate::math::SeriesVerdict::Diverges => "diverges",
                        };
                        match claimed {
                            crate::math::SeriesClaim::Sum(_) => {
                                format!("the series {actual}, so it has no finite sum")
                            }
                            _ => format!("the series {actual}"),
                        }
                    }
                    crate::math::SeriesEvidence::TaylorCoefficient {
                        power,
                        actual,
                        claimed,
                    } => format!(
                        "the coefficient of x^{power} is {}, not {}",
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::SeriesEvidence::Radius { actual, claimed } => format!(
                        "the radius of convergence is {}, not {}",
                        radius_text(*actual),
                        radius_text(*claimed)
                    ),
                    crate::math::SeriesEvidence::Endpoint { at, actual, claimed } => {
                        let actual = match actual {
                            crate::math::SeriesVerdict::ConvergesAbsolutely => {
                                "converges absolutely"
                            }
                            crate::math::SeriesVerdict::ConvergesConditionally => {
                                "converges conditionally"
                            }
                            crate::math::SeriesVerdict::Diverges => "diverges",
                        };
                        match claimed {
                            crate::math::SeriesClaim::ConvergesAbsolutely => format!(
                                "at x = {}, the series {actual}, not absolutely",
                                number(*at)
                            ),
                            crate::math::SeriesClaim::ConvergesConditionally => format!(
                                "at x = {}, the series {actual}, not conditionally",
                                number(*at)
                            ),
                            crate::math::SeriesClaim::Diverges => {
                                format!("at x = {}, the series {actual}, not diverging", number(*at))
                            }
                            _ => format!("at x = {}, the series {actual}", number(*at)),
                        }
                    }
                };
            }
            if let Some(evidence) = c.stats_evidence() {
                return match evidence {
                    crate::math::StatsEvidence::Value {
                        statistic,
                        actual,
                        claimed,
                    } => format!(
                        "the {} is {}, not {}",
                        statistic.label(),
                        number(*actual),
                        number(*claimed)
                    ),
                    crate::math::StatsEvidence::FenceMultiplier {
                        statistic,
                        expected,
                        claimed,
                        fence,
                    } => format!(
                        "the {} uses {} times the IQR, not {}; the {} is {}",
                        statistic.label(),
                        number(*claimed),
                        number(*expected),
                        statistic.label(),
                        number(*fence)
                    ),
                };
            }
            if let Some(evidence) = c.application_evidence() {
                return match evidence {
                    ApplicationEvidence::Tangent {
                        at,
                        slope,
                        intercept,
                    } => format!(
                        "the tangent at x = {} is {}",
                        number(*at),
                        application_line(*slope, *intercept)
                    ),
                    ApplicationEvidence::MonotonicExtra { at, increases } => format!(
                        "the function does not {} at x = {}",
                        if *increases { "increase" } else { "decrease" },
                        number(*at)
                    ),
                    ApplicationEvidence::NotCritical { at, slope } => format!(
                        "the derivative at x = {} is {}, not zero",
                        number(*at),
                        number(*slope)
                    ),
                    ApplicationEvidence::NoExtremum { at } => format!(
                        "the derivative does not change sign at x = {}",
                        number(*at)
                    ),
                    ApplicationEvidence::ConcaveExtra { at, up } => format!(
                        "the function is not concave {} at x = {}",
                        if *up { "up" } else { "down" },
                        number(*at)
                    ),
                    ApplicationEvidence::NoInflection { at } => format!(
                        "the second derivative does not change sign at x = {}",
                        number(*at)
                    ),
                    ApplicationEvidence::CriticalExtra { at } => format!(
                        "x = {} is not a critical point",
                        number(*at)
                    ),
                    ApplicationEvidence::ExtremumValue { kind, value } => format!(
                        "the {} is {}",
                        match kind {
                            ExtremumKind::Maximum => "maximum",
                            ExtremumKind::Minimum => "minimum",
                        },
                        number(*value)
                    ),
                    ApplicationEvidence::ExtremumPoint { at, value } => format!(
                        "the value at x = {} is {}",
                        number(*at),
                        number(*value)
                    ),
                    ApplicationEvidence::ExtremumOutside { at } => format!(
                        "x = {} is outside the stated interval",
                        number(*at)
                    ),
                    ApplicationEvidence::Continuity { at, continuous } => format!(
                        "the function is{} continuous at x = {}",
                        if *continuous { "" } else { " not" },
                        number(*at)
                    ),
                    ApplicationEvidence::Differentiability { at, differentiable } => format!(
                        "the function is{} differentiable at x = {}",
                        if *differentiable { "" } else { " not" },
                        number(*at)
                    ),
                };
            }
            if let Some(evidence) = c.derivative_evidence() {
                return match evidence {
                    DerivativeEvidence::Value { at, actual, claimed } => format!(
                        "at x = {}, the derivative is {}, not {}",
                        number(at),
                        number(actual),
                        number(claimed)
                    ),
                    DerivativeEvidence::Domain { at } => format!(
                        "the claimed side is undefined at x = {}, where the original function is differentiable",
                        number(at)
                    ),
                    DerivativeEvidence::TrigValue { at, actual, claimed } => format!(
                        "at x = {}, the derivative is {}, not {}",
                        at.display(),
                        actual.display(),
                        claimed.display()
                    ),
                    DerivativeEvidence::MixedTrigValue { at, actual, claimed } => format!(
                        "at x = {}, the derivative is {}, not {}",
                        at.display(),
                        actual,
                        claimed
                    ),
                    DerivativeEvidence::Symbolic { expected, claimed } => format!(
                        "the exact derivative is {expected}, not {claimed}"
                    ),
                };
            }
            if let Some(evidence) = c.discrete_evidence() {
                return match evidence {
                    crate::math::DiscreteEvidence::Logic {
                        assignment,
                        left,
                        right,
                    } => {
                        let slots = assignment
                            .iter()
                            .map(|(name, value)| {
                                format!("{name} = {}", if *value { "true" } else { "false" })
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        if slots.is_empty() {
                            format!("the sides are {left} and {right}")
                        } else {
                            format!("at {slots}, the sides are {left} and {right}")
                        }
                    }
                    crate::math::DiscreteEvidence::SetWitness {
                        element,
                        assignment,
                        in_left,
                        in_right,
                    } => {
                        let element = match element {
                            crate::math::DiscreteElement::Integer(value) => value.to_string(),
                            crate::math::DiscreteElement::Letter(name) => name.to_string(),
                            crate::math::DiscreteElement::Fresh => "a fresh element".to_string(),
                        };
                        let slots = assignment
                            .iter()
                            .map(|(name, value)| {
                                format!("{name} = {}", if *value { "true" } else { "false" })
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        let place = match (*in_left, *in_right) {
                            (true, false) => "is in the left side but not the right side",
                            (false, true) => "is in the right side but not the left side",
                            _ => "is on exactly one side",
                        };
                        if slots.is_empty() {
                            format!("{element} {place}")
                        } else {
                            format!("with {slots}, {element} {place}")
                        }
                    }
                    crate::math::DiscreteEvidence::Congruence {
                        at,
                        modulus,
                        left,
                        right,
                    } => format!(
                        "at {at}, the sides leave {left} and {right} modulo {modulus}"
                    ),
                    crate::math::DiscreteEvidence::Values { left, right } => {
                        format!("the left side is {}, not {}", number(*left), number(*right))
                    }
                    crate::math::DiscreteEvidence::BigO {
                        numerator_degree,
                        denominator_degree,
                    } => format!(
                        "the ratio grows without bound (degree {numerator_degree} over degree {denominator_degree})"
                    ),
                };
            }
            if let Some(evidence) = c.algebraic() {
                return match evidence {
                    crate::math::AlgebraicEvidence::Values { left, right } => {
                        format!("{} is not {}", left.written(), right.written())
                    }
                    crate::math::AlgebraicEvidence::ConstantValues { left, right } => {
                        format!("{left} is not {right}")
                    }
                    crate::math::AlgebraicEvidence::Point {
                        at,
                        missing: true,
                    } => format!("{name} = {} also solves the line above", at.written()),
                    crate::math::AlgebraicEvidence::Point { at, missing: false } => {
                        format!("{name} = {} does not solve the line above", at.written())
                    }
                    crate::math::AlgebraicEvidence::Root { at, missing: true } => format!("{} = {at} also solves the line above", c.letter()),
                    crate::math::AlgebraicEvidence::Root { at, missing: false } => format!("{} = {at} does not solve the line above", c.letter()),
                };
            }
            if c.is_identity() {
                if let Some(at) = c.domain_point() {
                    return format!("one side is undefined at {name} = {}", number(at));
                }
                if let Some((_, value)) = c.values().first() {
                    return format!("the sides differ at {name} = {}", number(*value));
                }
                return "the two sides are not the same".to_string();
            }
            if let Some((left, right)) = c.number_pair() {
                return format!("{} ≠ {}", number(left), number(right));
            }
            c.values()
                .iter()
                .map(|(name, value)| format!("{name} = {}", number(*value)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let mut repair_out = None;
        let mut unique_repair = false;
        let (message, answer) = match state {
            LineState::Premise => ("Starting line.".into(), None),
            LineState::Proven => ("Follows from the previous step.".into(), None),
            LineState::Recovered => ("Back on track from the previous step.".into(), None),
            LineState::Limit { value, continuity } => (
                format!("{}{}", limit_phrase(*value), continuity_note(*continuity)),
                None,
            ),
            LineState::Derivative { domain } => (
                format!("The derivative is correct.{}", domain_note(domain)),
                None,
            ),
            LineState::Trig { proof } => match proof {
                TrigProof::Value(value) => (
                    format!("The trigonometric value is exact: {}.", value.display()),
                    None,
                ),
                TrigProof::Angle(angle) => (
                    format!("The trigonometric value is exact: {}.", angle.display()),
                    None,
                ),
                TrigProof::Identity { exclusions: false } => {
                    ("The trigonometric identity holds for all real x.".into(), None)
                }
                TrigProof::Identity { exclusions: true } => (
                    "The trigonometric identity holds where both written sides are defined."
                        .into(),
                    None,
                ),
            },
            LineState::TrigDomainOnly { evidence } => (trig_domain_tip(evidence), None),
            LineState::ImplicitDomainOnly { evidence } => (implicit_domain_tip(evidence), None),
            LineState::Unit => ("The unit conversion is exact.".into(), None),
            LineState::Discrete => ("The discrete claim is exact.".into(), None),
            LineState::LongDivision => ("This part of the long division is exact.".into(), None),
            LineState::Application => ("The calculus application is exact.".into(), None),
            LineState::Integral { family, domain } => (
                format!(
                    "{}{}",
                    if *family {
                        "The antiderivative family is correct."
                    } else {
                        "The antiderivative is correct."
                    },
                    integral_domain_note(domain)
                ),
                None,
            ),
            LineState::Definite => ("The definite integral is exact.".into(), None),
            LineState::Improper { verdict } => (
                match verdict {
                    crate::math::ImproperVerdict::Converges { value } => {
                        format!("The improper integral converges to {}.", number(*value))
                    }
                    crate::math::ImproperVerdict::Diverges => {
                        "The improper integral diverges.".into()
                    }
                },
                None,
            ),
            LineState::Area => ("The area is exact and positive.".into(), None),
            LineState::Series { result } => match result {
                SeriesResult::Taylor { center, degree } => (
                    format!(
                        "The degree-{} Taylor polynomial centered at {} is exact.",
                        degree,
                        number(*center)
                    ),
                    None,
                ),
                SeriesResult::PowerSeriesRadius { radius } => (
                    format!("The radius of convergence is {}.", radius_text(*radius)),
                    None,
                ),
                SeriesResult::PowerSeriesEndpoint { at, verdict } => (
                    format!(
                        "At x = {}, the series {}.",
                        number(*at),
                        match verdict {
                            SeriesVerdict::ConvergesAbsolutely => "converges absolutely",
                            SeriesVerdict::ConvergesConditionally => "converges conditionally",
                            SeriesVerdict::Diverges => "diverges",
                        }
                    ),
                    None,
                ),
                SeriesResult::FiniteSum { value } => {
                    (format!("The finite sum is exact: {}.", number(*value)), None)
                }
                SeriesResult::ClosedForm { index, bound } => (
                    format!("The closed form is exact for every {bound}, in {index}."),
                    None,
                ),
                SeriesResult::NthTerm { name } => (
                    format!("The nth term of {name} is exact."),
                    None,
                ),
                SeriesResult::Sequence { limit } => (
                    match limit {
                        LimitValue::Finite(value) => {
                            format!("The sequence converges to {}.", number(*value))
                        }
                        LimitValue::Constant(value) => {
                            format!("The sequence converges to {}.", value.text())
                        }
                        LimitValue::Symbolic(value) => {
                            format!("The sequence converges to {}.", value.as_str())
                        }
                        LimitValue::PositiveInfinity => "The sequence diverges to +∞.".into(),
                        LimitValue::NegativeInfinity => "The sequence diverges to −∞.".into(),
                        LimitValue::DoesNotExist => "The sequence has no limit.".into(),
                    },
                    None,
                ),
                SeriesResult::Series { verdict, sum } => (
                    match (verdict, sum) {
                        (SeriesVerdict::ConvergesAbsolutely, Some(sum)) => format!(
                            "The series converges absolutely, with exact sum {}.",
                            number(*sum)
                        ),
                        (SeriesVerdict::ConvergesAbsolutely, None) => {
                            "The series converges absolutely.".into()
                        }
                        (SeriesVerdict::ConvergesConditionally, _) => {
                            "The series converges conditionally.".into()
                        }
                        (SeriesVerdict::Diverges, _) => "The series diverges.".into(),
                    },
                    None,
                ),
            },
            LineState::Given => ("The given-dependent step is exact.".into(), None),
            LineState::Probability => {
                ("The Bernoulli or binomial claim is exact.".into(), None)
            }
            LineState::Stats => ("The descriptive statistic is exact.".into(), None),
            LineState::Unsupported(e) => {
                let text = match e {
                    crate::math::StepError::LeavesOut { at } => return (format!("Grey: true as far as it goes, but it leaves out x = {}.", number(*at)), None, None, false),
                    crate::math::StepError::Rounded => "Grey: right to the places written, but not equal. Write ≈ for a rounded value.",
                    crate::math::StepError::Unreadable => "Grey: the ink could not be read.",
                    crate::math::StepError::AmbiguousReading => "Grey: the ink could be read two ways, and they do not agree.",
                    crate::math::StepError::TornRow => "Grey: this looks like a piece of its row, so it is not checked alone.",
                    crate::math::StepError::WeakReading => "Grey: this may be wrong, but the reading is not certain enough to mark it.",
                    crate::math::StepError::IsolatedWrong => "Grey: the next line recovers from the line before this one, so this may have been misread or already corrected.",
                    crate::math::StepError::IncompleteSolutions => "Grey: those solutions are correct, but the full set is not there yet.",
                    crate::math::StepError::ExtraSolutions => "Grey: this also has an answer the equation above does not. Try each answer in the equation you started from.",
                    crate::math::StepError::UnsupportedConic => "Grey: this conic claim is outside the exact forms (an ellipse, hyperbola or parabola with no xy term).",
                    crate::math::StepError::UnsupportedPolar => "Grey: this polar or parametric claim is outside the exact forms at special angles.",
                    crate::math::StepError::UnsupportedTriangle => "Grey: these triangle givens do not determine that value exactly at special angles.",
                    crate::math::StepError::UnsupportedSignChart => "Grey: this sign chart or domain claim is outside the exact rational forms.",
                    crate::math::StepError::MixedBranches => "Grey: this ± claim does not hold on both the + and - readings, so it is not marked.",
                    crate::math::StepError::NoContext => "Grey: an earlier line was not proven.",
                    crate::math::StepError::UnclearPrecision => "Grey: write the rounded result as a decimal so its precision is clear.",
                    crate::math::StepError::ApproximateContext => "Grey: a rounded line cannot supply exact context.",
                    crate::math::StepError::Undefined => "Grey: that operation has no exact value.",
                    crate::math::StepError::NumericForm => "Grey: these numeric forms cannot be compared exactly.",
                    crate::math::StepError::MixedForms => "Grey: an expression and an equation are different written claims.",
                    crate::math::StepError::LimitForm => "Grey: the limit notation is incomplete.",
                    crate::math::StepError::LimitVariable => "Grey: limits here use x only.",
                    crate::math::StepError::LimitPoint => "Grey: the approach value is not an exact number.",
                    crate::math::StepError::LimitValue => "Grey: the claimed limit must be exact, +∞, -∞ or DNE.",
                    crate::math::StepError::UnsupportedLimit => "Grey: this limit is outside the checker's exact forms.",
                    crate::math::StepError::DerivativeForm => "Grey: the derivative notation is incomplete.",
                    crate::math::StepError::DerivativeVariable => "Grey: derivatives here use x only.",
                    crate::math::StepError::UnsupportedDerivative => "Grey: this derivative is outside the checker's exact polynomial, rational, exponential and logarithmic forms.",
                    crate::math::StepError::TrigForm => "Grey: the trigonometric claim is incomplete.",
                    crate::math::StepError::UnsupportedTrig => "Grey: this trigonometric form is outside the checker's exact values, bounded identities and bounded solution sets.",
                    crate::math::StepError::TrigEquation => "Grey: a trigonometric equation needs an explicit finite interval, as in `sin(x) = 1/2 for 0 <= x <= 2pi`.",
                    crate::math::StepError::UnprovenTrig => "Grey: the trigonometric identity has no exact special-angle witness.",
                    crate::math::StepError::UnprovenTrigDomain => "Grey: the two sides' written domains cannot be proven the same.",
                    crate::math::StepError::UnprovenExpLog => "Grey: this exponential or logarithmic derivative has no exact witness.",
                    crate::math::StepError::UnprovenExpLogDomain => "Grey: the claimed side's written domain cannot be proven to cover the original function.",
                    crate::math::StepError::UnitForm => "Grey: the unit notation is incomplete or uses an unsupported power.",
                    crate::math::StepError::UnsupportedUnit => "Grey: that unit is outside the exact metric allowlist.",
                    crate::math::StepError::GivenForm => "Grey: write a given as `given f(x) = ...`.",
                    crate::math::StepError::UnknownGiven => "Grey: this function has no given definition in this box.",
                    crate::math::StepError::ConflictingGiven => "Grey: two definitions for this function disagree.",
                    crate::math::StepError::CircularGiven => "Grey: given definitions depend on each other.",
                    crate::math::StepError::UnsupportedGiven => "Grey: this given is outside the exact polynomial and rational forms.",
                    crate::math::StepError::ConflictingQuantity => "Grey: two written values for this name disagree.",
                    crate::math::StepError::CircularQuantity => "Grey: these quantity definitions depend on each other.",
                    crate::math::StepError::UnresolvedQuantity => "Grey: a name here still has no exact value or formula.",
                    crate::math::StepError::UnsupportedQuantity => "Grey: this quantity line is outside exact scalar formulas.",
                    crate::math::StepError::AbsForm => "Grey: write an absolute value as |expression| with one relation.",
                    crate::math::StepError::UnsupportedAbs => "Grey: absolute values are checked for linear expressions with a constant bound.",
                    crate::math::StepError::ApplicationForm => "Grey: write a tangent as `tangent of f at x = a is y = mx + b`, or an extremum claim with an explicit function and interval.",
                    crate::math::StepError::UnsupportedApplication => "Grey: this application needs a polynomial or rational function with exact rational critical points and interval endpoints.",
                    crate::math::StepError::NoRationalBoundary => "Grey: a boundary is not rational, so no exact interval can be written.",
                    crate::math::StepError::UnsupportedRadical => "Grey: this radical claim is outside the checker's exact roots.",
                    crate::math::StepError::UnsupportedConstant => "Grey: this constant claim is outside the checker's exact pi, logarithm and fractional-power slice.",
                    crate::math::StepError::DivisionForm => "Grey: write a division claim as `quotient of P by D is Q remainder R`, with any missing divisor zero written as `for x != r`.",
                    crate::math::StepError::IntegralForm => "Grey: write an antiderivative as `int f dx = F`, a definite integral as `int_0^1 f dx = value`, or an area as `area under f from a to b = value`.",
                    crate::math::StepError::UnsupportedIntegral => "Grey: this integral needs an exact primitive and rational bounds the checker can write.",
                    crate::math::StepError::ImproperIntegral => "Grey: the integrand is undefined inside the interval, so the fundamental theorem does not apply to a proper integral.",
                    crate::math::StepError::NotImproper => "Grey: this is a proper integral, not an improper one.",
                    crate::math::StepError::ImproperForm => "Grey: write an improper integral as `int_1^inf f dx = value` or `int_0^1 f dx diverges`.",
                    crate::math::StepError::UnsupportedImproper => "Grey: this improper integral needs an exact monomial primitive, rational bounds and finite one-sided limits.",
                    crate::math::StepError::UnsupportedArea => "Grey: the area needs an integrand with one exact sign on the interval.",
                    crate::math::StepError::SeriesForm => "Grey: write a finite sum as `sum_{n=1}^5 f = value`, an infinite series as `sum_{n=1}^inf f = value` or `sum_{n=1}^inf f converges|diverges`, or a sequence as `sequence f converges to value`.",
                    crate::math::StepError::SeriesVariable => "Grey: series here use index n with integer bounds.",
                    crate::math::StepError::SeriesRange => "Grey: the finite summation range is reversed or too long to certify exactly.",
                    crate::math::StepError::UnsupportedSeries => "Grey: this sequence or series is outside the exact geometric, p-series, alternating-p or term-test forms.",
                    crate::math::StepError::UnsupportedSeriesSum => "Grey: convergence is proven, but this series has no exact sum in the checker's forms.",
                    crate::math::StepError::TaylorForm => "Grey: write a Taylor claim as `taylor f(x) at a degree k = P(x)` or `maclaurin f(x) degree k = P(x)`.",
                    crate::math::StepError::TaylorRange => "Grey: Taylor degrees here are 0 through 12.",
                    crate::math::StepError::UnsupportedTaylor => "Grey: this Taylor claim needs an exact polynomial, rational or supported Maclaurin function and a rational center.",
                    crate::math::StepError::PowerSeriesForm => "Grey: write a power series as `power series for f(x) has radius R` or `power series for f(x) converges|diverges at x = a`.",
                    crate::math::StepError::UnsupportedPowerSeries => "Grey: this power series or endpoint is outside the exact supported forms.",
                    crate::math::StepError::DiscreteForm => "Grey: write a discrete claim with its full form, such as `(p ∧ q) ↔ (q ∧ p)`, `{1,2} ⊆ {1,2,3}`, `17 ≡ 5 (mod 6)`, `C(5,2) = 10` or `n ∈ O(n^2)`.",
                    crate::math::StepError::UnsupportedDiscrete => "Grey: this discrete form is outside the exact bounded checks, so no verdict is invented for it.",
                    crate::math::StepError::DiscreteRange => "Grey: this discrete claim is past the exact bounded check (at most 10 logic variables, 64 set elements, a counting argument up to 10000, or a 128-character polynomial side or modulus).",
                    crate::math::StepError::ConflictingDiscreteSet => "Grey: two definitions of this set in one box disagree.",
                    crate::math::StepError::LongDivisionForm => "Grey: this long division is incomplete. Fill every row of the scaffold before it can be judged.",
                    crate::math::StepError::ProbabilityForm => "Grey: write a model as `X ~ Binomial(n, p)` or `X ~ Bernoulli(p)`, and a claim as `E[X] = ...`, `Var(X) = ...` or `P(X = k) = ...`.",
                    crate::math::StepError::UnsupportedProbability => "Grey: this probability claim is outside the exact Bernoulli and bounded binomial forms.",
                    crate::math::StepError::ProbabilityRange => "Grey: the probability must be between 0 and 1, and the trial count a bounded nonnegative integer.",
                    crate::math::StepError::ConflictingProbability => "Grey: two models for this variable disagree.",
                    crate::math::StepError::UnknownProbability => "Grey: this variable has no Bernoulli or binomial model in this box.",
                    crate::math::StepError::StatsForm => "Grey: write a descriptive statistic as `mean = value` or `mean of [1, 2, 3] = value` with exact values.",
                    crate::math::StepError::StatsContext => "Grey: this box needs one readable `data = [...]` list for that statistic.",
                    crate::math::StepError::UnsupportedStats => "Grey: the data do not determine that statistic exactly.",
                    _ => "Grey: this step is outside the checker's math.",
                };
                (text.into(), None)
            }
            LineState::Wrong { counterexample } => {
                let numeric = counterexample.number_pair().is_some();
                let limit_claim = counterexample.limit_pair().is_some();
                let derivative_claim = counterexample.derivative_evidence().is_some();
                let trig_claim = counterexample.trig_evidence().is_some();
                let unit_claim = counterexample.unit_evidence().is_some();
                let application_claim = counterexample.application_evidence().is_some();
                let integral_claim = counterexample.integral_evidence().is_some() && counterexample.precalc_evidence().is_none();
                let division_claim = counterexample.division_evidence().is_some();
                let long_division_claim = counterexample.long_division_evidence().is_some();
                let series_claim = counterexample.series_evidence().is_some();
                let discrete_claim = counterexample.discrete_evidence().is_some();
                let probability_claim = counterexample.probability_evidence().is_some();
                let stats_claim = counterexample.stats_evidence().is_some();
                let precalc_claim = counterexample.precalc_evidence().is_some();
                let trig_identity = counterexample
                    .trig_evidence()
                    .is_some_and(TrigEvidence::is_identity);
                let trig_solutions = counterexample
                    .trig_evidence()
                    .is_some_and(TrigEvidence::is_solutions);
                let base = if limit_claim {
                    format!(
                        "Not the limit: {}.{}",
                        witness(counterexample),
                        counterexample.limit_continuity().map(continuity_note).unwrap_or_default()
                    )
                } else if derivative_claim {
                    format!("Not the derivative: {}.", witness(counterexample))
                } else if unit_claim {
                    format!("Not a correct unit conversion: {}.", witness(counterexample))
                } else if integral_claim {
                    let prefix = match counterexample.integral_evidence() {
                        Some(crate::math::IntegralEvidence::Antiderivative(_)) => {
                            "Not the antiderivative"
                        }
                        Some(crate::math::IntegralEvidence::Area { .. }) => "Not the area",
                        Some(crate::math::IntegralEvidence::Improper(_)) => {
                            "Not the improper integral"
                        }
                        Some(
                            crate::math::IntegralEvidence::Method { .. }
                            | crate::math::IntegralEvidence::MethodTrig { .. }
                            | crate::math::IntegralEvidence::MethodSymbolic { .. }
                            | crate::math::IntegralEvidence::MethodDomain(_)
                            | crate::math::IntegralEvidence::MethodBounds { .. },
                        ) => "Not this method step",
                        Some(crate::math::IntegralEvidence::Vector(_)) => "Not this vector claim",
                        Some(crate::math::IntegralEvidence::Coord(_)) => {
                            "Not this coordinate claim"
                        }
                        Some(
                            crate::math::IntegralEvidence::TwoVariable { .. }
                            | crate::math::IntegralEvidence::TwoVariableDifference { .. }
                            | crate::math::IntegralEvidence::TwoVariableDomain { .. },
                        ) => "Not this two-variable claim",
                        Some(crate::math::IntegralEvidence::Matrix(_)) => "Not this matrix claim",
                        Some(crate::math::IntegralEvidence::Implicit(_)) => "Not right",
                        _ => "Not the integral",
                    };
                    format!("{prefix}: {}.", witness(counterexample))
                } else if series_claim {
                    let prefix = match counterexample.series_evidence() {
                        Some(crate::math::SeriesEvidence::FiniteSum { .. }) => "Not the finite sum",
                        Some(crate::math::SeriesEvidence::NthTerm { .. }) => "Not the nth term",
                        Some(crate::math::SeriesEvidence::NthTermParameter { .. }) => {
                            "Not the sequence parameter"
                        }
                        Some(crate::math::SeriesEvidence::ClosedForm { .. }) => {
                            "Not the closed form"
                        }
                        Some(crate::math::SeriesEvidence::Sequence { .. }) => {
                            "Not the sequence limit"
                        }
                        Some(crate::math::SeriesEvidence::Value { .. }) => {
                            "Not the series sum"
                        }
                        Some(crate::math::SeriesEvidence::TaylorCoefficient { .. }) => {
                            "Not the Taylor coefficient"
                        }
                        Some(crate::math::SeriesEvidence::Radius { .. }) => {
                            "Wrong radius"
                        }
                        Some(crate::math::SeriesEvidence::Endpoint { .. }) => {
                            "Wrong endpoint check"
                        }
                        _ => "Wrong convergence",
                    };
                    format!("{prefix}: {}.", witness(counterexample))
                } else if long_division_claim {
                    format!("Not this part of the division: {}.", witness(counterexample))
                } else if division_claim {
                    format!("Not the division: {}.", witness(counterexample))
                } else if probability_claim {
                    format!("Not the probability: {}.", witness(counterexample))
                } else if application_claim {
                    let prefix = match counterexample.application_evidence() {
                        Some(ApplicationEvidence::Tangent { .. }) => "Not the tangent",
                        Some(ApplicationEvidence::MonotonicExtra { .. }) => {
                            "Wrong interval"
                        }
                        Some(ApplicationEvidence::ConcaveExtra { .. }) => {
                            "Not the concavity"
                        }
                        Some(ApplicationEvidence::NoInflection { .. }) => {
                            "Not the inflection point"
                        }
                        Some(ApplicationEvidence::CriticalExtra { .. }) => {
                            "Not the critical points"
                        }
                        _ => "Not the extremum",
                    };
                    format!("{prefix}: {}.", witness(counterexample))
                } else if trig_identity {
                    format!("Not identical: {}.", witness(counterexample))
                } else if trig_solutions {
                    format!("Different solutions: {}.", witness(counterexample))
                } else if trig_claim {
                    format!("Wrong trig value: {}.", witness(counterexample))
                } else if precalc_claim {
                    let prefix = match counterexample.precalc_evidence() {
                        Some(PrecalcEvidence::ConicPoint { .. } | PrecalcEvidence::ConicValue { .. }) => {
                            "Not this conic claim"
                        }
                        Some(
                            PrecalcEvidence::PolarPoint { .. }
                            | PrecalcEvidence::PolarValue { .. }
                            | PrecalcEvidence::ParametricPoint { .. },
                        ) => "Not this polar claim",
                        Some(PrecalcEvidence::TriangleValue { .. }) => "Not this triangle claim",
                        Some(PrecalcEvidence::RationalClaim { .. }) => "Not this domain claim",
                        _ => "Not this sign chart",
                    };
                    format!("{prefix}: {}.", witness(counterexample))
                } else if discrete_claim {
                    format!("Not so: {}.", witness(counterexample))
                } else if stats_claim {
                    format!("Doesn't match: {}.", witness(counterexample))
                } else if counterexample.is_identity() {
                    format!("Not identical: {}.", witness(counterexample))
                } else if numeric {
                    format!("Not equal: {}.", witness(counterexample))
                } else if counterexample.algebraic().is_none() && counterexample.number_pair().is_none() {
                    // One point where exactly one of the two lines holds.
                    format!("{} fits one line but not the other.", witness(counterexample))
                } else {
                    let prefix = match counterexample.algebraic() {
                        Some(crate::math::AlgebraicEvidence::Point { .. } | crate::math::AlgebraicEvidence::Root { .. }) => "Different solutions",
                        _ => "Not equal",
                    };
                    format!("{prefix}: {}.", witness(counterexample))
                };
                let identity = counterexample.is_identity() || trig_claim || unit_claim;
                // A claim is judged on its own, so the checker's exact answer
                // can be written back even when no single-edit repair exists.
                let corrected = current_text.and_then(|c| self.correction(c, counterexample));
                let found = if numeric || identity || limit_claim || derivative_claim || unit_claim || application_claim || integral_claim || division_claim || long_division_claim || series_claim || discrete_claim || probability_claim || stats_claim || precalc_claim {
                    None
                } else {
                    previous.zip(current_text).and_then(|(p, c)| {
                        let repairs = crate::hint::repairs(p, c)?;
                        unique_repair = repairs.unique;
                        Some(repairs.best.map_or(crate::hint::Hint::Generic, crate::hint::Hint::Repair))
                    })
                };
                match found {
                    Some(crate::hint::Hint::Repair(repair)) => {
                        let answer = current_text.and_then(|c| repair.apply(c));
                        let message = crate::hint::Hint::Repair(repair.clone()).message();
                        repair_out = Some(repair);
                        (format!("{base} {message}"), answer)
                    }
                    Some(crate::hint::Hint::Generic) => (format!("{base} Check this step."), None),
                    None => (base, corrected),
                }
            }
            LineState::Carried { root, counterexample } => {
                (format!("From the mistake on step {} ({}).", root + 1, witness(counterexample)), None)
            }
        };
        (message, answer, repair_out, unique_repair)
    }

    /// The proved correction for a wrong claim: the checker's own evidence
    /// first, then exact polynomial division, then a differentiated candidate.
    /// Every answer is proved again.
    fn correction(&self, current: &str, c: &Counterexample) -> Option<String> {
        self.evidence_correction(current, c)
            .or_else(|| {
                c.division_evidence()
                    .and_then(|_| crate::math::division_proved_correction(current))
            })
            .or_else(|| crate::math::proved_correction(current))
    }

    /// A correction built only from evidence that names the whole written
    /// side, proved again before it is shown.
    fn evidence_correction(&self, current: &str, c: &Counterexample) -> Option<String> {
        let number = |v: crate::math::Rational| {
            if v.denom() == 1 {
                v.numer().to_string()
            } else {
                format!("{}/{}", v.numer(), v.denom())
            }
        };
        // Only evidence that names the whole written side can correct it. A
        // value at one point (`at x = 0, the derivative is 2`) says nothing
        // about the rest of the side, so it is never written as an answer.
        let whole_derivative = |evidence: &DerivativeEvidence| match evidence {
            DerivativeEvidence::Symbolic { expected, .. } => Some(expected.clone()),
            _ => None,
        };
        let expected = if let Some(evidence) = c.derivative_evidence() {
            whole_derivative(&evidence)?
        } else {
            match c.integral_evidence()? {
                crate::math::IntegralEvidence::Antiderivative(evidence) => whole_derivative(evidence)?,
                // A definite integral or an area is one whole value.
                crate::math::IntegralEvidence::Value { actual, .. }
                | crate::math::IntegralEvidence::Area { actual, .. } => number(*actual),
                crate::math::IntegralEvidence::MethodSymbolic { expected, .. } => expected.clone(),
                _ => return None,
            }
        };
        // The evidence is written for people: `·` is a display product the
        // parser does not read, so it goes back to the input spelling.
        let expected = expected.replace(['·', '⋅'], "*");
        let at = current.rfind('=')? + 1;
        let fixed = format!("{} {}", current[..at].trim_end(), expected.trim_start_matches('+'));
        // Show it only if the checker proves the corrected claim itself.
        matches!(crate::math::check_step(&fixed, &fixed), crate::math::Step::Right).then_some(fixed)
    }

    /// Closes a typed hint once its line is fixed, gone, or no longer proven wrong.
    fn refresh_word_hint(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let stale = self.word_hint.as_ref().is_some_and(|h| {
            self.notes[i].items().get(h.item).is_none_or(|item| {
                !item.alive
                    || !matches!(&item.body, Body::Words { text, .. }
                        if words::paragraph(text, h.para) == Some(h.source.as_str())
                            && self.word_hint_still(text, h))
            })
        });
        if stale {
            self.word_hint = None;
            self.hint_open.go(0.0, self.now, 0.3);
        }
    }

    /// Whether the derivation a typed card was computed from still stands:
    /// the same proven predecessor for a repair, the same exact witness
    /// for an evidence card. An edit or undo anywhere that changes either
    /// makes the card stale, so it closes instead of naming a value the
    /// line no longer claims.
    fn word_hint_still(&self, text: &str, h: &WordHint) -> bool {
        if let Some(evidence) = &h.evidence {
            return matches!(
                words::checks(text).get(h.para),
                Some(Some(LineState::Wrong { counterexample })) if counterexample == evidence
            );
        }
        if let Some(domain) = &h.domain {
            return matches!(
                words::checks(text).get(h.para),
                Some(Some(LineState::TrigDomainOnly { evidence })) if evidence == domain
            );
        }
        words::context(text, h.para)
            .is_some_and(|(previous, _)| h.previous.as_deref() == Some(previous))
    }

    /// The card a typed paragraph would show now: a proven algebra repair
    /// when the paragraph follows a proven line, and otherwise the exact
    /// evidence of a claim the checker proved wrong on its own, such as a
    /// lone limit, derivative or definite integral with no line before it,
    /// or the domain tip of a yellow domain-only identity. Correct and
    /// unproved paragraphs show nothing.
    fn word_hint_content(&self, text: &str, para: usize) -> Option<WordCard> {
        let source = words::paragraph(text, para)?.to_string();
        let state = words::checks(text).get(para).cloned().flatten();
        if matches!(state, Some(LineState::Wrong { .. })) {
            if let Some((previous, current)) = words::context(text, para) {
                if let Some(found) = crate::hint::hint(previous, current) {
                let answer = match &found {
                    crate::hint::Hint::Repair(r) => r.apply(current),
                    crate::hint::Hint::Generic => None,
                };
                // A generic hint gives way to the exact algebraic or trig
                // witness, which names the value the line leaves out or adds.
                let exact = matches!(found, crate::hint::Hint::Generic)
                    && matches!(
                        &state,
                        Some(LineState::Wrong { counterexample })
                            if counterexample.algebraic().is_some()
                                || counterexample.trig_evidence().is_some()
                    );
                if exact {
                    let state = state.as_ref()?;
                    let (message, answer) =
                        self.state_message(state, Some(previous), Some(current));
                    let evidence = match state {
                        LineState::Wrong { counterexample } => Some(counterexample.clone()),
                        _ => None,
                    };
                    return Some(WordCard {
                        message,
                        answer,
                        source,
                        previous: Some(previous.to_string()),
                        evidence,
                        domain: None,
                    });
                }
                return Some(WordCard {
                    message: found.message().to_string(),
                    answer,
                    source,
                    previous: Some(previous.to_string()),
                    evidence: None,
                    domain: None,
                });
            }
            }
        }
        let state = state?;
        if let LineState::TrigDomainOnly { evidence } = &state {
            let domain = Some(evidence.clone());
            let (previous, current) = match words::context(text, para) {
                Some((previous, current)) => (Some(previous), Some(current)),
                None => (None, Some(source.as_str())),
            };
            let (message, answer) = self.state_message(&state, previous, current);
            return Some(WordCard {
                message,
                answer,
                source,
                previous: None,
                evidence: None,
                domain,
            });
        }
        let LineState::Wrong { counterexample } = &state else { return None };
        let evidence = counterexample.clone();
        let (previous, current) = match words::context(text, para) {
            Some((previous, current)) => (Some(previous), Some(current)),
            None => (None, Some(source.as_str())),
        };
        let (message, answer) = self.state_message(&state, previous, current);
        Some(WordCard {
            message,
            answer,
            source,
            previous: None,
            evidence: Some(evidence),
            domain: None,
        })
    }

    /// Opens a checker-backed hint on a typed paragraph.
    fn open_word_hint(&mut self, k: usize, para: usize) {
        let Screen::Note(i) = self.screen else { return };
        let card = {
            let Some(item) = self.notes[i].items().get(k) else { return };
            let Body::Words { text, .. } = &item.body else { return };
            let Some(card) = self.word_hint_content(text, para) else { return };
            card
        };
        self.note_help_typed(i, k, para);
        self.hint = None;
        self.live_tip = None;
        self.word_hint = Some(WordHint {
            item: k,
            para,
            source: card.source,
            message: card.message,
            answer: card.answer,
            previous: card.previous,
            evidence: card.evidence,
            domain: card.domain,
        });
        self.hint_open = Ease::at(0.0);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    /// The visible hint text, for tests and accessibility.
    pub fn shown_hint(&self) -> Option<&str> {
        if let Some(h) = &self.word_hint {
            let shown = if self.shelf.prefs.answers { h.answer.as_deref().unwrap_or(&h.message) } else { h.message.as_str() };
            return Some(shown);
        }
        self.hint.filter(|_| self.hint_open.to > 0.0).map(|_| "hint")
    }

    /// The visible live feedback, for tests and accessibility.
    pub fn shown_live_tip(&self) -> Option<&str> {
        self.live_tip.as_ref().map(|t| t.message.as_str())
    }

    /// The proved corrected equation shown when a wrong-step tip is expanded.
    pub fn shown_live_equation(&self) -> Option<&str> {
        self.live_tip
            .as_ref()
            .filter(|t| self.hint_open.to == 1.0 && t.reveal >= TipReveal::Equation)
            .and_then(|t| t.ghost_text.as_deref())
    }

    /// The proved final answer shown after dragging down the corrected equation.
    pub fn shown_live_answer(&self) -> Option<&str> {
        self.live_tip
            .as_ref()
            .filter(|t| self.hint_open.to == 1.0 && t.reveal >= TipReveal::Answer)
            .and_then(|t| t.final_answer.as_deref())
    }

    /// The short notice the app is showing, for tests and accessibility.
    pub fn shown_toast(&self) -> Option<&str> {
        self.toast.as_ref().map(|t| t.0.as_str())
    }

    /// The shell finished offering a saved PDF.
    pub fn export_saved(&mut self) {
        self.say("Saved");
    }

    /// The writer dismissed the save picker. The note and generated PDF stay.
    pub fn export_cancelled(&mut self) {
        self.say("Save cancelled");
    }

    /// The shell could not write the chosen PDF.
    pub fn export_failed(&mut self, problem: SaveProblem) {
        self.say(match problem {
            SaveProblem::Gone => "That worksheet PDF is gone.",
            SaveProblem::SameName => "Choose another file name.",
            SaveProblem::NoFolder => "That folder isn't there.",
            SaveProblem::Write => "Couldn't save that PDF.",
        });
    }

    pub fn live_tip_answer(&self) -> Option<&str> {
        self.live_tip.as_ref().and_then(|t| t.answer.as_deref())
    }

    /// What is known about one box. Never whether the writer marked it done.
    pub fn question_check(&self, q: usize) -> CheckState {
        let Screen::Note(i) = self.screen else { return CheckState::NotStarted };
        let rows = self.notes[i].row(q);
        check_state(&self.notes[i], q, rows.as_deref(), self.reader_seen)
    }

    /// What is known about one written line, including whether checking is
    /// waiting or unavailable. None means there is no such line.
    pub fn line_check(&self, q: usize, l: usize) -> Option<CheckState> {
        let Screen::Note(i) = self.screen else { return None };
        line_check(&self.notes[i], q, l, self.reader_seen)
    }

    /// The confident transcript of one handwritten line, if it has been read.
    pub(crate) fn line_transcript(&self, i: usize, q: usize, l: usize) -> Option<String> {
        self.notes[i].line_texts.get(&q).and_then(|t| t.get(l)).cloned()
    }

    /// The typeset layout of one line's transcript, laid out once per
    /// transcript and kept. None when the line was never confidently read
    /// or its transcript cannot be laid out.
    pub(crate) fn typeset_line(&mut self, i: usize, q: usize, l: usize) -> Option<std::rc::Rc<crate::mathtext::Layout>> {
        let text = self.line_transcript(i, q, l)?;
        let id = self.notes[i].id;
        let key = (id, q, l);
        let hit = match self.typeset_cache.get(&key) {
            Some((held, lay)) if *held == text => Some(lay.clone()),
            _ => None,
        };
        if let Some(cached) = hit {
            self.typeset_order.touch(&key);
            return cached;
        }
        let lay = crate::mathtext::layout(&text, &self.scene.text).map(std::rc::Rc::new);
        self.typeset_cache.insert(key, (text, lay.clone()));
        self.typeset_order.touch(&key);
        while self.typeset_cache.len() > MAX_TYPESET {
            match self.typeset_order.pop_oldest() {
                Some(old) => {
                    self.typeset_cache.remove(&old);
                }
                None => break,
            }
        }
        lay
    }

    /// Whether one line is on screen typeset, with its ink hidden.
    fn shows_typeset(&self, q: usize, l: usize) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        self.notes[i].formatted(q)
            && self.line_transcript(i, q, l).is_some_and(|text| {
                self.typeset_cache.get(&(self.notes[i].id, q, l)).is_some_and(|(held, lay)| *held == text && lay.is_some())
            })
    }

    /// Whether any line of a question can be shown typeset.
    pub(crate) fn any_typeset(&mut self, i: usize, q: usize) -> bool {
        let lines = self.notes[i].lines(q).len();
        (0..lines).any(|l| self.typeset_line(i, q, l).is_some())
    }

    /// Accepts the picked printed row as the question's premise. The
    /// row's text is exact text-layer text; this explicit act verifies
    /// its role as the prompt, with the model's refusals for labelled
    /// answers, worked examples and rows outside the frame.
    fn use_premise(&mut self, i: usize, q: usize) {
        let Some((_, span)) = self.premise_pick.filter(|(picked, _)| *picked == q) else {
            return;
        };
        match self.notes[i].set_premise(q, span) {
            Ok(()) => {
                self.premise_pick = None;
                self.ink_changed();
                self.say("Printed premise set. Writing under it will be checked against it.");
            }
            Err(e) => self.say(match e {
                crate::model::PremiseError::LabelledAnswer => {
                    "That row is labelled as an answer, so it can't be the premise."
                }
                crate::model::PremiseError::WorkedExample => {
                    "That row is in a worked example, so it can't be the premise."
                }
                crate::model::PremiseError::OutsideFrame => {
                    "That row is outside the question's box."
                }
                crate::model::PremiseError::TooLong => {
                    "That printed row is too long to be a premise."
                }
                _ => "That row can't be used as the premise.",
            }),
        }
    }

    fn drop_premise(&mut self, i: usize, q: usize) {
        if self.premise_pick.is_some_and(|(picked, _)| picked == q) {
            self.premise_pick = None;
        }
        if self.notes[i].remove_premise(q) {
            self.ink_changed();
            self.say("Printed premise removed");
        }
    }

    fn toggle_format(&mut self, i: usize, q: usize) {
        let on = !self.notes[i].formatted(q);
        if on && !self.any_typeset(i, q) {
            self.say("Nothing here is read yet");
            return;
        }
        if self.notes[i].set_formatted(q, on) {
            self.notes[i].edited = store::now();
            self.touch(i);
            self.ink_stale = true;
            self.say(if on { "Typeset" } else { "Handwriting" });
        }
    }

    /// The next export file in `dir` that no export, from this launch or an
    /// earlier one, already holds, so a new copy never replaces an old one.
    fn next_export(&mut self, dir: &Path) -> PathBuf {
        loop {
            self.exports = self.exports.wrapping_add(1);
            let path = dir.join(format!("export-{}.pdf", self.exports));
            if !path.exists() && !path.with_extension("new").exists() {
                return path;
            }
        }
    }

    /// Makes one question's clean copy on a side thread, so drawing never
    /// waits on it. The result lands in `drain_exports` on a later frame.
    fn clean_copy(&mut self, i: usize, q: usize) {
        let Some(dir) = self.store.clone() else { return };
        let path = self.next_export(&dir);
        let name = format!("{} question {}", self.notes[i].name, self.notes[i].number(q));
        let note = self.notes[i].for_clean_copy(q);
        let text = crate::draw::Text::metrics_only();
        let tx = self.export_sender();
        self.exports_pending += 1;
        let made = std::thread::Builder::new().spawn(move || {
            // A panicked worker still answers, so the pending count always
            // falls and wake() can settle again instead of polling forever.
            let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match crate::export::clean_copy_question(&note, q, &text, &dir) {
                // Write beside the target and rename, so a visible .pdf is
                // always the whole copy, never a half-written file.
                Some(pdf) => match std::fs::write(path.with_extension("new"), &pdf).and_then(|()| std::fs::rename(path.with_extension("new"), &path)) {
                    Ok(()) => ExportDone::Ready(path, name),
                    Err(_) => {
                        let _ = std::fs::remove_file(path.with_extension("new"));
                        ExportDone::Failed
                    }
                },
                None => ExportDone::Nothing,
            }))
            .unwrap_or(ExportDone::Failed);
            let _ = tx.send(done);
        });
        if made.is_err() {
            self.exports_pending -= 1;
            self.say("Couldn't make the PDF");
        }
    }

    fn export_sender(&mut self) -> std::sync::mpsc::Sender<ExportDone> {
        if self.export_tx.is_none() {
            let (tx, rx) = std::sync::mpsc::channel();
            self.export_tx = Some(tx);
            self.export_rx = Some(rx);
        }
        self.export_tx.clone().expect("the export channel exists")
    }

    fn drain_exports(&mut self) {
        let Some(rx) = &self.export_rx else { return };
        let mut done = Vec::new();
        let mut disconnected = false;
        loop {
            match rx.try_recv() {
                Ok(d) => done.push(d),
                Err(std::sync::mpsc::TryRecvError::Empty) => break,
                Err(std::sync::mpsc::TryRecvError::Disconnected) => {
                    disconnected = true;
                    break;
                }
            }
        }
        for d in done {
            self.exports_pending = self.exports_pending.saturating_sub(1);
            match d {
                ExportDone::Ready(path, name) => self.asks.push(Ask::Export(path, name)),
                ExportDone::Nothing => self.say("Nothing here is read yet"),
                ExportDone::Failed => self.say("Couldn't make the PDF"),
            }
        }
        if disconnected {
            // Every worker is gone without answering. Retire the pending
            // count so wake() stops polling, and let the next export open
            // a fresh channel.
            self.exports_pending = 0;
            self.export_tx = None;
            self.export_rx = None;
        }
    }

    /// A shape that tells right, wrong, carried, pending and unavailable apart
    /// without colour. An unsure line takes no mark: its grey stretch of the
    /// box's left edge already says so.
    pub fn live_mark(&self, q: usize, l: usize) -> Option<LiveMark> {
        let Screen::Note(i) = self.screen else { return None };
        let note = &self.notes[i];
        if l >= note.lines(q).len() {
            return None;
        }
        if let Some(state) = note.line_states().get(&q).and_then(|s| s.get(l)) {
            return match state {
                LineState::Proven
                | LineState::Recovered
                | LineState::Limit { .. }
                | LineState::Derivative { .. }
                | LineState::Trig { .. }
                | LineState::Unit
                | LineState::Application
                | LineState::Integral { .. }
                | LineState::Definite
                | LineState::Improper { .. }
                | LineState::Area
                | LineState::Series { .. }
                | LineState::Discrete
                | LineState::Given
                | LineState::Probability
                | LineState::Stats
                | LineState::LongDivision => Some(LiveMark::Check),
                LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. } => Some(LiveMark::Diamond),
                LineState::Wrong { .. } => Some(LiveMark::Cross),
                LineState::Carried { .. } => Some(LiveMark::Link),
                LineState::Unsupported(_) | LineState::Premise => None,
            };
        }
        Some(if self.reader_seen { LiveMark::Pending } else { LiveMark::Unavailable })
    }

    /// A typed paragraph's verdict, with ignored ones greyed.
    pub fn paragraph_state(&self, k: usize, para: usize) -> Option<LineState> {
        if self.ignored(k, para) {
            return None;
        }
        let Screen::Note(i) = self.screen else { return None };
        let Body::Words { text, .. } = &self.notes.get(i)?.items().get(k)?.body else { return None };
        words::checks(text).get(para).cloned().flatten()
    }

    /// The note and content key an ignore would cover, if this is a typed line.
    fn ignore_spot(&self, k: usize, para: usize) -> Option<(Id, u64)> {
        let Screen::Note(i) = self.screen else { return None };
        let n = self.notes.get(i)?;
        let Body::Words { text, .. } = &n.items().get(k)?.body else { return None };
        Some((n.id, words::ignore_key(text, para)?))
    }

    /// Whether the writer chose to leave this paragraph grey. Keys cover the
    /// line and its place, so an edit retires an ignore instead of moving it.
    pub(crate) fn ignored(&self, k: usize, para: usize) -> bool {
        let Some((id, key)) = self.ignore_spot(k, para) else { return false };
        self.shelf.ignored.get(&id).is_some_and(|keys| keys.contains(&key))
    }

    fn ignore_word(&mut self, k: usize, para: usize) {
        let Some((id, key)) = self.ignore_spot(k, para) else { return };
        let keys = self.shelf.ignored.entry(id).or_default();
        if !keys.contains(&key) {
            keys.push(key);
        }
        self.shelf_changed();
    }

    // ---- moving around ----

    /// Scroll wheel and trackpad at a pointer position. Whatever the pointer
    /// is over scrolls: a panel, the library sidebar, or the page.
    pub fn scroll(&mut self, x: f32, y: f32, dx: f32, dy: f32) {
        self.stop_moving();
        self.slide(x, y, dx, dy);
    }

    fn slide(&mut self, x: f32, y: f32, dx: f32, dy: f32) {
        self.live_ribbon = None;
        self.dirty = true;
        let panel = rect(self.w - PANEL, self.head(), PANEL, self.h - self.head());
        if self.screen == Screen::Settings {
            self.topic_y = (self.topic_y - dy).clamp(0.0, (self.topic_tall - self.h).max(0.0));
        } else if self.screen == Screen::Progress {
            self.progress_y = (self.progress_y - dy).clamp(0.0, (self.progress_tall - self.h).max(0.0));
        } else if self.qpanel.is_some() && self.qpanel_rect.has(x, y) {
            let most = self.qpanel_max;
            if let Some(p) = &mut self.qpanel {
                p.y = (p.y - dy).clamp(0.0, most);
            }
        } else if self.screen == Screen::Library && x < self.side_w {
            self.side_y = (self.side_y - dy).clamp(0.0, self.side_tall.max(0.0));
        } else if self.screen == Screen::Library {
            self.scroll_y = (self.scroll_y - dy).clamp(0.0, (self.tall - self.h).max(0.0));
        } else if self.panel && panel.has(x, y) {
            self.panel_y = (self.panel_y - dy).clamp(0.0, (self.panel_tall - self.h).max(0.0));
        } else {
            self.glide_camera(dx, dy);
        }
    }

    /// Moves the page itself, for a fling after the fingers have lifted.
    fn glide_camera(&mut self, dx: f32, dy: f32) {
        self.camera.x += dx;
        self.camera.y += dy;
        self.dock.tuck.go(0.0, self.now, 0.22);
        self.clamp();
    }

    pub fn zoom(&mut self, x: f32, y: f32, by: f32) {
        if !by.is_finite() || by <= 0.0 || self.note().is_none() || self.shelf.prefs.still {
            return;
        }
        if self.zoom_plot_at(x, y, by) {
            return;
        }
        self.live_ribbon = None;
        self.stop_moving();
        let fit = self.fit();
        let c = self.camera;
        let z = (c.zoom * by).clamp(fit * 0.5, fit * 5.0);
        let k = z / c.zoom;
        self.camera = Camera { x: x - (x - c.x) * k, y: y - (y - c.y) * k, zoom: z };
        self.clamp();
    }

    fn stop_moving(&mut self) {
        self.travel = None;
        self.fling = None;
        self.dirty = true;
        if self.focus.take().is_some() {
            self.focus_fade.go(0.0, self.now, 0.2);
        }
    }

    /// A finger that came down to put something away, and won't tap anything.
    pub(crate) fn tap_taken(&mut self, p: &Pointer) {
        self.touch_down(p);
        self.touches.tapped = true;
    }

    pub(crate) fn forget_touches(&mut self) {
        (self.pressed, self.held, self.touches) = (None, None, Touches::default());
        self.pinch = None;
    }

    /// Moves the page up or down, taking a moment over it.
    pub(crate) fn glide(&mut self, dy: f32) {
        self.live_ribbon = None;
        self.travel = Some((self.camera, Camera { y: self.camera.y + dy, ..self.camera }, self.now));
    }

    fn camera_moving(&self) -> bool {
        self.travel.is_some() || self.fling.is_some()
    }

    pub(crate) fn forget_tip_shown(&mut self) {
        self.tip_shown = None;
    }

    /// Glides the page up if a live tip or expanded explanation extends under
    /// the bottom tools (or focus stepper), once per `(q, line, stage)`.
    pub(crate) fn reveal_live_tip(&mut self, key: (usize, usize, u8), top: f32, bottom: f32) {
        if self.tip_shown == Some(key) || self.camera_moving() {
            return;
        }
        let z = self.camera.zoom;
        let top_screen = top * z + self.camera.y;
        let bottom_screen = bottom * z + self.camera.y;
        let mut low = self.floor() - 12.0;
        if self.focus.is_some() {
            low -= 88.0;
        }
        let mut dy = (low - bottom_screen).min(0.0);
        dy = dy.max((self.head() + 8.0 - top_screen).min(0.0));
        let y = self.clamped_y(self.camera.y + dy, z);
        let dy = y - self.camera.y;
        if dy.abs() >= 0.5 {
            self.glide(dy);
        }
        self.tip_shown = Some(key);
    }

    fn touch_down(&mut self, p: &Pointer) {
        let now = self.now;
        {
            let t = &mut self.touches;
            if t.down.is_empty() {
                *t = Touches { start: now, last: now, ..Default::default() };
            }
            t.down.retain(|d| d.0 != p.id);
            t.down.push((p.id, p.kind, p.x, p.y));
            t.most = t.most.max(t.down.len());
            t.speed = [0.0; 2];
        }
        // A second finger astride a worksheet edge or checked step may be
        // opening room or expanding a step; a third finger hands it back.
        if self.touches.down.len() == 2 && p.kind == Kind::Finger {
            self.arm_pinch();
            // Clear a single-finger press on page content so ordinary
            // two-finger zoom starts immediately without an 18px dead zone.
            if self.pinch.is_none()
                && matches!(
                    self.pressed,
                    Some((_, Hit::LiveStep(..) | Hit::PrintLine(..) | Hit::Line(..) | Hit::Word(..) | Hit::Card(..), ..))
                )
            {
                self.pressed = None;
                self.pressed_path.clear();
                self.held = None;
            }
        } else if self.touches.down.len() > 2 {
            self.pinch_overflow();
        }
    }

    /// A claimed pinch opening room, as (question, space in page units).
    pub(crate) fn pinch_opening(&self) -> Option<(usize, f32)> {
        self.pinch.filter(|pr| pr.kind == PinchKind::Room && pr.claimed).map(|pr| (pr.q, pr.extra))
    }

    /// A claimed pinch expanding or closing a checked step, as
    /// `(question, line, progress 0..=1, opening)`.
    pub(crate) fn step_pinch_preview(&self) -> Option<(usize, usize, f32, bool)> {
        self.pinch.filter(|pr| pr.kind == PinchKind::Step && pr.claimed).map(|pr| {
            let p = (pr.extra.abs() / crate::room::PINCH_STEP_TRAVEL).clamp(0.0, 1.0);
            (pr.q, pr.line, p, pr.extra >= 0.0)
        })
    }

    /// Takes hold of the edge two fingers landed astride, if there is one:
    /// a worksheet box's bottom edge, or one checked step's line. When
    /// both qualify, the anchor nearest the fingers' midpoint wins.
    /// Nothing is shown yet: the gesture is held undecided against zoom
    /// until the fingers part mostly vertically, or a breath passes.
    fn arm_pinch(&mut self) {
        if self.pinch.is_some() || self.touches.tapped {
            return;
        }
        let down = self.touches.down.clone();
        if !down.iter().all(|d| d.1 == Kind::Finger) {
            return;
        }
        let (a, b) = ([down[0].2, down[0].3], [down[1].2, down[1].3]);
        let room_q = self.pinch_target(a, b);
        let step = self.step_pinch_target(a, b);
        let (kind, q, line, step_open, step_close) = match (room_q, step) {
            (Some(q), Some(st)) => {
                let cam = self.camera;
                let (wa, wb) = (cam.to_world(a[0], a[1]), cam.to_world(b[0], b[1]));
                let mid_y = (wa[1] + wb[1]) / 2.0;
                let room_anchor = self.note().map_or(f32::INFINITY, |n| n.questions[q].frame.bottom());
                if (mid_y - st.anchor).abs() <= (mid_y - room_anchor).abs() {
                    (PinchKind::Step, st.q, st.line, st.open, st.close)
                } else {
                    (PinchKind::Room, q, 0, None, None)
                }
            }
            (Some(q), None) => (PinchKind::Room, q, 0, None, None),
            (None, Some(st)) => (PinchKind::Step, st.q, st.line, st.open, st.close),
            (None, None) => return,
        };
        let Some(n) = self.note() else { return };
        let max_extra = crate::room::ROOM_MAX.min(crate::room::room_left(n.questions[q].frame));
        self.pinch = Some(PinchRoom {
            kind,
            line,
            step_open,
            step_close,
            q,
            ids: [down[0].0, down[1].0],
            start_span_x: (b[0] - a[0]).abs(),
            start_span_y: (b[1] - a[1]).abs(),
            start_mid: [(a[0] + b[0]) / 2.0, (a[1] + b[1]) / 2.0],
            start_dist: (b[0] - a[0]).hypot(b[1] - a[1]),
            since: self.now,
            claimed: false,
            drained: false,
            extra: 0.0,
            travel: crate::room::ROOM_STEP.min(max_extra),
            max_extra,
            last_span_y: (b[1] - a[1]).abs(),
            last_time: self.now,
            velocity: 0.0,
        });
    }

    /// Whether the local tip may open by gesture on this step: the
    /// checker has actually decided it, proven or proven wrong. Grey,
    /// unread and unproved lines keep ordinary zoom.
    fn step_tip_eligible(&self, i: usize, q: usize, l: usize) -> bool {
        let n = &self.notes[i];
        n.questions.get(q).is_some_and(|question| question.alive && question.script.is_none())
            && n.lines(q).get(l).is_some_and(|line| matches!(line.state, State::Right | State::Wrong | State::DomainOnly))
    }

    /// Whether a spread on the open local tip may reveal the online
    /// layer: exactly what opening consent by tap can show (a cached
    /// answer, or the consent card), never a failed setup. Revealing
    /// it sends nothing; only the card's own Send does.
    fn step_explain_eligible(&self, i: usize, q: usize, l: usize) -> bool {
        let Some(ctx) = self.explain_context_for(i, q, l) else { return false };
        if self.explainer.can_send() && self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)).is_some() {
            return true;
        }
        explainer::build(&self.explainer, &ctx).is_ok()
    }

    /// The level move a settled step gesture takes, rechecked at
    /// release: ink, proof and camera are never touched here, and no
    /// request is queued. Closing the consent layer only hides it, so
    /// a spread can reveal the same card again.
    fn apply_step_arm(&mut self, q: usize, l: usize, arm: StepArm) {
        let Screen::Note(i) = self.screen else { return };
        match arm {
            StepArm::OpenTip => {
                if self.step_tip_eligible(i, q, l) {
                    self.open_live_tip(q, l);
                }
            }
            StepArm::OpenExplain => {
                let open = self.live_tip.as_ref().is_some_and(|t| t.q == q && t.line == l && t.explain.is_none());
                if open && self.step_explain_eligible(i, q, l) {
                    self.open_explain_consent();
                }
            }
            StepArm::CloseExplain => {
                if let Some(tip) = &mut self.live_tip {
                    if tip.q == q
                        && tip.line == l
                        && matches!(tip.explain, Some(ExplainUi::Consent { .. } | ExplainUi::Done(_) | ExplainUi::Failed(_)))
                    {
                        tip.explain = None;
                        self.dirty = true;
                    }
                }
            }
            StepArm::CloseTip => {
                if self.live_tip.as_ref().is_some_and(|t| t.q == q && t.line == l) {
                    if let Some(note) = self.notes.get(i) {
                        if let Some(text) = note.line_texts.get(&q).and_then(|ts| ts.get(l)) {
                            let trimmed = text.trim();
                            if !trimmed.is_empty() {
                                self.dismissed_tips.insert((note.id, q, l, trimmed.to_string()));
                            }
                        }
                    }
                    self.hint_open.go(0.0, self.now, 0.25);
                    self.dirty = true;
                }
            }
        }
    }

    /// The checked step two fingers at screen `a` and `b` can move a
    /// level on, or None for ordinary zoom: the step must be a live
    /// handwritten line the checker decided, both fingers inside its
    /// one question and astride the line's bottom edge, no graph under
    /// either finger, and no overlay, modal control, pen stroke, text
    /// box or open graph claiming the fingers first. Scripted lines
    /// keep their tap hint; gesture levels for them would need a model
    /// of their own. The line nearest the midpoint wins.
    fn step_pinch_target(&self, a: [f32; 2], b: [f32; 2]) -> Option<StepTarget> {
        if self.reading
            || self.focus.is_some()
            || self.typing.is_some()
            || self.live.is_some()
            || self.menu.is_some()
            || self.sure.is_some()
            || self.pad.is_some()
            || self.aid.holding()
            || self.aid.lifting()
            || self.aid.plot_open()
        {
            return None;
        }
        // A finger already pressing this very step may still begin the
        // gesture: claiming it below lifts that press, so its release
        // settles the gesture instead of tapping the tip. Any other
        // press — a button, a card, consent's Send — guards the gesture.
        let pressed_live = match self.pressed {
            None => None,
            Some((_, Hit::LiveStep(q, l) | Hit::LiveTipCard(q, l) | Hit::LiveTipGhost(q, l), ..)) => Some((q, l)),
            Some(_) => return None,
        };
        let Screen::Note(i) = self.screen else { return None };
        let n = &self.notes[i];
        let cam = self.camera;
        let (wa, wb) = (cam.to_world(a[0], a[1]), cam.to_world(b[0], b[1]));
        if n.live_items().any(|it| matches!(it.body, Body::Graph(_)) && (it.bounds.has(wa[0], wa[1]) || it.bounds.has(wb[0], wb[1]))) {
            return None;
        }
        let margin = 24.0 / cam.zoom.max(0.05);
        let v_margin = 12.0 / cam.zoom.max(0.05);
        let (lo, hi) = (wa[1].min(wb[1]), wa[1].max(wb[1]));
        let mid_y = (wa[1] + wb[1]) / 2.0;
        let open_tip = self
            .live_tip
            .as_ref()
            .filter(|_| self.hint_open.to == 1.0)
            .map(|t| (t.q, t.line));
        let mut best: Option<(f32, StepTarget)> = None;
        for q in n.alive() {
            let frame = n.questions[q].frame;
            if n.questions[q].script.is_some() {
                continue;
            }
            let inside_x = |x: f32| x >= frame.x - margin && x <= frame.right() + margin;
            if !inside_x(wa[0]) || !inside_x(wb[0]) || lo < frame.y - margin {
                continue;
            }
            if n.alive().any(|o| o != q && (n.questions[o].frame.has(wa[0], wa[1]) || n.questions[o].frame.has(wb[0], wb[1]))) {
                continue;
            }
            for (l, line) in n.lines(q).iter().enumerate() {
                if !matches!(line.state, State::Right | State::Wrong | State::DomainOnly) || pressed_live.is_some_and(|p| p != (q, l)) {
                    continue;
                }
                let is_open = open_tip == Some((q, l));
                let band_bottom = line.bottom + v_margin;
                if is_open {
                    if !(lo <= band_bottom && hi > line.bottom) {
                        continue;
                    }
                } else if !(lo < line.bottom + v_margin && hi >= line.bottom - v_margin) {
                    continue;
                }
                let (open, close) = if is_open {
                    match &self.live_tip.as_ref().unwrap().explain {
                        None => (
                            self.step_explain_eligible(i, q, l).then_some(StepArm::OpenExplain),
                            Some(StepArm::CloseTip),
                        ),
                        Some(ExplainUi::Waiting { .. }) => continue,
                        Some(_) => (None, Some(StepArm::CloseExplain)),
                    }
                } else {
                    (Some(StepArm::OpenTip), None)
                };
                if is_open {
                    // The lower finger may rest on the open tip below
                    // the line, even past the box's bottom edge, but
                    // never into another question (checked above).
                    if hi > line.bottom + 340.0 {
                        continue;
                    }
                } else if hi > frame.bottom() + margin {
                    continue;
                }
                let d = (mid_y - line.bottom).abs();
                if best.is_none_or(|(bd, _)| d < bd) {
                    best = Some((d, StepTarget { q, line: l, anchor: line.bottom, open, close }));
                }
            }
        }
        best.map(|(_, st)| st)
    }

    /// A third finger came down: an undecided gesture is handed back to
    /// zoom with everything it held back; a claimed one is let go and
    /// its remaining fingers are consumed to their lift, since the page
    /// was already shown opening and cannot be handed back.
    fn pinch_overflow(&mut self) {
        let Some(pr) = self.pinch else { return };
        if pr.claimed {
            self.pinch = Some(PinchRoom { claimed: false, drained: true, extra: 0.0, ..pr });
            self.pressed = None;
            self.held = None;
            self.dirty = true;
        } else if !pr.drained {
            self.pinch = None;
            self.pinch_replay(&pr);
        }
    }

    /// Hands a held-back gesture to zoom in one step: the zoom and pan
    /// its fingers have made so far, anchored where they are now.
    fn pinch_replay(&mut self, pr: &PinchRoom) {
        self.touches.tapped = true;
        let pts: Vec<[f32; 2]> = pr
            .ids
            .iter()
            .filter_map(|id| self.touches.down.iter().find(|d| d.0 == *id).map(|d| [d.2, d.3]))
            .collect();
        if pts.len() != 2 {
            return;
        }
        let mid = [(pts[0][0] + pts[1][0]) / 2.0, (pts[0][1] + pts[1][1]) / 2.0];
        let dist = (pts[0][0] - pts[1][0]).hypot(pts[0][1] - pts[1][1]).max(20.0);
        let by = dist / pr.start_dist.max(20.0);
        self.zoom(mid[0], mid[1], by);
        self.scroll(mid[0], mid[1], mid[0] - pr.start_mid[0], mid[1] - pr.start_mid[1]);
    }

    fn touch_move(&mut self, p: &Pointer) {
        let now = self.now;
        let zoom = self.camera.zoom;
        let t = &mut self.touches;
        let Some(i) = t.down.iter().position(|d| d.0 == p.id) else { return };
        let was = t.down[i];
        t.down[i] = (p.id, p.kind, p.x, p.y);
        let (dx, dy) = (p.x - was.2, p.y - was.3);
        t.moved += dx.hypot(dy);
        if t.moved < 8.0 {
            return;
        }
        match t.down.len() {
            1 => {
                let dt = (now - t.last).max(0.004) as f32;
                t.speed = [t.speed[0] * 0.6 + dx / dt * 0.4, t.speed[1] * 0.6 + dy / dt * 0.4];
                t.last = now;
                self.scroll(p.x, p.y, dx, dy);
            }
            2 => {
                let o = t.down[1 - i];
                let span_x = (t.down[0].2 - t.down[1].2).abs();
                let span_y = (t.down[0].3 - t.down[1].3).abs();
                let pinch = self.pinch.filter(|pr| pr.ids.contains(&p.id) && pr.ids.contains(&o.0));
                // The touches are not used past here.
                match pinch {
                    Some(mut pr) if pr.claimed => {
                        if now > pr.last_time {
                            let instant = (span_y - pr.last_span_y) / (now - pr.last_time).max(0.004) as f32;
                            pr.velocity = pr.velocity * 0.6 + instant * 0.4;
                            pr.last_span_y = span_y;
                            pr.last_time = now;
                        }
                        if pr.kind == PinchKind::Room {
                            pr.extra = ((span_y - pr.start_span_y) / zoom.max(0.05)).clamp(0.0, pr.max_extra);
                        } else {
                            pr.extra = span_y - pr.start_span_y;
                        }
                        self.pinch = Some(pr);
                        self.dirty = true;
                    }
                    Some(mut pr) => {
                        let extra = ((span_y - pr.start_span_y) / zoom.max(0.05)).clamp(0.0, pr.max_extra);
                        let decide = match pr.kind {
                            PinchKind::Room => crate::room::pinch_decide(span_x - pr.start_span_x, span_y - pr.start_span_y),
                            PinchKind::Step => crate::room::pinch_decide_two_way(
                                span_x - pr.start_span_x,
                                span_y - pr.start_span_y,
                                pr.step_open.is_some(),
                                pr.step_close.is_some(),
                            ),
                        };
                        match decide {
                            crate::room::Pinch::Claim => {
                                pr.claimed = true;
                                if pr.kind == PinchKind::Room {
                                    pr.extra = extra;
                                } else {
                                    pr.extra = span_y - pr.start_span_y;
                                }
                                pr.last_span_y = span_y;
                                pr.last_time = now;
                                pr.velocity = 0.0;
                                // Claiming lifts a press on this very step,
                                // so the release settles this gesture
                                // instead of tapping the tip.
                                if pr.kind == PinchKind::Step
                                    && self.pressed.is_some_and(|(_, h, ..)| h == Hit::LiveStep(pr.q, pr.line))
                                {
                                    self.pressed = None;
                                }
                                self.pinch = Some(pr);
                                self.dirty = true;
                            }
                            crate::room::Pinch::Reject => {
                                self.pinch = None;
                                self.pinch_replay(&pr);
                            }
                            crate::room::Pinch::Undecided if now - pr.since > crate::room::PINCH_TIMEOUT => {
                                self.pinch = None;
                                self.pinch_replay(&pr);
                            }
                            crate::room::Pinch::Undecided => {}
                        }
                    }
                    None => {
                        let d = |a: (i32, Kind, f32, f32)| (a.2 - o.2).hypot(a.3 - o.3).max(20.0);
                        let by = d((p.id, p.kind, p.x, p.y)) / d(was);
                        let mid = [(p.x + o.2) / 2.0, (p.y + o.3) / 2.0];
                        self.zoom(mid[0], mid[1], by);
                        self.scroll(mid[0], mid[1], dx / 2.0, dy / 2.0);
                    }
                }
            }
            _ => {}
        }
    }

    fn touch_up(&mut self, p: &Pointer) {
        let now = self.now;
        let settling = self.pinch.and_then(|pr| {
            let [a, b] = self.touches.down.as_slice() else { return None };
            if !pr.claimed || !pr.ids.contains(&p.id) || !pr.ids.contains(&a.0) || !pr.ids.contains(&b.0) {
                return None;
            }
            let other_y = if a.0 == p.id { b.3 } else { a.3 };
            Some((pr, (p.y - other_y).abs() - pr.start_span_y))
        });
        let (most, moved, start, last, done, empty, speed) = {
            let t = &mut self.touches;
            let Some(i) = t.down.iter().position(|d| d.0 == p.id) else { return };
            t.down.remove(i);
            (t.most, t.moved, t.start, t.last, t.tapped, t.down.is_empty(), t.speed)
        };
        if let Some((pr, span_change)) = settling {
            // The release settles the gesture: a room opening that earns
            // its keep opens as one undo step, the rest fold shut
            // untouched; a step gesture moves its tip one level. The
            // other finger, if still down, is spent.
            match pr.kind {
                PinchKind::Room => {
                    if crate::room::pinch_settles_open(pr.extra, pr.travel, pr.velocity) {
                        self.add_room(pr.q, pr.extra);
                    }
                }
                PinchKind::Step => {
                    let arm = if span_change > 0.0 { pr.step_open } else { pr.step_close };
                    if let Some(arm) = arm.filter(|_| crate::room::pinch_settles_step(span_change, pr.velocity)) {
                        self.apply_step_arm(pr.q, pr.line, arm);
                    }
                }
            }
            self.dirty = true;
        }
        if let Some(pr) = self.pinch {
            // A lift ends the original pair even before it has decided
            // what to do. It cannot become an undo tap or accept a new partner.
            self.pinch = (!empty).then_some(PinchRoom { claimed: false, drained: true, extra: 0.0, ..pr });
            return;
        }
        if !empty {
            return;
        }
        let tap = moved < 16.0 && now - start < 0.35;
        match most {
            2 if tap && !done => self.undo(),
            3 if tap && !done => self.redo(),
            1 if tap => {
                self.selection = None;
                self.dirty = true;
                if done || self.reading {
                    return;
                }
                let [x, y] = self.camera.to_world(p.x, p.y);
                if self.typing.is_none() && self.tick_at(x, y) {
                    return;
                }
                if self.tool != Tool::Lasso && self.open_plot_at(x, y) {
                    return;
                }
                match self.tool {
                    Tool::Words => self.words_at(x, y),
                    Tool::Lasso => self.lasso(&[[x, y]]),
                    _ => {}
                }
            }
            1 if now - last < 0.06 => self.fling = Some((speed, now)),
            _ => {}
        }
    }

    fn fit(&self) -> f32 {
        ((self.w - 2.0 * MARGIN) / PAGE_W).max(0.1)
    }

    fn rest(&self) -> Camera {
        Camera { x: MARGIN, y: self.head() + MARGIN, zoom: self.fit() }
    }

    fn clamped_y(&self, y: f32, z: f32) -> f32 {
        let low = self.note().map_or(0.0, |n| n.bottom());
        let top = self.head() + MARGIN;
        y.clamp((self.h - self.foot() - 42.0 - low * z).min(top), top)
    }

    fn clamp(&mut self) {
        if !self.camera.zoom.is_finite() || self.camera.zoom < 0.1 {
            self.camera.zoom = self.fit();
        }
        let z = self.camera.zoom;
        let wide = PAGE_W * z;
        self.camera.x = if wide + 2.0 * MARGIN <= self.w + 1.0 {
            (self.w - wide) / 2.0
        } else {
            self.camera.x.clamp(self.w - wide - MARGIN, MARGIN)
        };
        self.camera.y = self.clamped_y(self.camera.y, z);
    }

    /// Fits the view to the room there is now, framing a question zoomed to
    /// again.
    fn settle_view(&mut self) {
        match self.focus {
            Some(q) => self.look_at(Some(q)),
            None => self.clamp(),
        }
    }

    /// A view on its way somewhere is there at once.
    fn end_travel(&mut self) {
        if let Some((_, to, _)) = self.travel.take() {
            self.camera = to;
        }
    }

    pub(crate) fn go_page(&mut self, p: usize) {
        self.live_ribbon = None;
        let still = self.shelf.prefs.still;
        let z = if still { self.camera.zoom } else { self.fit() };
        let mut to = self.rest();
        if still {
            let wide = PAGE_W * z;
            to.zoom = z;
            to.x = if wide + 2.0 * MARGIN <= self.w + 1.0 { (self.w - wide) / 2.0 } else { self.camera.x };
        }
        to.y = self.head() + MARGIN - p as f32 * STRIDE * z;
        self.focus = None;
        self.focus_fade.go(0.0, self.now, 0.2);
        self.travel = Some((self.camera, to, self.now));
    }

    /// Zoom to one question, or back to the page.
    pub fn look_at(&mut self, q: Option<usize>) {
        let was = self.focus;
        self.focus = q;
        let still = self.shelf.prefs.still;
        let Some(n) = self.note() else { return };
        let to = match q.or(was) {
            Some(k) if q.is_some() && k < n.questions.len() => {
                let f = n.questions[k].frame;
                // The stepper and the tools sit below it.
                let (head, foot) = (self.head(), self.foot() + 76.0);
                let (w, h) = ((self.w - 112.0).max(1.0), (self.h - head - foot - 32.0).max(1.0));
                let zoom = if still {
                    self.camera.zoom
                } else {
                    (w / f.w.max(1.0)).min(h / f.h.max(1.0)).min(self.fit() * 2.2).max(0.1)
                };
                Camera {
                    x: (self.w - f.w * zoom) / 2.0 - f.x * zoom,
                    y: head + (self.h - head - foot - f.h * zoom) / 2.0 - f.y * zoom,
                    zoom,
                }
            }
            Some(k) => {
                let mut r = self.rest();
                if still {
                    r.zoom = self.camera.zoom;
                    let wide = PAGE_W * r.zoom;
                    r.x = if wide + 2.0 * MARGIN <= self.w + 1.0 { (self.w - wide) / 2.0 } else { self.camera.x };
                }
                let y = n.questions.get(k).map_or(0.0, |q| q.frame.y);
                Camera { y: (r.y - (y - 44.0).max(0.0) * r.zoom), ..r }
            }
            None => {
                let mut r = self.rest();
                if still {
                    r.zoom = self.camera.zoom;
                    let wide = PAGE_W * r.zoom;
                    r.x = if wide + 2.0 * MARGIN <= self.w + 1.0 { (self.w - wide) / 2.0 } else { self.camera.x };
                    r.y = self.camera.y;
                }
                r
            }
        };
        self.travel = Some((self.camera, to, self.now));
        self.fling = None;
        self.faded = q.or(self.faded);
        self.focus_fade.go(q.is_some() as u8 as f32, self.now, 0.3);
        self.ink_stale = true;
        self.dirty = true;
    }

    pub(crate) fn gap(&self) -> Gap {
        let (Some((q, l)), Some(n)) = (self.hint, self.note()) else { return Gap::default() };
        Gap::open(n, q, l, HINT * self.hint_open.now(self.now))
    }

    // ---- the checking demo ----

    pub fn replay(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let i = if demo::untouched(&self.notes[i]) { i } else { self.sample() };
        demo::reset(&mut self.notes[i]);
        self.touch(i);
        self.open(i);
        self.player = Some(Player { steps: demo::replay().into_iter(), at: self.now, writing: None });
    }

    fn play(&mut self) {
        let now = self.now;
        let Some(mut p) = self.player.take() else { return };
        if let Some((s, start, len)) = &p.writing {
            let k = ((now - start) / len).clamp(0.0, 1.0);
            let points = s.points();
            let shown = ((points.len() as f64 * k) as usize).max(1);
            self.live_ribbon = None;
            self.live = Some((-1, Live::replay(points[..shown].to_vec())));
            self.chrome.go(0.0, now, 0.16);
            if k >= 1.0 {
                let (s, ..) = p.writing.take().unwrap();
                self.live = None;
                self.live_ribbon = None;
                self.chrome_at = Some(now + CHROME_BACK);
                if let Some(n) = self.note_mut() {
                    n.add(s);
                }
                self.ink_changed();
                p.at = now;
            }
        } else {
            self.live = None;
            self.live_ribbon = None;
        }
        while p.writing.is_none() && now >= p.at {
            match p.steps.next() {
                None => return,
                Some(Step::Wait(s)) => p.at = now + s,
                Some(Step::OpenHint(q, l)) => self.open_hint(q, l),
                Some(Step::EraseWrong(q)) => {
                    if let Some(n) = self.note_mut() {
                        let wrong = |s: &Item| s.alive && s.question == Some(q) && s.reading.is_some_and(|r| r.wrong);
                        let ids: Vec<usize> = (0..n.items().len()).filter(|&i| wrong(&n.items()[i])).collect();
                        let items = n.items_mut();
                        ids.iter().for_each(|&i| items[i].alive = false);
                        n.record(Undo::Flip(ids));
                    }
                    self.ink_changed();
                }
                Some(Step::Write(s)) => {
                    let long: f32 = s.points().windows(2).map(|p| (p[0].x - p[1].x).hypot(p[0].y - p[1].y)).sum();
                    self.chrome_at = None;
                    p.writing = Some((s, now, (long as f64 / 260.0).max(0.08)));
                }
            }
        }
        self.player = Some(p);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{Note, Question};
    use std::path::PathBuf;

    fn folder(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("smartnotes-app-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn warm_live(app: &mut App, n: usize) -> f64 {
        if app.live.is_some() {
            app.end();
        }
        let mut t = app.now.max(1.0) + 0.1;
        let mut p = Pointer { id: 1, kind: Kind::Pen, phase: Phase::Down, x: 600.0, y: 400.0, pressure: 0.5, time: t };
        app.pointer(&p);
        for i in 1..n {
            t += 0.005;
            p.time = t;
            p.phase = Phase::Move;
            p.x = 100.0 + (i % 500) as f32 * 2.0;
            p.y = 300.0 + (i / 500) as f32 * 16.0;
            app.pointer(&p);
        }
        app.frame(t + 0.001);
        t
    }

    #[test]
    fn a_reader_verdict_starts_the_solved_animation() {
        use crate::check::LineState;
        use crate::read::Job;
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        let mut item = crate::model::Item::ink(
            vec![
                crate::model::Point { x: 300.0, y: 300.0, r: 2.0 },
                crate::model::Point { x: 420.0, y: 300.0, r: 2.0 },
            ],
            Nib::Ball,
            INK,
        );
        item.question = Some(0);
        app.notes[i].questions.push(crate::model::Question {
            frame: crate::draw::rect(0.0, 0.0, PAGE_W, crate::model::PAGE_H),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        app.notes[i].items_mut().push(item);
        assert_eq!(app.notes[i].lines(0).len(), 1);
        let job = Job {
            note: app.notes[i].id,
            question: 0,
            top: 0.0,
            bottom: 0.0,
            left: 0.0,
            right: 0.0,
            fingerprint: 0,
            stamp: crate::read::stamp(&app.notes[i], 0),
        };
        assert!(!app.solved.contains_key(&0));
        assert!(app.apply_read(&job, vec![LineState::Proven]));
        assert!(app.solved.contains_key(&0), "a solved question starts its closing animation");
    }

    #[test]
    fn a_non_finite_zoom_factor_is_ignored() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        app.frame(0.0);
        let before = app.camera;
        app.zoom(600.0, 400.0, f32::NAN);
        app.zoom(600.0, 400.0, f32::INFINITY);
        assert_eq!(app.camera, before);
    }

    #[test]
    fn a_live_stroke_reuses_its_prefix_and_forgets_it_on_reset() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        app.frame(0.0);

        let t = warm_live(&mut app, 300);
        let p = Pointer { id: 1, kind: Kind::Pen, phase: Phase::Move, x: 500.0, y: 420.0, pressure: 0.5, time: t + 0.005 };
        app.pointer(&p);
        app.frame(t + 0.006);
        let cache = app.live_ribbon.as_ref().expect("a live ring is cached");
        assert!(cache.built <= 2, "the last redraw built {} segments", cache.built);
        assert_eq!(cache.layer, app.scene.live.shapes.len(), "the cached layer is the layer drawn");

        // Every reset event drops the cache. A transform is covered by the
        // key: the next draw must rebuild the whole known prefix.
        app.zoom(600.0, 400.0, 1.1);
        assert!(app.live_ribbon.is_none(), "zoom kept a stale cache");
        warm_live(&mut app, 80);
        app.resize(1200.0, 800.0, 2.0);
        assert!(app.live_ribbon.is_none(), "resize kept a stale cache");
        let _ = warm_live(&mut app, 80);
        let nib = app.shelf.kit.nib as usize;
        app.shelf.kit.sizes[nib] = (app.shelf.kit.sizes[nib] + 1) % 5;
        app.shelf_changed();
        assert!(app.live_ribbon.is_none(), "a pen change kept a stale cache");
        let _ = warm_live(&mut app, 80);
        app.undo();
        assert!(app.live_ribbon.is_none(), "undo kept a stale cache");
        let _ = warm_live(&mut app, 80);
        app.redo();
        assert!(app.live_ribbon.is_none(), "redo kept a stale cache");
        let _ = warm_live(&mut app, 80);
        app.open(0);
        assert!(app.live_ribbon.is_none(), "a note change kept a stale cache");
        let _ = warm_live(&mut app, 80);
        app.go_page(1);
        assert!(app.live_ribbon.is_none(), "a page change kept a stale cache");
        let _ = warm_live(&mut app, 80);
        let stale = app.live_ribbon.take();
        app.end();
        app.live_ribbon = stale;
        let down = Pointer { id: 2, kind: Kind::Pen, phase: Phase::Down, x: 300.0, y: 300.0, pressure: 0.5, time: app.now + 0.1 };
        app.pointer(&down);
        assert!(app.live_ribbon.is_none(), "stroke start kept a stale cache");
        app.end();
        let _ = warm_live(&mut app, 80);
        app.end();
        assert!(app.live_ribbon.is_none(), "end kept a stale cache");
        let _ = warm_live(&mut app, 80);
        app.cancel();
        assert!(app.live_ribbon.is_none(), "cancel kept a stale cache");

        let t = warm_live(&mut app, 80);
        app.camera.x += 10.0;
        app.frame(t + 0.002);
        let cache = app.live_ribbon.as_ref().expect("the transformed stroke is cached");
        assert_eq!(cache.built, cache.points - 1, "a transform reused a stale prefix");
    }

    #[test]
    fn typeset_cache_is_bounded() {
        let dir = folder("cache-bound");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let mut note = Note::blank(91, "cache test", crate::theme::INK);
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        note.line_texts
            .insert(0, (0..MAX_TYPESET + 40).map(|n| format!("x+{n}")).collect());
        app.notes.push(note);
        let i = app.notes.len() - 1;
        let mut held = None;
        for l in 0..MAX_TYPESET + 40 {
            let lay = app.typeset_line(i, 0, l);
            assert!(lay.is_some(), "line {l} lays out");
            if l == MAX_TYPESET - 1 {
                held = lay;
            }
        }
        assert!(
            app.typeset_cache.len() <= MAX_TYPESET,
            "cache grew to {} entries",
            app.typeset_cache.len()
        );
        // Eviction is one old entry at a time: a recent layout is still
        // the very same cached Rc, not a re-layout after a full clear.
        let again = app.typeset_line(i, 0, MAX_TYPESET - 1);
        assert!(
            std::rc::Rc::ptr_eq(held.as_ref().unwrap(), again.as_ref().unwrap()),
            "a recent entry survives past the bound"
        );
        // A layout evicted past the bound still resolves.
        assert!(app.typeset_line(i, 0, 0).is_some());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_note_change_keeps_the_grouped_rows() {
        let dir = folder("rename-rows");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let mut note = Note::blank(92, "rows", crate::theme::INK);
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None, auto: false });
        let mut ink = crate::model::Item::ink(
            vec![crate::model::Point { x: 30.0, y: 40.0, r: 1.5 }, crate::model::Point { x: 80.0, y: 45.0, r: 1.5 }],
            crate::model::Nib::Ball,
            crate::theme::INK,
        );
        ink.question = Some(0);
        note.items_mut().push(ink);
        app.notes.push(note);
        let i = app.notes.len() - 1;
        app.open(i);
        let warm = app.notes[i].rows(0);
        let rev = app.notes[i].rev();
        app.touch(i);
        assert_eq!(app.notes[i].rev(), rev, "a note change is not an ink edit");
        assert!(std::sync::Arc::ptr_eq(&warm, &app.notes[i].rows(0)), "the grouped rows stay warm");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// A wrong derivative or antiderivative shows the checker's own
    /// correction, leaving the left side as written.
    #[test]
    fn a_wrong_claim_shows_its_proved_correction() {
        let app = App::new(1200.0, 750.0, 2.0);
        let wrong = |text: &str| match crate::math::check_step(text, text) {
            crate::math::Step::Wrong { counterexample } => LineState::Wrong { counterexample },
            _ => panic!("{text} is proved wrong"),
        };
        for (line, fixed) in [
            ("d/dx (2^x) = 2^x", "d/dx (2^x) = 2^x*ln(2)"),
            ("int_0^1 x^2 dx = 1/2", "int_0^1 x^2 dx = 1/3"),
            ("d/dx (e^(2x)) = e^(2x)", "d/dx (e^(2x)) = 2e^(2x)"),
            ("d/dx (sin(2x)) = cos(2x)", "d/dx (sin(2x)) = 2cos(2x)"),
            ("d/dx (x^2 sin(x)) = 2x cos(x)", "d/dx (x^2 sin(x)) = 2x sin(x) + x^2 cos(x)"),
            ("int x dx = x^2 + C", "int x dx = x^2/2 + C"),
        ] {
            let (_, answer) = app.state_message(&wrong(line), None, Some(line));
            assert_eq!(answer.as_deref(), Some(fixed), "{line}");
            assert!(!answer.unwrap().contains("= +"), "no correction starts with a leading plus");
        }
        // Nothing whole is known or can be rebuilt here: no answer.
        let line = "int sin(x) dx = cos(x)";
        let (_, answer) = app.state_message(&wrong(line), None, Some(line));
        assert_eq!(answer, None, "{line}");
    }

    #[test]
    fn a_dead_export_channel_clears_pending() {
        let dir = folder("export-dead");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let (tx, rx) = std::sync::mpsc::channel();
        drop(tx);
        app.export_rx = Some(rx);
        app.exports_pending = 2;
        app.drain_exports();
        assert_eq!(app.exports_pending, 0, "a vanished worker must not strand the count");
        assert!(app.export_rx.is_none(), "the dead channel is dropped");
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Two buttons can share one `Hit` (Add page in the panel and at the
    /// page end). Tapping both before the next layout must run both.
    #[test]
    fn a_dropped_term_gives_a_caret_span() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        app.notes[i].questions.push(Question {
            frame: crate::draw::rect(20.0, 20.0, 600.0, 400.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        let q = app.notes[i].questions.len() - 1;
        let (prev, cur) = ("x^2 + 3x + 2 = 0", "x^2 + 2 = 0");
        let states = crate::check::check(&[prev, cur]).lines;
        assert!(matches!(states.get(1), Some(LineState::Wrong { .. })));
        app.notes[i].line_texts.insert(q, vec![prev.to_string(), cur.to_string()]);
        assert!(app.notes[i].set_line_states(q, states));
        let fb = app.live_feedback(i, q, 1);
        let c = crate::insight::correction(prev, cur).expect("dropped term correction");
        assert!(c.sure && c.wrong.is_empty());
        let at = cur[..c.wrong.start].chars().count();
        assert_eq!(fb.wrong_text.as_deref(), Some(cur));
        assert_eq!(fb.wrong_span, Some((at, at)), "a missing term leaves an empty span for the caret");
    }

    #[test]
    fn a_tie_gives_no_wrong_span() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        app.notes[i].questions.push(Question {
            frame: crate::draw::rect(20.0, 20.0, 600.0, 400.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        let q = app.notes[i].questions.len() - 1;
        let (prev, cur) = ("2x=3+4", "2x=5+4");
        let states = crate::check::check(&[prev, cur]).lines;
        assert!(matches!(states.get(1), Some(LineState::Wrong { .. })));
        let repairs = crate::hint::repairs(prev, cur).expect("repairs for the tie");
        assert!(!repairs.unique, "the tie has two equally good repairs");
        app.notes[i].line_texts.insert(q, vec![prev.to_string(), cur.to_string()]);
        assert!(app.notes[i].set_line_states(q, states));
        let fb = app.live_feedback(i, q, 1);
        assert!(fb.answer.is_some(), "a best repair is still offered");
        assert!(fb.wrong_span.is_none(), "a tie never marks one term as the slip");
    }

    #[test]
    fn two_buttons_with_one_hit_both_act() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        app.hits.clear();
        app.hit(crate::draw::rect(10.0, 10.0, 100.0, 40.0), Hit::AddPage);
        app.hit(crate::draw::rect(200.0, 10.0, 100.0, 40.0), Hit::AddPage);
        let pages = app.note().unwrap().pages.len();
        let mut t = app.now + 0.1;
        for (x, y) in [(60.0, 30.0), (250.0, 30.0)] {
            for phase in [Phase::Down, Phase::Up] {
                t += 0.008;
                app.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x, y, pressure: 0.5, time: t });
            }
        }
        assert_eq!(app.note().unwrap().pages.len(), pages + 2, "each Add page button acts once");
    }

    /// The dot cue counts the proved steps left, and says nothing when a
    /// line is not proved or the answer is already written.
    #[test]
    fn the_steps_cue_counts_down_as_lines_are_proved() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let Screen::Note(i) = app.screen else { panic!("a note is open") };
        app.notes[i].questions.push(Question {
            frame: crate::draw::rect(20.0, 20.0, 600.0, 400.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        let q = app.notes[i].questions.len() - 1;
        let texts = |t: &[&str]| t.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise]));
        // Settle the page first, then the cue must add no wake of its own.
        let mut t = app.now;
        for _ in 0..600 {
            if app.wake().is_none() {
                break;
            }
            t += 1.0 / 60.0;
            app.frame(t);
        }
        assert_eq!(app.steps_left(q), Some(2), "isolate, then divide");
        assert_eq!(app.wake(), None, "a settled cue schedules no wake");

        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14", "2x = 8"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise, LineState::Proven]));
        assert_eq!(app.steps_left(q), Some(1), "one step left");

        // A valid continuation the checker has not proved is not planned
        // over; a stale cache or a missing state guard would say Some(1).
        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14", "2x = 8"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise, LineState::Unsupported(crate::math::StepError::NoContext)]));
        assert_eq!(app.steps_left(q), None, "no cue over an unproved line");

        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14", "2x = 8"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise, LineState::Proven]));
        assert_eq!(app.steps_left(q), Some(1), "proved again, planned again");

        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14", "2x = 8", "x = 4"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise, LineState::Proven, LineState::Proven]));
        assert_eq!(app.steps_left(q), None, "the answer is written");

        // A different but valid method replans, and writes no verdict.
        app.notes[i].line_texts.insert(q, texts(&["2x + 6 = 14", "x + 3 = 7"]));
        assert!(app.notes[i].set_line_states(q, vec![LineState::Premise, LineState::Proven]));
        let before = app.notes[i].line_states().get(&q).cloned();
        assert_eq!(app.steps_left(q), Some(1), "divide first, one step left");
        assert_eq!(app.notes[i].line_states().get(&q).cloned(), before, "the cue writes no verdict");
    }

    /// A tap, then a hold on the same button before the next layout: the
    /// tap is spent, but the hold is a new gesture and still opens its menu.
    #[test]
    fn a_hold_right_after_a_tap_still_opens_its_menu() {
        fn press(app: &mut App, t: &mut f64, phase: Phase) {
            *t += 0.008;
            app.pointer(&Pointer { id: 1, kind: Kind::Pen, phase, x: 150.0, y: 120.0, pressure: 0.5, time: *t });
        }
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        app.hits.clear();
        app.hit(crate::draw::rect(100.0, 100.0, 120.0, 40.0), Hit::GoPage(1));
        let mut t = app.now + 0.1;
        press(&mut app, &mut t, Phase::Down);
        press(&mut app, &mut t, Phase::Up);
        press(&mut app, &mut t, Phase::Down);
        app.frame(t + 0.6);
        assert_eq!(app.menu, Some(Menu::Page(1)), "the hold opens the page menu");
    }

    /// Narrow-window regression test (#292): every menu, palette, tool strip,
    /// stepper, header, selection bar, and lock pad must keep all hit boxes
    /// inside the viewport without overflowing off screen.
    #[test]
    fn narrow_windows_keep_all_menus_and_controls_in_bounds() {
        use crate::model::{Clip, Point};
        for (w, h) in [(280.0f32, 440.0f32), (260.0, 340.0), (320.0, 480.0)] {
            let mut app = App::new(w, h, 2.0);
            app.new_note();
            let Screen::Note(i) = app.screen else { panic!("note open") };
            app.notes[i].questions.push(Question {
                frame: crate::draw::rect(40.0, 40.0, 400.0, 300.0),
                alive: true,
                script: None,
                completed: false,
                formatted: false,
                premise: None,
                division: None,
                auto: false,
            });
            app.notes[i].clips.push(Clip { id: 1, seconds: 12 });
            app.notes[i].items_mut().push(Item::ink(
                vec![Point { x: 100.0, y: 100.0, r: 2.0 }, Point { x: 200.0, y: 120.0, r: 2.0 }],
                Nib::Ball,
                INK,
            ));
            let mut t = 1.0;
            app.frame(t);

            let check_hits = |app: &App, ctx: &str| {
                for (area, hit) in &app.hits {
                    if matches!(
                        hit,
                        Hit::Dismiss
                            | Hit::AddPage
                            | Hit::Question(_)
                            | Hit::LiveStep(..)
                            | Hit::Line(..)
                            | Hit::PrintLine(..)
                    ) {
                        continue;
                    }
                    match area {
                        Area::Box(r) => {
                            assert!(
                                r.x >= -0.5 && r.right() <= w + 0.5 && r.y >= -0.5 && r.bottom() <= h + 0.5,
                                "{ctx} on {w}x{h}: {hit:?} box {r:?} overflows viewport"
                            );
                        }
                        Area::Hex(pts) => {
                            for p in pts {
                                assert!(
                                    p[0] >= -0.5 && p[0] <= w + 0.5 && p[1] >= -0.5 && p[1] <= h + 0.5,
                                    "{ctx} on {w}x{h}: {hit:?} hex point {p:?} overflows viewport"
                                );
                            }
                        }
                    }
                }
            };

            for tool in [Tool::Pen, Tool::Marker, Tool::Eraser, Tool::Lasso, Tool::Words, Tool::Shape] {
                app.tool = tool;
                app.menu = None;
                app.focus = None;
                app.selection = None;
                t += 0.5;
                app.frame(t);
                check_hits(&app, &format!("tool {tool:?}"));
            }
            for menu in [
                Menu::Pen,
                Menu::Marker,
                Menu::Eraser,
                Menu::Lasso,
                Menu::Shape,
                Menu::Words,
                Menu::Style,
                Menu::Recolor,
                Menu::Colors,
                Menu::Clips,
                Menu::More,
                Menu::Insert,
                Menu::Info(i),
            ] {
                app.menu = Some(menu);
                app.pop.go(1.0, t, 0.12);
                t += 0.5;
                app.frame(t);
                check_hits(&app, &format!("menu {menu:?}"));
            }
            // Focused question stepper at narrow width.
            app.menu = None;
            app.focus = Some(0);
            t += 0.5;
            app.frame(t);
            check_hits(&app, "stepper");

            // Selection action bar at narrow width.
            app.focus = None;
            app.selection = Some(crate::tools::Selection {
                ids: vec![0],
                bounds: crate::draw::rect(100.0, 100.0, 100.0, 20.0),
            });
            t += 0.5;
            app.frame(t);
            check_hits(&app, "selection");

            // PIN lock pad at narrow width.
            app.selection = None;
            app.ask_pin(crate::lock::Goal::Set);
            t += 0.5;
            app.frame(t);
            check_hits(&app, "lock pad");
        }
    }

    #[test]
    fn glyph_atlas_spill_and_focus_fade_settle_properly() {
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.new_note();
        let mut t = 0.0;
        for _ in 0..120 {
            t += 1.0 / 60.0;
            app.frame(t);
        }
        let rev_before = app.scene.ink_rev;
        app.scene.text.spilled = true;
        app.dirty = true;
        t += 1.0 / 60.0;
        app.frame(t);
        assert!(app.scene.ink_rev > rev_before, "glyph atlas spill must force scene.ink rebuild");

        // Focus fade must execute its final settling frame so ink_faded reaches exact target.
        let Screen::Note(i) = app.screen else { panic!("note open") };
        app.notes[i].questions.push(Question {
            frame: crate::draw::rect(40.0, 40.0, 500.0, 300.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        app.focus = Some(0);
        app.focus_fade.go(1.0, t, 0.2);
        app.dirty = true;
        // Jump straight past animation duration in a single frame.
        t += 1.0;
        app.frame(t);
        assert!((app.ink_faded - 1.0).abs() < 1e-5, "ink_faded reached final target: {}", app.ink_faded);
    }

    #[test]
    fn kit_sanitizes_marker_nib_and_clamps_sizes_and_destroy_prunes_state() {
        use crate::model::{Point, PAGE_GAP, PAGE_H};
        let mut app = App::new(1200.0, 750.0, 2.0);
        app.shelf.kit.nib = Nib::Marker;
        app.shelf.kit.tidy();
        assert_eq!(app.shelf.kit.nib, Nib::Ball);

        app.new_note();
        app.tap(Hit::Nib(Nib::Marker));
        assert_eq!(app.shelf.kit.nib, Nib::Ball, "Hit::Nib(Marker) must be ignored");
        app.tap(Hit::Size(9));
        assert_eq!(app.shelf.kit.sizes[app.shelf.kit.nib as usize % 4], 9);
        app.shelf.prefs.pens.push(crate::settings::Saved { nib: Nib::Marker, size: 99, color: INK });
        let idx = (app.shelf.prefs.pens.len() - 1) as u8;
        app.tap(Hit::UsePen(idx));
        assert_eq!(app.shelf.kit.nib, Nib::Ball, "UsePen sanitizes Nib::Marker");
        assert!((app.shelf.kit.sizes[Nib::Ball as usize] as usize) < SIZES.len(), "UsePen clamps size");

        // Two-finger step pinch recognizes DomainOnly.
        let Screen::Note(i) = app.screen else { panic!("note open") };
        app.notes[i].questions.push(Question {
            frame: crate::draw::rect(40.0, 40.0, 500.0, 300.0),
            alive: true,
            script: None,
            completed: false,
            formatted: false,
            premise: None,
            division: None,
            auto: false,
        });
        let domain_claim = "tan(x) * cot(x) = 1";
        let checked = crate::check::check(&[domain_claim]).lines;
        assert!(
            matches!(checked.first(), Some(LineState::TrigDomainOnly { .. })),
            "expected DomainOnly verdict, got {checked:?}"
        );
        app.notes[i].line_texts.insert(0, vec![domain_claim.into()]);
        app.notes[i].set_line_states(0, checked);
        app.notes[i].items_mut().push(Item::ink(
            vec![Point { x: 100.0, y: 120.0, r: 2.0 }, Point { x: 300.0, y: 120.0, r: 2.0 }],
            Nib::Ball,
            INK,
        ));
        app.notes[i].items_mut()[0].question = Some(0);
        let pa = app.camera.to_screen(crate::draw::rect(200.0, 110.0, 1.0, 1.0));
        let pb = app.camera.to_screen(crate::draw::rect(200.0, 145.0, 1.0, 1.0));
        assert!(
            app.step_pinch_target([pa.x, pa.y], [pb.x, pb.y]).is_some(),
            "DomainOnly lines must be pinchable"
        );

        // add_drawn_ink caps pages at MAX_PAGES and rejects non-finite coordinates.
        let mut cap_note = Note::blank(503, "cap", INK);
        cap_note.add_drawn_ink(Item::ink(vec![Point { x: 10.0, y: f32::NAN, r: 2.0 }], Nib::Ball, INK), [10.0, 0.0]);
        assert_eq!(cap_note.pages.len(), 1);
        let far_y = 1050.0 * (PAGE_H + PAGE_GAP);
        cap_note.add_drawn_ink(Item::ink(vec![Point { x: 10.0, y: far_y, r: 2.0 }], Nib::Ball, INK), [10.0, far_y]);
        assert!(cap_note.pages.len() <= 1001, "pages capped cleanly, got {}", cap_note.pages.len());

        // Destroying a note prunes self.names.
        let doomed_id = app.notes[i].id;
        app.names.borrow_mut().insert(doomed_id, ("cached".into(), std::sync::Arc::from("cached")));
        app.leave();
        assert!(app.premise_pick.is_none() && app.pressed.is_none() && app.held.is_none());
        app.destroy(i);
        assert!(!app.names.borrow().contains_key(&doomed_id), "destroy prunes cached names");
    }

    #[test]
    fn graph_zoom_rejects_invalid_scale_and_shifted_wave_autoscales() {
        let b = crate::draw::rect(0.0, 0.0, 400.0, 300.0);
        // Entirely negative small-amplitude wave (low < 0, high == 0): must zoom y-axis
        // (tall < 0.5) instead of skipping autoscale when high == 0.
        let mut g = crate::model::Graph::of("y = 0.2*sin(x) - 0.5", INK, b).expect("valid wave graph");
        assert!(g.tall.is_finite() && g.tall < 0.5, "negative-only wave autoscales y-axis: tall={}", g.tall);
        let before = (g.half, g.tall);
        g.zoom(b, [200.0, 150.0], 0.0);
        g.zoom(b, [200.0, 150.0], -2.0);
        g.zoom(b, [200.0, 150.0], f32::NAN);
        g.zoom(b, [200.0, 150.0], f32::INFINITY);
        assert_eq!((g.half, g.tall), before, "non-positive/non-finite graph zoom is ignored");
    }
}

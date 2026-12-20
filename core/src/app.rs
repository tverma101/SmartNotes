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
use crate::unfold::Work;
use crate::words;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, VecDeque};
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
const HOLD: f64 = 0.5;
/// Said of a question with no answer yet, when its working is known.
const UNANSWERED: &str = "Not answered yet. Spread on it for the steps, or drag it down for the answer.";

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
    /// One of `App::tags`.
    Tag(usize),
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
    /// What can be done with one question.
    Question(usize),
    Ai,
    /// What the new note button can make.
    New,
}

/// Something worth asking about first.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Sure {
    EmptyTrash,
    Destroy(usize),
    DropFolder(usize),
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
    pub level: u8,
    pub hint_text: Option<String>,
    pub located: Option<crate::insight::Located>,
    /// The checker's exact words for the line, behind a located hint.
    pub witness: Option<String>,
    /// The proved corrected line, when the checker proves one for this
    /// paragraph, and the line it was proved against.
    pub correction: Option<std::rc::Rc<crate::insight::Correction>>,
    /// The line a pull brings out where there is no correction to show:
    /// the line it should have been, or the answer the working leads to.
    pub goal: Option<std::rc::Rc<crate::insight::Correction>>,
    pub before: Option<String>,
    pub explain: Option<ExplainUi>,
    pub item: usize,
    pub para: usize,
    pub source: String,
    pub message: String,
    pub answer: Option<String>,
    pub previous: Option<String>,
    pub evidence: Option<Counterexample>,
    pub domain: Option<Box<TrigEvidence>>,
    /// The text the card was made for, when nothing is wrong with its line.
    pub plain: Option<String>,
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

/// A read-only explanation of one live handwritten line.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct LiveTip {
    pub q: usize,
    /// The automatic question's key when the tip is on loose handwriting.
    pub auto: Option<u64>,
    pub line: usize,
    pub level: u8,
    pub hint_text: Option<String>,
    /// The characters that slipped, when the one change is proved.
    pub located: Option<crate::insight::Located>,
    /// The corrected line, when the checker proves one.
    pub correction: Option<std::rc::Rc<crate::insight::Correction>>,
    /// The line a pull brings out where there is no correction to show:
    /// the line it should have been, or the answer the working leads to.
    pub goal: Option<std::rc::Rc<crate::insight::Correction>>,
    pub bottom: f32,
    pub x: f32,
    pub w: f32,
    pub message: String,
    pub answer: Option<String>,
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
        preview: String,
        fingerprint: u64,
    },
    Waiting { fingerprint: u64 },
    Done(String),
    Failed(ExplainerError),
}

/// A call in flight, bound to its note, line and provider settings so a late
/// reply after any of them changed is dropped, never shown.
pub(crate) struct ExplainFlight {
    id: u64,
    note: Id,
    q: usize,
    auto: Option<u64>,
    line: usize,
    fingerprint: u64,
    word: Option<(usize, usize)>,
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
    /// Show question `.0` typeset instead of ink, or the ink again.
    Format(usize),
    /// Export question `.0` as a clean typeset PDF.
    CleanCopy(usize),
    /// Open more working space under this question.
    QuestionRoom(usize),
    Line(usize, usize),
    /// A live handwritten line: `.0` is the question, `.1` its row.
    LiveStep(usize, usize),
    /// A live handwritten line on loose handwriting grouped without a
    /// box: `.0` is the automatic question's key, `.1` its row.
    LiveStepAuto(u64, usize),
    /// Fix the reading under the open live card.
    LiveFix,
    /// Keep the typed line as that line's statement.
    ReadingDone,
    /// Let the typed line go without changing anything.
    ReadingCancel,
    /// A reader alternative offered above the typed line.
    ReadingChip(usize),
    /// Check the one loose line the selection is.
    CheckLine,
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
    WordExplainSend,
    WordExplainCancel,
    /// Offer the online explanation for the open typed hint.
    WordExplainOnline,
    /// Consent refused: nothing is sent.
    ExplainCancel,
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
    /// Only the page, and one small pill of tools.
    Full,
    /// Bring the tray up in full screen.
    Tools,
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
    /// The question to move to, or back to the whole page. An open panel
    /// follows; a closed one stays closed.
    Focus(Option<usize>),
    /// Show question `.0`'s answer and hint beside the page.
    QuestionPanel(usize),
    /// Close the question panel. Focus on its question stays.
    QuestionPanelClose,
    /// Reveal the corrected step in the panel, past the hint.
    QuestionPanelShow,
}

#[derive(Clone, Copy)]
enum Area {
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
    /// Give the app the whole screen, or put the window's bars back.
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
    /// Typing what one handwritten line says. The words stay in the
    /// typing session until Done keeps them as that line's statement.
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
    /// What it did was put down the text box being typed in.
    wrote: bool,
    /// A finger came down on the open question panel: its drags and
    /// its release belong to the panel, never to the page.
    panel: bool,
    down: Vec<(i32, Kind, f32, f32)>,
    most: usize,
    moved: f32,
    start: f64,
    speed: [f32; 2],
    last: f64,
}

/// How a stroke's ink is tinted on screen: the standing error colour
/// for a proved wrong term, or the help colour while help is open.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum TintKind {
    Wrong,
    Help,
}

/// A caret in the gap where a missing wrong term belongs: its rect in
/// the note, and the line it belongs to (boxed question or loose key).
pub(crate) type InkCaret = (Rect, Option<usize>, Option<u64>, usize);

/// One line's worked-out stroke match, tinted strokes included.
pub(crate) struct LineTint {
    pub(crate) strokes: Vec<usize>,
    pub(crate) caret: Option<Rect>,
}

pub(crate) type TintKey = (Id, u32, String);

/// One finished stroke's tessellation, reused while its ink and colour hold.
pub(crate) struct CachedInk {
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
/// Corrections already worked out, by the line before and the wrong line.
type Corrections = std::cell::RefCell<std::collections::HashMap<(String, String), Option<std::rc::Rc<crate::insight::Correction>>>>;
/// Rows already worked out, by the page's lines, the line they go under and
/// what the checker said of the page.
type Unfolds = std::cell::RefCell<std::collections::HashMap<(String, usize, String), std::rc::Rc<Vec<crate::unfold::Row>>>>;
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
    /// Steps unfolding under a line, following the fingers.
    Unfold,
    Word,
    /// A spread over an unread loose line: on release, type it.
    Type,
}

/// One level move of a checked step's tip, taken when the gesture that
/// claimed it settles on release. Opening reaches the local tip first,
/// then its answer level, then the online consent card; closing backs
/// out one level at a time.
#[derive(Clone, Copy, PartialEq)]
enum StepArm {
    OpenTip,
    OpenAnswer,
    OpenExplain,
    CloseExplain,
    CloseAnswer,
    CloseTip,
    /// Spread over an unread loose line: type it on release.
    TypeLine,
}

/// One checked step two fingers landed astride, with the level each
/// direction would move to and the world y the fingers straddle.
#[derive(Clone, Copy)]
struct StepTarget {
    kind: PinchKind,
    work: Work,
    /// Whether steps can unfold here, or already have.
    steps: bool,
    item: usize,
    q: usize,
    auto: Option<u64>,
    line: usize,
    anchor: f32,
    open: Option<StepArm>,
    close: Option<StepArm>,
    /// The line's ink key, for `PinchKind::Type`.
    fix_key: u64,
}

/// Where one line of work is for two fingers: its bottom edge, the top and
/// bottom of the line under it, how far each way counts, and whether its tip is open.
struct Spot {
    bottom: f32,
    next: Option<[f32; 2]>,
    left: f32,
    right: f32,
    floor: f32,
    tip: bool,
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
    work: Work,
    /// Whether steps can unfold here, or already have.
    steps: bool,
    /// How many rows were showing when the fingers came down, and how many
    /// there are.
    base: f32,
    all: usize,
    /// The step row for `PinchKind::Step`; unused for `PinchKind::Room`.
    line: usize,
    /// The automatic question's key for a step on loose handwriting.
    auto: Option<u64>,
    /// The level a spread reaches, for `PinchKind::Step`.
    step_open: Option<StepArm>,
    /// The level a closing reaches, for `PinchKind::Step`.
    step_close: Option<StepArm>,
    q: usize,
    /// The text box for `PinchKind::Word`; `q` carries it too.
    item: usize,
    /// The line's ink key, for `PinchKind::Type`.
    fix_key: u64,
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

pub struct App {
    pub w: f32,
    pub h: f32,
    pub screen: Screen,
    pub notes: Vec<Note>,
    pub shelf: Shelf,
    pub section: Section,
    pub search: String,
    pub tool: Tool,
    /// The long-division layout the Question tool's scaffold drag will
    /// place (CHK-10); a session choice, never stored in a note.
    pub(crate) div_kind: crate::math::DivKind,
    pub focus: Option<usize>,
    pub reading: bool,
    /// Only the page shows, with one small pill of tools.
    pub full: bool,
    /// The whole tray is up in full screen, until the next stroke.
    pub(crate) tools_out: bool,
    /// The strip at the bottom of a full window the system still takes taps in.
    pub(crate) shut: f32,
    pub panel: bool,
    pub can: Can,
    /// Which page of the settings, and how far down it.
    pub topic: Topic,
    pub(crate) topic_y: f32,
    pub progress: crate::progress::History,
    pub(crate) progress_dirty: bool,
    pub(crate) progress_attempts: std::collections::HashSet<u64>,
    pub(crate) progress_help: std::collections::HashSet<u64>,
    pub(crate) progress_y: f32,
    pub(crate) progress_tall: f32,
    pub(crate) topic_tall: f32,
    /// The note settings were opened from.
    pub(crate) came: Option<usize>,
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
    /// A shell attached a new surface or window, which starts with its own
    /// idea of dark, awake and full screen, so all three are said again.
    retell: bool,
    /// The colour being mixed.
    pub(crate) hsv: [f32; 3],
    dropper: bool,
    /// Drained by the shell after every frame.
    pub asks: Vec<Ask>,
    pub scene: Scene,
    /// The library's drawer, and how far out it is.
    pub(crate) drawer: bool,
    pub(crate) drawn: Ease,
    /// How far the screen has come into view.
    enter: Ease,
    /// How far an opening menu has dropped, and which one it is.
    pub(crate) pop: Ease,
    popped: Option<Menu>,
    /// How far the library's blocks have risen.
    pub(crate) rise: Ease,
    pub(crate) picked: Option<Vec<usize>>,
    pub(crate) menu: Option<Menu>,
    /// Where menus open: the last tap.
    pub menu_at: [f32; 2],
    pub(crate) typing: Option<Typing>,
    pub(crate) toast: Option<(String, f64)>,
    /// The photo being taken of a worksheet page.
    scanning: Option<Scan>,
    /// PDF requests the shell is fetching, bound to their destination.
    imports: Vec<Import>,
    /// Each export gets its own file so overlapping saves cannot mix notes.
    exports: u64,
    hits: Vec<(Area, Hit)>,
    pub(crate) now: f64,
    pub(crate) camera: Camera,
    pub(crate) scroll_y: f32,
    pub(crate) panel_y: f32,
    /// How tall the library's list and the page panel are.
    pub(crate) tall: f32,
    pub(crate) panel_tall: f32,
    travel: Option<(Camera, Camera, f64)>,
    pub(crate) chrome: Ease,
    pub(crate) chrome_at: Option<f64>,
    pub(crate) dock: Dock,
    pub(crate) aid: Aid,
    pub(crate) focus_fade: Ease,
    pub(crate) faded: Option<usize>,
    pub(crate) hint: Option<(usize, usize)>,
    /// A checker-backed hint on a typed paragraph.
    pub(crate) word_hint: Option<WordHint>,
    /// The read-only explanation shown for a live handwritten line.
    pub(crate) live_tip: Option<LiveTip>,
    /// The handwritten line being typed over, while one is.
    pub(crate) reading_target: Option<crate::reading::ReadingTarget>,
    pub(crate) unfolded: Option<crate::unfold::Unfolded>,
    /// What the last touches on lines were, and the line being dragged.
    pub(crate) pulls: crate::pull::Pulls,
    /// The steps a trackpad pinch is moving, and whether the pinch under way
    /// has been given to steps or to zoom yet.
    pub(crate) trackpad: Option<crate::unfold::Pad>,
    pub(crate) pad_decided: bool,
    /// What unfolds under each line, by page text, line and verdicts.
    pub(crate) unfolds: Unfolds,
    /// Last pen or hover moment, for the lines-as-I-write tidy pause.
    pub(crate) last_activity: f64,
    /// The note and question last written in, for that same tidy.
    pub(crate) write_seen: Option<(Id, usize)>,
    /// What the last idle tidy looked at: the note, its revision and how
    /// many of the question's lines had answers. The same again is not
    /// looked at twice.
    tidy_seen: Option<(Id, u32, usize)>,
    /// (before, after) point fingerprints of lines auto-tidied here.
    pub(crate) tidy_done: Vec<(u64, u64)>,
    /// Before-fingerprints whose tidy the writer undid: leave alone
    /// until the line's points change again.
    pub(crate) tidy_suppressed: std::collections::HashSet<u64>,
    /// A printed row the writer tapped, awaiting "use as premise": the
    /// question and the row's index in its page's text layer.
    pub(crate) premise_pick: Option<(usize, usize)>,
    /// The note, question, box and page picture that last had no way to
    /// open more room, so the same page isn't searched on every stroke.
    pub(crate) no_room: Option<(Id, usize, Rect, Option<Id>)>,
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
    /// The open question panel: which question, whether its answer was
    /// revealed past the hint, its scroll, and which side it docks on.
    pub(crate) qpanel: Option<crate::question_panel::QPanel>,
    /// The panel's slide in and out.
    pub(crate) qpanel_open: Ease,
    /// The settled panel rect and its visible height, from the last draw,
    /// so the stepper and touch scrolling can stay out of its way.
    pub(crate) qpanel_rect: Rect,
    pub(crate) qpanel_max: f32,
    pub(crate) qpanel_tall: f32,
    /// When each question was solved, for its closing animation.
    pub(crate) solved: HashMap<usize, f64>,
    pub(crate) live: Option<(i32, Live)>,
    pub(crate) selection: Option<Selection>,
    pub(crate) clipboard: Vec<Item>,
    /// Where to paste, in page units.
    pub(crate) paste_at: [f32; 2],
    pub(crate) recording: Option<(Id, f64)>,
    /// Which recording is playing, and since when.
    pub(crate) playing: Option<(usize, f64)>,
    pub(crate) minis: HashMap<(Id, usize), Mini>,
    /// Bytes the page-copy cache retains; bounded in `mini_ink`.
    pub(crate) minis_bytes: usize,
    /// Finished strokes' shapes by (note, item), rebuilt only on a miss.
    pub(crate) ink_cache: HashMap<(Id, usize), CachedInk>,
    /// Bytes the ink cache retains; bounded in `draw_ink`, not just entries.
    pub(crate) ink_cache_bytes: usize,
    /// Note and the exact grown view rect the scene ink was built for.
    /// The layers hold that view's strokes in item order, so a camera
    /// move that changes the view rebuilds them from the tessellation
    /// cache instead of trusting a bounding box of past views.
    pub(crate) ink_view: Option<(Id, Rect)>,
    /// The strokes the built ink shows tinted, and how.
    pub(crate) ink_tinted: std::collections::HashMap<usize, TintKind>,
    /// The gap carets drawn with the built ink.
    pub(crate) ink_carets: Vec<InkCaret>,
    /// Stroke matches already worked out, by note revision and a
    /// fingerprint of the line, so an idle frame never proves one again.
    pub(crate) tint_cache: std::cell::RefCell<std::collections::HashMap<TintKey, std::rc::Rc<LineTint>>>,
    /// Each note's name, lowered, kept per name. `Sort::Name` orders by
    /// it, and a library of 2000 notes must not lower every name again on
    /// every frame.
    names: std::cell::RefCell<std::collections::HashMap<Id, (String, std::sync::Arc<str>)>>,
    pub(crate) pressed: Option<(i32, Hit, f32, f32)>,
    /// Path of a press inside an unjudged line, kept until it is clear
    /// whether the press is a tap or the start of a stroke.
    pressed_path: Vec<[f32; 2]>,
    held: Option<(i32, f32, f32, f64)>,
    touches: Touches,
    pinch: Option<PinchRoom>,
    fling: Option<([f32; 2], f64)>,
    pub(crate) last_pen: f64,
    player: Option<Player>,
    store: Option<PathBuf>,
    pub(crate) save_at: Option<f64>,
    shelf_unsaved: bool,
    pub(crate) dirty: bool,
    pub(crate) ink_stale: bool,
    /// Typeset layouts by note, question and line, keyed with the transcript
    /// they were laid out from so a re-read line is laid out again.
    typeset_cache: TypesetCache,
    corrections: Corrections,
    /// Cache keys, least recently used first, so eviction drops one old
    /// entry at a time instead of the whole cache.
    typeset_order: std::collections::VecDeque<(Id, usize, usize)>,
    /// Clean copies being made off the drawing path, and their results.
    exports_pending: usize,
    export_tx: Option<std::sync::mpsc::Sender<ExportDone>>,
    export_rx: Option<std::sync::mpsc::Receiver<ExportDone>>,
    pub(crate) read: crate::read::Scheduler,
    read_cache: crate::reader::Cache,
    reader_queue: VecDeque<crate::read::Job>,
    pub(crate) reader_flight: Option<ReaderFlight>,
    reader_serial: u64,
    /// The open note's derived automatic questions and the revision they
    /// were derived at. Derived, never saved; recomputed when ink settles.
    pub(crate) auto_now: Option<(crate::model::Id, u32, Vec<crate::auto::AutoSpec>)>,
    /// Online explaining: provider address, model and whether a key is
    /// stored. The key itself lives only in the shell's secure store.
    pub(crate) explainer: ExplainerSettings,
    /// The writer took the saved key off and the shell has not answered yet.
    pub(crate) explainer_removing: bool,
    /// Bumped whenever the provider settings change, retiring stale replies.
    pub(crate) explainer_gen: u64,
    pub(crate) explain_flight: Option<ExplainFlight>,
    pub(crate) explain_request: Option<ExplainerRequest>,
    pub(crate) explain_serial: u64,
    pub(crate) explain_cache: explainer::Cache,
}

/// A clean copy made on a side thread, reported back to the next frame.
enum ExportDone {
    Ready(PathBuf, String),
    Nothing,
    Failed,
}

/// One batch handed to a shell transport, with the one notation its reader
/// declared when it was taken. Every reply row is translated with it.
pub(crate) struct ReaderFlight {
    id: u64,
    job: Option<crate::read::Job>,
    missing: Vec<bool>,
    format: crate::reader::TextFormat,
    premise: Option<String>,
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

/// Wrong line `l` and the line its checking started from: the last checked
/// line before it.
fn wrong_after<'a>(states: Option<&Vec<LineState>>, texts: Option<&'a Vec<String>>, l: usize) -> Option<(&'a str, &'a str)> {
    let (states, texts) = (states?, texts?);
    if !matches!(states.get(l)?, LineState::Wrong { .. }) {
        return None;
    }
    let line = texts.get(l)?;
    // A derivative claim stands on its own; a step needs the one before
    // it. A claim the checker judged wrong on its own (an integral, a
    // limit, a value) has no line before it either: its correction is
    // proved against the empty previous line.
    let before = states[..l].iter().rposition(|s| matches!(s, LineState::Premise | LineState::Proven | LineState::Recovered)).and_then(|k| texts.get(k));
    Some((before.map(String::as_str).unwrap_or_else(|| if crate::math::is_derivative(line) { line.as_str() } else { "" }), line))
}

/// The checker's evidence under a typeset answer: its words, without
/// the reading it was read as and without any sentence that already
/// states the corrected line the maths now shows.
pub(crate) fn quiet_words(message: &str, correction_line: &str, answer: Option<&str>) -> String {
    let mut s = message.trim().to_string();
    if let Some(i) = s.rfind(". Read as ") {
        s.truncate(i + 1);
    }
    let drop_sentence = |s: &mut String, needle: &str| {
        if needle.is_empty() {
            return;
        }
        if let Some(at) = s.find(needle) {
            let start = s[..at].rfind(". ").map(|p| p + 2).unwrap_or(0);
            let end = s[at + needle.len()..].find('.').map(|p| at + needle.len() + p + 1).unwrap_or(s.len());
            let rest = format!("{}{}", &s[..start], &s[end..]);
            *s = rest.split_whitespace().collect::<Vec<_>>().join(" ");
        }
    };
    if let Some(a) = answer {
        drop_sentence(&mut s, &format!("Try {a}."));
    }
    drop_sentence(&mut s, &format!("Try {}.", correction_line.trim()));
    drop_sentence(&mut s, correction_line.trim());
    let s = s.split_whitespace().collect::<Vec<_>>().join(" ");
    if s.is_empty() { message.trim().to_string() } else { s }
}

/// Where wrong line `l` slips from the last checked line before it, when
/// the checker proves one single change that repairs it.
fn slip(states: Option<&Vec<LineState>>, texts: Option<&Vec<String>>, l: usize) -> Option<crate::insight::Located> {
    let (before, line) = wrong_after(states, texts, l)?;
    // A claim with no line before it opens at the checker witness, not
    // at a located hint; its correction is still proved (see
    // `line_correction`). A derivative claim passes itself as before.
    if before.is_empty() {
        return None;
    }
    crate::insight::locate(before, line)
}

/// The shape a decided line state carries beside its ink, without
/// colour. Premise and unsupported lines take no mark.
pub(crate) fn state_live_mark(state: &LineState) -> Option<LiveMark> {
    match state {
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
        if note.id != job.note || job.auto.is_some() {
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
            search: String::new(),
            tool: Tool::Pen,
            div_kind: crate::math::DivKind::Bracket,
            focus: None,
            reading: false,
            full: false,
            tools_out: false,
            shut: 0.0,
            panel: false,
            can: Can::default(),
            topic: Topic::Ai,
            topic_y: 0.0,
            progress: crate::progress::History::default(),
            progress_dirty: false,
            progress_attempts: Default::default(),
            progress_help: Default::default(),
            progress_y: 0.0,
            progress_tall: 0.0,
            topic_tall: 0.0,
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
            hsv: [0.6, 0.8, 1.0],
            dropper: false,
            asks: Vec::new(),
            scene,
            drawer: w >= ROOMY,
            drawn: Ease::at((w >= ROOMY) as u8 as f32),
            enter: Ease::at(1.0),
            pop: Ease::at(1.0),
            popped: None,
            rise: Ease::at(1.0),
            picked: None,
            menu: None,
            menu_at: [0.0; 2],
            typing: None,
            toast: None,
            scanning: None,
            imports: Vec::new(),
            exports: 0,
            hits: Vec::new(),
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
            live_tip: None,
            reading_target: None,
            unfolded: None,
            pulls: Default::default(),
            trackpad: None,
            pad_decided: false,
            unfolds: Default::default(),
            last_activity: 0.0,
            write_seen: None,
            tidy_seen: None,
            tidy_done: Vec::new(),
            tidy_suppressed: std::collections::HashSet::new(),
            premise_pick: None,
            no_room: None,
            reader_seen: false,
            reader_note: None,
            reader_download: ReaderDownload::Off,
            reader_was_installed: false,
            hint_open: Ease::at(0.0),
            qpanel: None,
            qpanel_open: Ease::at(0.0),
            qpanel_rect: rect(0.0, 0.0, 0.0, 0.0),
            qpanel_max: 0.0,
            qpanel_tall: 0.0,
            solved: HashMap::new(),
            live: None,
            selection: None,
            clipboard: Vec::new(),
            paste_at: [0.0; 2],
            recording: None,
            playing: None,
            minis: HashMap::new(),
            minis_bytes: 0,
            ink_cache: HashMap::new(),
            ink_cache_bytes: 0,
            ink_view: None,
            ink_tinted: Default::default(),
            ink_carets: Vec::new(),
            tint_cache: Default::default(),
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
            corrections: Default::default(),
            typeset_order: Default::default(),
            exports_pending: 0,
            export_tx: None,
            export_rx: None,
            read: crate::read::Scheduler::new(),
            read_cache: crate::reader::Cache::new(),
            reader_queue: VecDeque::new(),
            reader_flight: None,
            reader_serial: 0,
            auto_now: None,
            explainer: ExplainerSettings::default(),
            explainer_removing: false,
            explainer_gen: 0,
            explain_flight: None,
            explain_request: None,
            explain_serial: 0,
            explain_cache: explainer::Cache::default(),
        }
    }

    /// Opens the notes kept in `dir`, or starts there with the samples.
    pub fn load(w: f32, h: f32, density: f32, dir: &Path) -> Self {
        let mut app = App::blank(w, h, density);
        match store::load(dir) {
            Ok(Some((shelf, notes))) => {
                (app.shelf, app.notes) = (shelf, notes);
                // Opening is the one safe moment to collect orphaned
                // picture files: no undo history survives it, so the
                // saved pages are every reference there is.
                store::collect_orphans(dir, &app.notes);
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
        app.progress = crate::progress::load(dir);
        app.store = Some(dir.into());
        app.scene.assets = Some(dir.into());
        app.sweep();
        app.save();
        app
    }

    pub fn resize(&mut self, w: f32, h: f32, density: f32) {
        if (w >= ROOMY) != (self.w >= ROOMY) {
            self.drawer = w >= ROOMY;
            self.drawn = Ease::at(self.drawer as u8 as f32);
        }
        let was = self.whereabouts();
        (self.w, self.h, self.scene.density) = (w, h, density);
        self.travel = None;
        self.minis.clear();
        self.minis_bytes = 0;
        self.keep_place(was);
        self.dirty = true;
        self.ink_stale = true;
    }

    /// Where the page is, to find again when the room around it changes:
    /// how far down, and how much closer than the whole width.
    fn whereabouts(&self) -> (f32, f32) {
        (self.camera.to_world(0.0, self.head() + MARGIN)[1], self.camera.zoom / self.fit())
    }

    /// Goes back to `whereabouts`, or frames the question in focus again.
    fn keep_place(&mut self, (y, closer): (f32, f32)) {
        if self.focus.is_some() {
            self.look_at(self.focus);
            if let Some((_, to, _)) = self.travel.take() {
                self.camera = to;
            }
            return;
        }
        let zoom = self.fit() * closer;
        self.camera = Camera { x: (self.w - PAGE_W * zoom) / 2.0, y: self.head() + MARGIN - y * zoom, zoom };
        self.clamp();
    }

    /// How much of the bottom of the window takes no taps in full screen.
    pub fn set_shut(&mut self, strip: f32) {
        self.shut = strip.max(0.0);
        self.dirty = true;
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

    /// Gives the page the whole window, or brings the bars back.
    pub(crate) fn set_full(&mut self, on: bool) {
        let was = self.whereabouts();
        (self.full, self.tools_out, self.panel) = (on, false, false);
        self.keep_place(was);
        self.chrome.go(1.0, self.now, 0.2);
        self.ink_stale = true;
        self.dirty = true;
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
        let n = &self.notes[i];
        self.solved = n.alive().filter(|&q| n.solved(q)).map(|q| (q, -10.0)).collect();
        if self.reader_seen {
            self.read.reopen(n, self.now);
        }
        self.camera = self.rest();
    }

    /// Out of the settings, back to wherever they were opened from.
    fn leave_for_home(&mut self) {
        match self.came.take() {
            Some(i) if i < self.notes.len() => self.open(i),
            _ => self.go_home(),
        }
    }

    pub(crate) fn open_settings(&mut self, t: Topic) {
        if self.screen != Screen::Settings {
            let from = if let Screen::Note(i) = self.screen { Some(i) } else { None };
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
        if let Screen::Note(i) = self.screen {
            self.notes[i].forget_verdicts();
        }
        let keep = self.typing_keeps();
        self.stop_typing(keep);
        self.stop_recording();
        self.stop_playing();
        self.focus = None;
        self.focus_fade = Ease::at(0.0);
        self.hint = None;
        self.word_hint = None;
        self.live_tip = None;
        self.hint_open = Ease::at(0.0);
        self.qpanel = None;
        self.qpanel_open = Ease::at(0.0);
        self.qpanel_tall = 0.0;
        self.player = None;
        self.live = None;
        self.selection = None;
        self.fling = None;
        self.travel = None;
        self.menu = None;
        self.sure = None;
        self.pad = None;
        self.dropper = false;
        self.reading = false;
        (self.full, self.tools_out) = (false, false);
        self.panel = false;
        self.panel_y = 0.0;
        self.picked = None;
        self.chrome = Ease::at(1.0);
        self.chrome_at = None;
        self.dock = Dock::new(self.tool);
        self.aid = Aid::default();
        self.touches = Touches::default();
        self.pinch = None;
        self.hits.clear();
        self.ink_cache.clear();
        self.ink_cache_bytes = 0;
        self.ink_view = None;
        self.ink_stale = true;
        self.dirty = true;
        self.invalidate_reader(false);
        self.read.ink_changed(None, self.now);
    }

    pub(crate) fn say(&mut self, s: &str) {
        self.toast = Some((s.into(), self.now + 2.4));
        self.dirty = true;
    }

    // ---- saving ----

    /// Writes whatever changed. Shells call this before they close.
    pub fn save(&mut self) {
        self.save_at = None;
        let Some(dir) = self.store.clone() else { return };
        let mut failed = false;
        for n in self.notes.iter_mut().filter(|n| n.unsaved) {
            n.unsaved = store::save_note(&dir, n).is_err();
            failed |= n.unsaved;
        }
        if self.shelf_unsaved {
            self.shelf_unsaved = store::save_shelf(&dir, &self.shelf).is_err();
            failed |= self.shelf_unsaved;
        }
        if self.progress_dirty {
            self.progress_dirty = crate::progress::save(&dir, &mut self.progress).is_err();
            failed |= self.progress_dirty;
        }
        if failed {
            self.say("Couldn't save. Is the tablet full?");
            self.save_at = Some(self.now + 10.0);
        }
    }

    /// Note `i` changed.
    pub(crate) fn touch(&mut self, i: usize) {
        self.notes[i].unsaved = true;
        self.save_at = Some(self.now + 0.8);
        self.dirty = true;
    }

    pub(crate) fn shelf_changed(&mut self) {
        self.shelf_unsaved = true;
        self.save_at = Some(self.now + 0.8);
        self.dirty = true;
    }

    pub(crate) fn new_id(&mut self) -> Id {
        self.shelf.next += 1;
        self.shelf_changed();
        self.shelf.next
    }

    // ---- time ----

    /// Whether loose handwriting on this note may be grouped and checked:
    /// the setting is on, a line reader is available, and the note is a
    /// plain writable one (never the scripted demo, a locked or trashed
    /// note). It does nothing without a reader.
    fn auto_enabled(&self, note: &Note) -> bool {
        // Loose checking belongs to the reader, but a writer's own
        // statements are checked with no reader at all, so their
        // verdicts stand while any statement is on the note.
        !note.demo
            && !note.locked
            && note.trashed.is_none()
            && ((self.shelf.prefs.auto_check && self.reader_active()) || !note.corrections.is_empty())
    }

    /// The open note's automatic questions as last derived, when the ink
    /// behind them is still the ink on screen.
    pub fn auto_specs(&self) -> Vec<crate::auto::AutoSpec> {
        let Some((id, rev, specs)) = &self.auto_now else { return Vec::new() };
        let Some(note) = self.note() else { return Vec::new() };
        if note.id != *id || note.rev() != *rev {
            return Vec::new();
        }
        specs.clone()
    }

    /// Recomputes the open note's automatic questions once its ink has
    /// settled (never per point or per frame while writing). Verdicts and
    /// live answers whose question's stamp moved are dropped here, and
    /// the scheduler forgets those questions' seen lines so the settled
    /// pause re-reads exactly the changed groups. Writing below leaves
    /// the questions above untouched: their stamps still match.
    fn refresh_auto(&mut self, now: f64) {
        let Screen::Note(i) = self.screen else { return };
        let id = self.notes[i].id;
        if !self.auto_enabled(&self.notes[i]) {
            if self.auto_now.as_ref().is_some_and(|(x, _, _)| *x == id) {
                self.auto_now = None;
                self.read.set_auto_specs(id, Vec::new());
                let note = &mut self.notes[i];
                note.auto_states.clear();
                note.auto_texts.clear();
                note.auto_answers.clear();
                note.auto_stamps.clear();
                self.dirty = true;
            }
            return;
        }
        let rev = self.notes[i].rev();
        if self.auto_now.as_ref().is_some_and(|(x, r, _)| *x == id && *r == rev) {
            return;
        }
        if self.read.due().is_some_and(|due| now < due) {
            return;
        }
        // The first derivation since this note opened reads its ink
        // like boxed ink on open: a question with no stamp stored yet
        // is stale below and its lines are scheduled, never primed as
        // already seen. A stamp left over from an earlier open that
        // still matches keeps its verdicts without a fresh read.
        let specs = crate::auto::find(&self.notes[i]);
        let mut changed: Vec<u64> = Vec::new();
        {
            let note = &mut self.notes[i];
            let stamps: std::collections::HashMap<u64, u64> = specs.iter().map(|s| (s.key, s.stamp)).collect();
            let mut dropped = false;
            let before = note.auto_states.len();
            note.auto_states.retain(|key, _| stamps.get(key) == note.auto_stamps.get(key));
            dropped |= note.auto_states.len() != before;
            let before = note.auto_texts.len();
            note.auto_texts.retain(|key, _| stamps.contains_key(key) && note.auto_stamps.get(key) == stamps.get(key));
            dropped |= note.auto_texts.len() != before;
            let before = note.auto_answers.len();
            note.auto_answers.retain(|key, _| stamps.get(key) == note.auto_stamps.get(key));
            dropped |= note.auto_answers.len() != before;
            for (key, stamp) in &stamps {
                let stored = note.auto_stamps.get(key);
                let stale = stored != Some(stamp);
                if stale {
                    changed.push(*key);
                }
            }
            note.auto_stamps.retain(|key, _| stamps.contains_key(key));
            if dropped {
                self.dirty = true;
            }
        }
        self.auto_now = Some((id, rev, specs.clone()));
        self.read.set_auto_specs(id, specs);
        for key in changed {
            self.read.invalidate_auto(id, key);
        }
    }

    /// Drops automatic verdicts and live answers whose ink just stopped
    /// deriving the spec they were read from (erased, moved, boxed over),
    /// so a stale mark never stands a frame longer than the edit. The
    /// settled recompute in [`App::refresh_auto`] handles the rest.
    fn prune_auto(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let Some((id, _, specs)) = self.auto_now.clone() else { return };
        if self.notes[i].id != id {
            return;
        }
        let mut dropped = false;
        for spec in &specs {
            if !crate::auto::valid(&self.notes[i], spec) {
                let note = &mut self.notes[i];
                dropped |= note.auto_states.remove(&spec.key).is_some();
                note.auto_texts.remove(&spec.key);
                note.auto_answers.remove(&spec.key);
                note.auto_stamps.remove(&spec.key);
            }
        }
        if dropped {
            self.dirty = true;
        }
    }

    /// Advances animations and lays out the next frame.
    pub fn frame(&mut self, now: f64) -> &mut Scene {
        self.now = now;
        self.expire_explain_flight();
        self.refresh_auto(now);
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
        if self.toast.as_ref().is_some_and(|t| now >= t.1) {
            self.toast = None;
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
        self.tend_unfolded();
        if self.qpanel.is_some() && self.qpanel_open.to == 0.0 && !self.qpanel_open.moving(now) {
            self.qpanel = None;
            self.qpanel_tall = 0.0;
        }
        // A box can go away without ink_changed (undo of its frame goes
        // through it, but a direct unframe does not); never show its panel.
        if self.qpanel.as_ref().is_some_and(|p| self.note().is_none_or(|n| n.questions.get(p.q).is_none_or(|q| !q.alive))) {
            self.qpanel = None;
            self.qpanel_open = Ease::at(0.0);
            self.qpanel_tall = 0.0;
        }
        self.auto_tidy_idle();
        self.refresh_word_hint();
        if let Some((from, to, start)) = self.travel {
            let k = ((now - start) / 0.38).clamp(0.0, 1.0) as f32;
            let e = 1.0 - (1.0 - k).powi(3);
            let m = |a: f32, b: f32| a + (b - a) * e;
            self.camera = Camera { x: m(from.x, to.x), y: m(from.y, to.y), zoom: m(from.zoom, to.zoom) };
            if k >= 1.0 {
                self.travel = None;
            }
        }
        if let Some((v, last)) = self.fling {
            let dt = (now - last).clamp(0.0, 0.05) as f32;
            let v = v.map(|v| v * (-4.0 * dt).exp());
            self.slide(v[0] * dt, v[1] * dt);
            self.fling = (v[0].hypot(v[1]) > 12.0).then_some((v, now));
        }
        self.dirty = false;
        let typing = matches!(&self.typing, Some(t) if matches!(t.field, Field::Words(..) | Field::ReadingCorrection));
        self.dock.pick.go(place_of(self.tool) as f32, now, 0.34);
        let back = !typing && self.dock.up.to > 0.5;
        self.dock.up.go(typing as u8 as f32, now, 0.24);
        if back {
            self.settle_page();
        }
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
        let mut due: Vec<crate::read::Job> = Vec::new();
        for job in jobs.iter().filter(|j| j.note == id) {
            if due.iter().any(|j| j.auto == job.auto && j.question == job.question) {
                continue;
            }
            if let Some(key) = job.auto {
                if self.auto_now.as_ref().is_some_and(|(x, _, specs)| *x == id && specs.iter().any(|s| s.key == key && s.stamp == job.stamp && crate::auto::valid(&self.notes[i], s))) {
                    due.push(job.clone());
                }
            } else if self.notes[i].questions.get(job.question).is_some_and(|q| q.alive && q.script.is_none())
                && job.stamp == crate::read::stamp(&self.notes[i], job.question)
            {
                due.push(job.clone());
            }
        }
        let mut read = false;
        for job in due {
            if let Some(key) = job.auto {
                let Some(spec) = self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == id).then(|| specs.iter().find(|s| s.key == key).cloned()).flatten()) else { continue };
                let note = &self.notes[i];
                if !crate::auto::valid(note, &spec) || spec.stamp != job.stamp {
                    continue;
                }
                let outcome = self.read_cache.read_auto_with_text(note, &spec, reader);
                let outcome = self.corrected_outcome(&job, outcome);
                let crate::reader::Outcome { states, texts, answers, alternatives } = outcome;
                if self.apply_read_full(&job, states, texts, answers, alternatives) {
                    read = true;
                }
                continue;
            }
            let q = job.question;
            let note = &self.notes[i];
            let Some(question) = note.questions.get(q) else { continue };
            if !question.alive || question.script.is_some() {
                continue;
            }
            if crate::read::stamp(note, q) != job.stamp {
                continue;
            }
            let outcome = self.read_cache.read_question_with_text(note, q, reader);
            let outcome = self.corrected_outcome(&job, outcome);
            let crate::reader::Outcome { states, texts, answers, alternatives } = outcome;
            if self.apply_read_full(&job, states, texts.clone(), answers.clone(), alternatives) {
                self.record_handwritten(i, q, &texts);
                self.notes[i].line_texts.insert(q, texts);
                self.notes[i].line_answers.insert(q, answers);
                read = true;
            }
        }
        read
    }

    /// Uses a reader's states only if they were made for exactly the ink on
    /// screen now. A late reply for another note or an older derivation is
    /// dropped rather than drawn.
    pub fn apply_read(&mut self, job: &crate::read::Job, states: Vec<LineState>) -> bool {
        self.apply_read_full(job, states, Vec::new(), Vec::new(), Vec::new())
    }

    /// [`App::apply_read`] with the outcome's texts and live answers, for
    /// both boxed and automatic questions. A reply lands only for exactly
    /// the ink it was made for: the boxed stamp, or the automatic spec's
    /// stamp recomputed against the ink now on screen.
    pub(crate) fn apply_read_full(
        &mut self,
        job: &crate::read::Job,
        states: Vec<LineState>,
        texts: Vec<String>,
        answers: Vec<Option<String>>,
        alternatives: Vec<Vec<String>>,
    ) -> bool {
        let Screen::Note(i) = self.screen else { return false };
        if let Some(key) = job.auto {
            let note = &self.notes[i];
            if note.id != job.note || note.demo || note.locked || note.trashed.is_some() {
                return false;
            }
            let Some(spec) = self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == job.note).then(|| specs.iter().find(|s| s.key == key)).flatten()) else { return false };
            if spec.stamp != job.stamp || spec.lines.len() != states.len() || !crate::auto::valid(note, spec) {
                return false;
            }
            let stamp = spec.stamp;
            self.record_loose(i, &states, &texts);
            let note = &mut self.notes[i];
            note.auto_states.insert(key, states);
            note.auto_stamps.insert(key, stamp);
            if alternatives.is_empty() {
                note.auto_alternatives.remove(&key);
            } else {
                note.auto_alternatives.insert(key, alternatives);
            }
            if texts.is_empty() {
                note.auto_texts.remove(&key);
            } else {
                note.auto_texts.insert(key, texts);
            }
            if answers.is_empty() {
                note.auto_answers.remove(&key);
            } else {
                note.auto_answers.insert(key, answers);
            }
            self.live_tip = None;
            self.ink_stale = true;
            self.dirty = true;
            return true;
        }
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
        // As with [`App::apply_read`]: the caller that holds the full
        // outcome stores its texts and answers right after a success
        // here, so a bare states-only apply leaves neither behind.
        self.notes[i].line_texts.remove(&job.question);
        self.notes[i].line_answers.remove(&job.question);
        if alternatives.is_empty() {
            self.notes[i].line_alternatives.remove(&job.question);
        } else {
            self.notes[i].line_alternatives.insert(job.question, alternatives);
        }
        self.notes[i].set_line_states(job.question, states);
        self.live_tip = None;
        self.ink_stale = true;
        self.dirty = true;
        true
    }

    /// Drops waiting reader work whose ink is no longer on screen. A batch
    /// already out keeps its id until its reply lands, so only one batch is
    /// ever outstanding; a dropped job's lines become eligible again, since
    /// the scheduler already marked them seen. Work for ink that is still
    /// exactly as it was stays queued or in flight, so editing one question
    /// never strands or rereads a settled sibling. On navigation the next
    /// open schedules a fresh check.
    pub(crate) fn invalidate_reader(&mut self, retry: bool) {
        if !retry {
            self.reader_queue.clear();
            if let Some(flight) = &mut self.reader_flight {
                flight.job = None;
            }
            return;
        }
        let redo: Vec<crate::read::Job> = {
            let current = self.note();
            let mut redo = Vec::new();
            let consider = |job: &crate::read::Job, redo: &mut Vec<crate::read::Job>| {
                let stale = current.is_none_or(|n| {
                    if let Some(key) = job.auto {
                        n.id != job.note
                            || !self.read.auto_specs(job.note).iter().any(|s| s.key == key && s.stamp == job.stamp && crate::auto::stamp_of(n, s) == job.stamp)
                    } else {
                        n.id != job.note
                            || !n.questions.get(job.question).is_some_and(|q| q.alive && q.script.is_none())
                            || crate::read::stamp(n, job.question) != job.stamp
                    }
                });
                if stale {
                    redo.push(job.clone());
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
        let redo_for = |job: &crate::read::Job| redo.iter().any(|r| r.note == job.note && r.auto == job.auto && r.question == job.question);
        let mut at = 0;
        while at < self.reader_queue.len() {
            let job = &self.reader_queue[at];
            if redo_for(job) {
                let job = self.reader_queue.remove(at).expect("queued job");
                self.read.retry_question(&job);
            } else {
                at += 1;
            }
        }
        if let Some(flight) = &mut self.reader_flight {
            if flight.job.as_ref().is_some_and(redo_for) {
                let job = flight.job.take().expect("the batch in flight");
                self.read.retry_question(&job);
            }
        }
    }

    /// What is wrong with the reader, for the AI page, if anything is.
    pub fn reader_note(&self) -> Option<&str> {
        self.reader_note.as_deref()
    }

    /// The shell's plain words for a reader that isn't working; nothing, or
    /// nothing in them, clears it. Setting the same note again changes
    /// nothing and schedules no wake.
    pub fn set_reader_note(&mut self, note: Option<String>) {
        let note = note.filter(|n| !n.trim().is_empty());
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
    pub fn reader_available(&mut self) {
        self.reader_seen = true;
        if self.reader_download == ReaderDownload::Off {
            self.reader_download = ReaderDownload::Ready;
        }
        // A reader arriving makes loose handwriting checkable; derive its
        // questions again under the same open-prime rule as boxed ink.
        self.auto_now = None;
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
            n.forget_loose();
        }
        self.auto_now = None;
        self.read_cache = crate::reader::Cache::new();
        self.invalidate_reader(false);
        self.live_tip = None;
        self.dirty = true;
    }

    /// Queues the open (or came-from) note for a fresh read, for the
    /// moment a reader becomes ready or is turned back on.
    fn reader_reopen(&mut self) {
        let at = match self.screen {
            Screen::Note(i) => Some(i),
            _ => self.came,
        };
        if let Some(i) = at {
            if i < self.notes.len() {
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
        // On a download-capable shell no batch leaves until an installed
        // bundle says so; due jobs stay queued for the ready moment.
        if self.can.reader_download && !self.reader_active() {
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
                .position(|j| j.note == job.note && j.auto == job.auto && j.question == job.question)
            {
                self.reader_queue.remove(at);
            }
            self.reader_queue.push_back(job);
            while self.reader_queue.len() > 64 {
                self.reader_queue.pop_front();
            }
        }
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
            if let Some(key) = job.auto {
                let Some(spec) = self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == job.note).then(|| specs.iter().find(|s| s.key == key)).flatten()) else { continue };
                if spec.stamp != job.stamp || !crate::auto::valid(note, spec) {
                    self.requeue_reader_job(&job);
                    continue;
                }
                let Some(lines) = crate::reader::auto_inputs(note, spec, 64) else { continue };
                let missing: Vec<bool> = lines.iter().map(|l| l.is_none()).collect();
                self.reader_serial = self.reader_serial.wrapping_add(1);
                let id = self.reader_serial;
                self.reader_flight = Some(ReaderFlight {
                    id,
                    job: Some(job.clone()),
                    missing,
                    format,
                    premise: None,
                });
                return Some(crate::reader::Batch { id, lines, premise: None, scaffold: None, auto: true });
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
            let (lines, scaffold) = match crate::reader::scaffold_batch(note, job.question) {
                Some((cell_inputs, scaffold)) => (cell_inputs, Some(scaffold)),
                None => {
                    let Some(lines) = crate::reader::inputs(note, job.question, 64) else { continue };
                    (lines, None)
                }
            };
            let missing: Vec<bool> = lines.iter().map(|l| l.is_none()).collect();
            self.reader_serial = self.reader_serial.wrapping_add(1);
            let id = self.reader_serial;
            let premise = note.premise_text(job.question).map(str::to_owned);
            self.reader_flight = Some(ReaderFlight {
                id,
                job: Some(job.clone()),
                missing,
                format,
                premise: premise.clone(),
            });
            return Some(crate::reader::Batch { id, lines, premise, scaffold, auto: false });
        }
    }

    /// Hands settled questions to a shell transport, one batch at a time.
    /// A refused batch is retired as unsure so the next one can be taken;
    /// the transport never chooses a verdict, only whether it can accept work.
    pub fn pump_reader(&mut self, sink: &dyn crate::reader::BatchSink) {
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
    /// worker should run [`crate::reader::outcome_from_reads_cached`] there
    /// instead and deliver the outcome with `apply_checked_batch`, so this
    /// thread never waits on the checker.
    pub fn finish_reader_batch(&mut self, id: u64, mut reads: Vec<crate::reader::Read>) -> bool {
        let Some(flight) = self.reader_flight.as_ref().filter(|flight| flight.id == id) else {
            return false;
        };
        let (missing, format, premise) = (
            flight.missing.clone(),
            flight.format,
            flight.premise.clone(),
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
        // question goes through the derivation, with its accepted premise.
        let flight_job = self.reader_flight.as_ref().and_then(|flight| flight.job.clone());
        let scaffold = flight_job
            .as_ref()
            .filter(|job| job.auto.is_none())
            .and_then(|job| self.note().and_then(|note| crate::reader::scaffold_batch(note, job.question)))
            .map(|(_, scaffold)| scaffold);
        if scaffold.is_none() {
            if let Some(job) = &flight_job {
                self.replace_reads(job, &mut reads);
            }
        }
        let outcome = match scaffold {
            Some(scaffold) => crate::reader::scaffold_outcome(&reads, format, &scaffold),
            None if flight_job.as_ref().is_some_and(|job| job.auto.is_some()) => {
                crate::reader::outcome_auto_from_reads_cached(&reads, format, &mut crate::check::CheckCache::new())
            }
            None => crate::reader::outcome_with_premise_cached(
                &reads,
                format,
                &mut crate::check::CheckCache::new(),
                premise.as_deref(),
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
        if self.can.reader_download && !self.reader_active() {
            self.reader_flight = None;
            return false;
        }
        let ReaderFlight { job, .. } = self.reader_flight.take().expect("the batch in flight");
        let Some(job) = job else { return false };
        let outcome = self.corrected_outcome(&job, outcome);
        let crate::reader::Outcome { states, texts, answers, alternatives } = outcome;
        if self.apply_read_full(&job, states, texts.clone(), answers.clone(), alternatives) {
            // A boxed question's texts and answers are stored here, as
            // they were when apply only took states; an automatic
            // question's were stored by the apply itself.
            if job.auto.is_none() {
                if let Screen::Note(i) = self.screen {
                    self.record_handwritten(i, job.question, &texts);
                    self.notes[i].line_texts.insert(job.question, texts);
                    self.notes[i].line_answers.insert(job.question, answers);
                }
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
        if note.id != job.note {
            return;
        }
        if let Some(key) = job.auto {
            if !self.read.auto_specs(job.note).iter().any(|s| s.key == key) {
                return;
            }
        } else if !note.questions.get(job.question).is_some_and(|q| q.alive && q.script.is_none()) {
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
            || self.qpanel_open.moving(t)
            || ((self.hint.is_some() || self.live_tip.is_some() || self.word_hint.is_some()) && self.hint_open.to == 0.0)
            || self.unfolded.as_ref().is_some_and(|u| u.open.moving(t) || u.open.to == 0.0)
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
            self.toast.as_ref().map(|t| t.1),
            self.save_at,
            self.aid.wake(),
            // The clock on a recording ticks, and ink comes back as one plays.
            (self.exports_pending > 0).then_some(t + 0.05),
            self.recording.map(|(_, s)| s + (t - s).floor() + 1.0),
            self.playing.map(|(_, s)| s + ((t - s) * 4.0).floor() / 4.0 + 0.25),
            self.read.due(),
            // A flight the shell never answers ends at its deadline, so the
            // app wakes for it even though nothing moves meanwhile.
            self.explain_flight.as_ref().map(|f| f.deadline),
            // The lines-as-I-write tidy waits out its idle pause, then
            // the app settles again: no deadline once it has run.
            (self.shelf.prefs.tidy_lines && self.live.is_none() && self.write_seen.is_some())
                .then_some(self.last_activity + 5.0)
                .filter(|s| *s > t && s.is_finite()),
        ]
        .into_iter()
        .flatten()
        .reduce(f64::min)
    }

    fn lay_out(&mut self) {
        self.hits.clear();
        let d = self.scene.density;
        self.scene.ui.clear(d, true);
        self.scene.pictures.clear();
        self.scene.ui_pictures.clear();
        match self.screen {
            Screen::Library => self.draw_library(),
            Screen::Settings => self.draw_settings(),
            Screen::Progress => self.draw_progress(),
            Screen::Note(_) => self.draw_note(),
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

    /// The tablet went into dark mode, or came out of it.
    pub fn set_night(&mut self, on: bool) {
        self.night = on;
        self.dirty = true;
    }

    /// Shades whatever is under the finger.
    fn draw_press(&mut self) {
        let Some((_, h, x, y)) = self.pressed else { return };
        // Notes in the grid pop out instead.
        if matches!(h, Hit::Chrome | Hit::Dismiss | Hit::Line(..) | Hit::Hue | Hit::Shade | Hit::Weight) || matches!(h, Hit::Card(_)) && self.shelf.view == View::Grid {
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
        if p.kind != Kind::Finger && p.phase != Phase::Cancel {
            self.last_activity = self.now;
        }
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
        if let Some(id) = self.pulls.held.as_ref().map(|pull| pull.id) {
            match p.phase {
                Phase::Move if p.id == id => return self.pull_to(p),
                Phase::Up if p.id == id => return self.end_pull(p),
                Phase::Down | Phase::Cancel => self.drop_pull(),
                _ => {}
            }
        }
        if self.aid_pointer(p) {
            return;
        }
        match p.phase {
            Phase::Down => {
                self.down(p);
                if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.dock.low = self.under_dock(p.x, p.y);
                }
            }
            Phase::Move => {
                if self.pull_typed(p) {
                    return;
                }
                let far = |x: f32, y: f32, d: f32| (p.x - x).hypot(p.y - y) > d;
                if let Some((_, h @ (Hit::Hue | Hit::Shade | Hit::Weight), ..)) = self.pressed.filter(|h| h.0 == p.id) {
                    return self.slide_on(h, p.x, p.y);
                }
                // A stroke that starts inside a line is writing, not a tap
                // that wandered: while the press could still become either,
                // keep its path, so once it moves like a stroke it can begin
                // where the pointer came down. A tap that stays put still
                // opens the line's feedback.
                let ink = matches!(self.tool, Tool::Pen | Tool::Marker | Tool::Eraser)
                    || (self.tool == Tool::Shape && self.shelf.kit.shape == Shape::Any);
                let on_line = matches!(self.pressed, Some((id, Hit::LiveStep(..) | Hit::LiveStepAuto(..), _, _)) if id == p.id);
                let on_print =
                    matches!(self.pressed, Some((id, Hit::PrintLine(..), _, _)) if id == p.id);
                let write = ink
                    && !self.reading
                    && (p.kind != Kind::Finger || self.shelf.kit.finger)
                    && (on_line || on_print);
                if write {
                    self.pressed_path.push([p.x, p.y]);
                }
                if self.pulls.stirred.is_none() && self.pressed.is_some_and(|(id, _, x, y)| id == p.id && far(x, y, crate::pull::STRAY)) {
                    self.pulls.stirred = Some(self.now);
                }
                if let Some((_, h, x, y)) = self.pressed.filter(|(id, _, x, y)| *id == p.id && far(*x, *y, 18.0)) {
                    if self.begin_pull(h, [x, y], p) {
                        return;
                    }
                    let at = Some((x, y));
                    self.pressed = None;
                    self.dirty = true;
                    if write {
                        if let Some((x, y)) = at {
                            let mut start = *p;
                            start.x = x;
                            start.y = y;
                            self.begin(&start);
                            for [x, y] in std::mem::take(&mut self.pressed_path) {
                                let mut pt = *p;
                                pt.x = x;
                                pt.y = y;
                                pt.phase = Phase::Move;
                                self.extend(&pt);
                            }
                        }
                    }
                }
                if self.held.is_some_and(|(id, x, y, _)| id == p.id && far(x, y, 10.0)) {
                    self.held = None;
                }
                if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.dock.low |= self.under_dock(p.x, p.y);
                    self.extend(p);
                } else if self.pressed.is_none_or(|h| h.0 != p.id) {
                    self.touch_move(p);
                }
            }
            Phase::Up => {
                self.held = None;
                if let Some((_, h, at)) = self.pulls.typed.take().filter(|(id, ..)| *id == p.id) {
                    self.pulls.tapped = Some((h, self.now, at));
                }
                if finger && self.pinch.is_some() {
                    self.pressed = None;
                    self.touch_up(p);
                } else if let Some((_, h, ..)) = self.pressed.filter(|h| h.0 == p.id) {
                    self.pressed = None;
                    if finger && self.touches.most > 1 && matches!(h, Hit::ExplainSend | Hit::ExplainCancel | Hit::WordExplainSend | Hit::WordExplainCancel | Hit::WordExplainOnline) {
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
                    if self.tap_writes(h, p) {
                        self.begin(p);
                        self.extend(p);
                        return self.end();
                    }
                    self.tap(h);
                    self.pulls.tapped = Some((h, self.now, [p.x, p.y]));
                } else if self.live.as_ref().is_some_and(|l| l.0 == p.id) {
                    self.extend(p);
                    // Don't come back over what's being written.
                    if self.chrome.to == 0.0 {
                        self.dock.tuck.go(self.dock.low as u8 as f32, self.now, 0.22);
                    }
                    self.end();
                } else {
                    self.touch_up(p);
                }
            }
            Phase::Cancel => {
                self.dirty = true;
                self.drop_plot();
                self.pressed = None;
                self.held = None;
                self.drop_unfolding();
                self.touches = Touches::default();
                self.pinch = None;
                self.cancel();
            }
        }
        if !finger {
            self.last_pen = self.now;
        }
    }

    fn down(&mut self, p: &Pointer) {
        let finger = p.kind == Kind::Finger;
        // A palm resting beside the pen is not a gesture.
        if finger && (self.live.as_ref().is_some_and(|l| l.0 >= 0) && !self.shelf.kit.finger || self.now - self.last_pen < 0.35) {
            return;
        }
        self.player = None;
        self.fling = None;
        self.pressed_path.clear();
        self.pulls.typed = None;
        self.dirty = true;
        let hit = self.hits.iter().rev().find(|(a, _)| a.has(p.x, p.y)).map(|(_, h)| *h);
        if let Some(h) = hit {
            self.menu_at = [p.x, p.y];
            self.pressed = Some((p.id, h, p.x, p.y));
            (self.pulls.pressed, self.pulls.stirred) = (self.now, None);
            if matches!(h, Hit::Hue | Hit::Shade | Hit::Weight) {
                return self.slide_on(h, p.x, p.y);
            }
            if matches!(h, Hit::Card(_) | Hit::Section(Section::Folder(_)) | Hit::GoPage(_)) {
                self.held = Some((p.id, p.x, p.y, self.now));
            }
            // Dragging a card or a page scrolls the list it's in.
            if finger || self.note().is_none() {
                self.touch_down(p);
            }
            return;
        }
        if self.menu.take().is_some() && self.note().is_none() {
            return;
        }
        let wrote = matches!(&self.typing, Some(t) if matches!(t.field, Field::Words(..)));
        let keep = self.typing_keeps();
        self.stop_typing(keep);
        if self.note().is_none() {
            return self.touch_down(p);
        }
        if std::mem::take(&mut self.dropper) {
            return self.drop_at(p);
        }
        if self.aid_down(p) {
            return;
        }
        if let Some(h) = self.typed_row_at(p) {
            self.pulls.typed = Some((p.id, h, [p.x, p.y]));
            (self.pulls.pressed, self.pulls.stirred) = (self.now, None);
        }
        // The tap that puts a text box down doesn't start another.
        if wrote && self.tool == Tool::Words {
            if finger {
                self.touch_down(p);
                (self.touches.tapped, self.touches.wrote) = (true, true);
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
            if self.touches.down.is_empty() && !self.aid.lifting() && self.pulls.typed.is_none() {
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
        if self.pad.is_some() {
            return self.tap_pad(h);
        }
        if self.sure.take().is_some() && h == Hit::Dismiss {
            return;
        }
        let setting = matches!(
            h,
            Hit::Nib(_) | Hit::Size(_) | Hit::Color(_) | Hit::Marker(_) | Hit::MarkerSize(_) | Hit::Straight(_) | Hit::Rub(_) | Hit::RubSize(_) | Hit::LassoBox(_) | Hit::Words(_) | Hit::Bold | Hit::Shape(_) | Hit::Template(_) | Hit::Tint(_) | Hit::Clip(_) | Hit::DropClip(_) | Hit::Chrome | Hit::Finger
                | Hit::RubMarker | Hit::Set(_) | Hit::Style(_) | Hit::Ink(_) | Hit::UsePen(_) | Hit::SavePen | Hit::FolderColor(..)
        );
        let menu = if setting { self.menu } else { self.menu.take() };
        if matches!(&self.typing, Some(t) if matches!(t.field, Field::ReadingCorrection)) && !matches!(h, Hit::ReadingDone | Hit::ReadingCancel | Hit::ReadingChip(_)) {
            // Tapping away from a typed-over line lets it go.
            self.stop_typing(false);
        } else if !matches!(h, Hit::Chrome | Hit::Save | Hit::Dismiss | Hit::Words(_) | Hit::Bold | Hit::Color(_) | Hit::Style(_) | Hit::Ink(_) | Hit::ReadingDone | Hit::ReadingCancel | Hit::ReadingChip(_)) {
            self.stop_typing(true);
        }
        self.tap_library(h);
        self.tap_settings(h);
        self.tap_progress(h);
        self.tap_note(h, menu);
    }

    fn tap_library(&mut self, h: Hit) {
        match h {
            Hit::Drawer => self.slide_drawer(!self.drawer),
            Hit::Section(s) => {
                if self.w < ROOMY {
                    self.slide_drawer(false);
                }
                (self.section, self.scroll_y, self.picked) = (s, 0.0, None);
            }
            Hit::NewFolder => self.type_into(Field::NewFolder(None), String::new()),
            Hit::SubFolder(i) => self.type_into(Field::NewFolder(Some(self.shelf.folders[i].id)), String::new()),
            Hit::FolderColor(i, c) => {
                self.shelf.folders[i].color = BLOCKS[c as usize % BLOCKS.len()];
                self.shelf_changed();
            }
            Hit::RenameFolder(i) => self.type_into(Field::FolderName(i), self.shelf.folders[i].name.clone()),
            Hit::DropFolder(i) => {
                let f = self.shelf.folders.remove(i);
                self.shelf.folders.iter_mut().filter(|o| o.parent == Some(f.id)).for_each(|o| o.parent = f.parent);
                for k in 0..self.notes.len() {
                    if self.notes[k].folder == Some(f.id) {
                        self.notes[k].folder = None;
                        self.touch(k);
                    }
                }
                self.section = Section::All;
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
            Hit::Card(i) => match &mut self.picked {
                Some(p) => match p.iter().position(|&k| k == i) {
                    Some(at) => {
                        p.remove(at);
                    }
                    None => p.push(i),
                },
                None if self.section == Section::Trash => self.menu = Some(Menu::Note(i)),
                None => self.visit(i),
            },
            Hit::SelectNone => self.picked = Some(Vec::new()),
            Hit::PickAll => self.picked = Some(self.shown()),
            Hit::Tags(i) => {
                let t: Vec<String> = self.notes[i].tags.iter().map(|t| format!("#{t}")).collect();
                self.type_into(Field::Tags(i), t.join(" "));
            }
            Hit::LockNote(i) => self.lock_note(i),
            Hit::ImportPdf => self.import_pdf(),
            Hit::Sure(s) => self.sure = Some(s),
            Hit::New if self.can.pdfs || self.can.camera => self.menu = Some(Menu::New),
            Hit::New | Hit::BlankNote => self.new_note(),
            Hit::Scan => {
                self.new_note();
                self.scan();
            }
            Hit::Select(i) => self.picked = Some(vec![i]),
            Hit::DoneSelecting => self.picked = None,
            Hit::StarPicked => {
                let p = self.picked.take().unwrap_or_default();
                let on = p.iter().any(|&i| !self.notes[i].starred);
                for i in p {
                    self.notes[i].starred = on;
                    self.touch(i);
                }
            }
            Hit::MovePicked => self.menu = Some(Menu::Move),
            Hit::TrashPicked => {
                for i in self.picked.take().unwrap_or_default() {
                    self.trash(i);
                }
            }
            Hit::EmptyTrash => {
                let gone: Vec<usize> = (0..self.notes.len()).rev().filter(|&i| self.notes[i].trashed.is_some()).collect();
                gone.into_iter().for_each(|i| self.destroy(i));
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
                    self.picked = Some(vec![i]);
                }
                self.menu = Some(Menu::Move);
            }
            Hit::MoveTo(f) => {
                let moving = match self.screen {
                    Screen::Note(i) => vec![i],
                    _ => self.picked.take().unwrap_or_default(),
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
            Hit::Nib(n) => kit.nib = n,
            Hit::Size(s) => kit.sizes[kit.nib as usize] = s,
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
                    (kit.nib, kit.color) = (p.nib, p.color);
                    if !App::is_quick(p.color) {
                        kit.extra = p.color;
                    }
                    kit.sizes[p.nib as usize % 4] = p.size;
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
                self.ink_changed();
            }
            // A question's number brings it to the front, and once there
            // opens what can be done with it.
            Hit::Question(q) if self.focus == Some(q) => self.menu = Some(Menu::Question(q)),
            Hit::Question(q) => self.tap(Hit::Focus(Some(q))),
            Hit::QuestionPanel(q) => {
                self.open_question_panel(q);
                self.look_at(Some(q));
            }
            Hit::Focus(to) => {
                match to {
                    Some(q) if self.qpanel.is_some() && self.qpanel_open.to == 1.0 => self.open_question_panel(q),
                    _ => self.close_question_panel(),
                }
                self.look_at(to);
            }
            Hit::QuestionPanelClose => self.close_question_panel(),
            Hit::QuestionPanelShow => {
                if let Some(p) = &mut self.qpanel {
                    p.shown = true;
                }
                self.dirty = true;
            }
            Hit::QuestionRoom(q) => {
                self.add_room(q, crate::room::ROOM_STEP);
            }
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
                if self.live_tip.as_ref().is_some_and(|t| t.q == q && t.auto.is_none() && t.line == l) && self.hint_open.to == 1.0 {
                    self.hint_open.go(0.0, self.now, 0.25);
                } else {
                    self.open_help(h);
                }
            }
            Hit::LiveFix => {
                if let Some(tip) = self.live_tip.clone() {
                    if let Some(target) = self.tip_target(&tip) {
                        self.open_reading(target);
                    }
                }
            }
            Hit::ReadingDone => self.stop_typing(true),
            Hit::ReadingCancel => self.stop_typing(false),
            Hit::ReadingChip(n) => {
                let chip = self.reading_target.clone().and_then(|target| self.alternatives_for(i, &target).into_iter().nth(n));
                if let (Some(t), Some(chip)) = (self.typing.as_mut(), chip) {
                    t.caret = chip.chars().count();
                    t.text = chip;
                    self.dirty = true;
                }
            }
            Hit::CheckLine => {
                if let Some(target) = self.check_line_target() {
                    self.open_reading(target);
                }
            }
            Hit::LiveStepAuto(key, l) => {
                if self.live_tip.as_ref().is_some_and(|t| t.auto == Some(key) && t.line == l) && self.hint_open.to == 1.0 {
                    self.hint_open.go(0.0, self.now, 0.25);
                } else {
                    self.open_help(h);
                }
            }
            Hit::Word(k, para) => {
                if self.typing.is_some() {
                    let keep = self.typing_keeps();
                    self.stop_typing(keep);
                }
                let open = self.word_hint.as_ref().is_some_and(|h| h.item == k && h.para == para);
                if open {
                    // The card is in the way: put it out and edit at the end
                    // of the line that was tapped, so a backspace changes that
                    // line rather than whichever line is last.
                    self.word_hint = None;
                    self.hint_open.go(0.0, self.now, 0.25);
                    self.tool = Tool::Words;
                    let b = self.notes[i].items()[k].bounds;
                    let Body::Words { text, .. } = &self.notes[i].items()[k].body else { return };
                    let start: usize = text.split('\n').take(para).map(|p| p.chars().count() + 1).sum();
                    let end = text.split('\n').nth(para).map_or(0, |p| p.chars().count());
                    let caret = (start + end).min(text.chars().count());
                    self.words_edit_at(b.x + 12.0, b.y + 12.0, Some(caret));
                } else {
                    self.open_help(h);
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
            Hit::WordExplainOnline => {
                if let Some(h) = &self.word_hint {
                    let (item, para) = (h.item, h.para);
                    self.fill_word_consent(item, para);
                }
            }
            Hit::WordExplainSend => self.send_word_explanation(),
            Hit::WordExplainCancel => self.cancel_word_explanation(),
            Hit::ExplainSend => self.send_explanation(),
            Hit::ExplainCancel => self.cancel_explanation(),
            Hit::ReadMode => {
                self.reading ^= true;
                self.selection = None;
                self.panel = false;
                self.chrome.go(1.0, self.now, 0.2);
                if self.reading {
                    // Reading is for looking. A hint card left open would keep
                    // an Ignore action that changes the note.
                    self.close_question_panel();
                    self.hint = None;
                    self.word_hint = None;
                    self.live_tip = None;
                    self.hint_open = Ease::at(0.0);
                }
            }
            Hit::Full => self.set_full(!self.full),
            Hit::Tools => self.tools_out = true,
            Hit::Panel => {
                self.panel ^= true;
                self.panel_y = 0.0;
                if self.panel {
                    // They share the same side of the window.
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
                self.notes[i].pages[p].starred ^= true;
                self.touch(i);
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
            Hit::Scan => self.scan(),
            Hit::Export | Hit::Share | Hit::Print | Hit::SavePicture => self.export(i, h),
            Hit::Record => {
                self.stop_playing();
                let id = self.new_id();
                self.recording = Some((id, self.now));
                self.asks.push(Ask::Record(id));
            }
            Hit::StopRecording => self.stop_recording(),
            Hit::Clip(k) => {
                let same = self.playing.is_some_and(|p| p.0 == k);
                self.stop_playing();
                if !same {
                    self.playing = Some((k, self.now));
                    self.asks.push(Ask::Play(self.notes[i].clips[k].id));
                }
            }
            Hit::DropClip(k) => {
                self.stop_playing();
                let c = self.notes[i].clips.remove(k);
                self.notes[i].items_mut().iter_mut().filter(|i| i.heard.is_some_and(|h| h.0 == c.id)).for_each(|i| i.heard = None);
                if let Some(dir) = &self.store {
                    let _ = std::fs::remove_file(dir.join(format!("clip-{}.m4a", c.id)));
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
                self.copy_selected();
                self.say("Copied");
            }
            Hit::Twin => {
                self.copy_selected();
                self.paste([28.0, 28.0], true);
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

    pub fn new_note(&mut self) {
        let id = self.new_id();
        let prefs = &self.shelf.prefs;
        let (template, tint) = (prefs.template, prefs.tint);
        let start = if prefs.dated { store::date(store::now()) } else { "Untitled".into() };
        let mut n = 1;
        let mut name = start.clone();
        while self.notes.iter().any(|o| o.name == name && o.trashed.is_none()) {
            n += 1;
            name = format!("{start} {n}");
        }
        let mut note = Note::blank(id, &name, BLOCKS[id as usize % BLOCKS.len()]);
        if let Section::Folder(f) = self.section {
            note.folder = Some(f);
        }
        if let Section::Tag(t) = self.section {
            note.tags = self.tags().get(t).cloned().into_iter().collect();
        }
        if self.section == Section::Trash {
            self.section = Section::All;
        }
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

    fn destroy(&mut self, i: usize) {
        let n = self.notes.remove(i);
        if self.shelf.ignored.remove(&n.id).is_some() {
            self.shelf_changed();
        }
        if let Some(dir) = &self.store {
            store::remove(dir, &n, &self.notes);
        }
        self.picked = None;
    }

    /// The notes on screen, in order.
    pub fn shown(&self) -> Vec<usize> {
        // The tag list is only needed to filter a tag section, and an empty
        // search matches every note, so neither is built on a plain frame.
        let tags = matches!(self.section, Section::Tag(_)).then(|| self.tags());
        let searching = !self.search.trim().is_empty();
        // The needle is lowered once for the whole scan, not once per note.
        let needle = searching.then(|| self.search.trim().to_lowercase());
        let mut v: Vec<usize> = (0..self.notes.len())
            .filter(|&i| {
                let n = &self.notes[i];
                let here = match self.section {
                    Section::All => n.trashed.is_none(),
                    Section::Starred => n.trashed.is_none() && n.starred,
                    Section::Folder(f) => n.trashed.is_none() && n.folder.is_some_and(|o| self.inside(o, f)),
                    Section::Tag(t) => n.trashed.is_none() && tags.as_ref().is_some_and(|tags| tags.get(t).is_some_and(|t| n.tags.contains(t))),
                    Section::Trash => n.trashed.is_some(),
                };
                here && needle.as_ref().is_none_or(|w| n.mentions(w))
            })
            .collect();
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
        v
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
        let mut todo: Vec<(usize, usize)> = (0..all.len()).rev().filter(|&i| all[i].parent.is_none_or(|p| all.iter().all(|o| o.id != p))).map(|i| (0, i)).collect();
        while let Some((deep, i)) = todo.pop() {
            out.push((deep, i));
            todo.extend((0..all.len()).rev().filter(|&k| all[k].parent == Some(all[i].id)).map(|k| (deep + 1, k)));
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
        let old = |n: &Note| keep > 0 && n.trashed.is_some_and(|t| t + keep < store::now());
        for i in (0..self.notes.len()).rev() {
            if old(&self.notes[i]) {
                self.destroy(i);
            }
        }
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
        if self.came.is_some_and(|i| self.notes[i].locked) {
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

    /// Whether leaving the open field keeps what was typed. A reading being
    /// corrected is only kept by its own Done.
    fn typing_keeps(&self) -> bool {
        !matches!(&self.typing, Some(t) if matches!(t.field, Field::ReadingCorrection))
    }

    /// Starts typing with the caret at a character, so a tapped line is the
    /// line the next key changes.
    pub(crate) fn type_into_at(&mut self, field: Field, text: String, caret: usize) {
        let keep = self.typing_keeps();
        self.stop_typing(keep);
        let caret = caret.min(text.chars().count());
        self.typing = Some(Typing { field, text, caret });
        self.asks.push(Ask::Keyboard(Keys::Text));
        self.dirty = true;
    }

    pub fn is_typing(&self) -> bool {
        self.typing.is_some()
    }

    /// A key from any keyboard. Backspace is '\u{8}', Escape '\u{1b}'.
    pub fn key(&mut self, c: char) {
        if self.pad.is_some() {
            return self.pad_key(c);
        }
        // Escape puts the question panel away before anything else goes.
        if c == '\u{1b}' && self.typing.is_none() && self.qpanel.is_some() {
            self.close_question_panel();
            self.dirty = true;
            return;
        }
        let Some(t) = &mut self.typing else { return };
        self.dirty = true;
        match c {
            '\u{8}' if matches!(t.field, Field::Words(..) | Field::ReadingCorrection) => {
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
        if !matches!(t.field, Field::Words(..) | Field::ReadingCorrection) {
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
        if matches!(&self.typing, Some(t) if matches!(t.field, Field::ReadingCorrection)) {
            // The keyboard went away without Done: let the line go.
            self.stop_typing(false);
        } else if matches!(&self.typing, Some(t) if matches!(t.field, Field::Search | Field::Words(..))) {
            self.stop_typing(true);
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
                if matches!(self.section, Section::Tag(_)) {
                    self.section = Section::All;
                }
                self.notes[i].tags = tags;
                self.touch(i);
            }
            Field::NewFolder(parent) if keep && !text.is_empty() => {
                let id = self.new_id();
                let color = BLOCKS[self.shelf.folders.len() % BLOCKS.len()];
                self.shelf.folders.push(Folder { id, name: text, color, parent });
            }
            Field::Search if !keep => self.search.clear(),
            Field::ReadingCorrection => {
                if keep {
                    self.finish_reading(true, &text);
                } else {
                    self.reading_target = None;
                }
            }
            Field::Words(k, was) => {
                let equation = std::mem::take(&mut self.aid.equation);
                self.finish_words(k, was, text.is_empty() || equation && text == "y =");
                if keep {
                    if let Screen::Note(i) = self.screen {
                        if let Some(text) = crate::progress::words_text(&self.notes[i], k).map(str::to_string) {
                            if self.notes[i].items().get(k).is_some_and(|it| it.alive) {
                                self.record_typed(i, k, &text);
                            }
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
        self.ink_changed();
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
        let first = self.new_id();
        // Room for one picture per page. The shell answers `Ask::Pdf` with this
        // id, so a reply carries both its request and its first asset.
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
        let blank = { let n = &self.notes[i]; n.live_items().next().is_none() && n.alive().next().is_none() && n.pages.iter().all(|p| p.back.is_none()) };
        let order: Vec<Option<usize>> = (0..self.notes[i].pages.len()).map(Some).chain(vec![None; count as usize]).collect();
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
                let (found, occ) = crate::find::survey(&b, k == from);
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
                let found = crate::find::questions(&b, k == from);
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

    /// A backup is now unpacked.
    pub fn restored(&mut self) {
        let Some(dir) = self.store.clone() else { return };
        let from = dir.join("restore");
        // The history is merged on disk, so what is only in memory goes first.
        self.save();
        match store::restore(&dir, &from, &mut self.shelf, &self.notes) {
            Ok(v) => {
                let n = v.len();
                // Anything the save above could not write is still in memory.
                let held = std::mem::replace(&mut self.progress, crate::progress::load(&dir));
                self.progress_dirty = self.progress.absorb(held) > 0;
                self.notes.extend(v);
                self.shelf_changed();
                self.save();
                self.say(&match n {
                    0 => "You already have everything in that backup".into(),
                    1 => "Brought back 1 note".into(),
                    n => format!("Brought back {n} notes"),
                });
            }
            Err(_) => self.say("That isn't a SmartNotes backup"),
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
        if let Screen::Note(i) = self.screen {
            self.notes[i].clips.push(Clip { id, seconds: (self.now - since).round() as u32 });
            self.touch(i);
        }
    }

    /// The microphone isn't available.
    pub fn recording_failed(&mut self) {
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
        self.step(false);
    }

    pub fn redo(&mut self) {
        self.step(true);
    }

    /// Undoes the last step, or redoes the next one.
    fn step(&mut self, forward: bool) {
        self.selection = None;
        self.aid.forget();
        // A completion mark is metadata, not ink: undoing it must not throw
        // away the checker's marks on every other line. The typeset choice
        // is the same kind of mark, and needs the ink redrawn either way.
        let undo = self.note().and_then(|n| if forward { n.undone.last() } else { n.done.last() });
        let mark = matches!(undo, Some(Undo::Completed(_) | Undo::Formatted(_)));
        let frame = match undo { Some(Undo::Frame(q)) => Some(*q), _ => None };
        let moved = self.note_mut().is_some_and(|n| if forward { n.redo() } else { n.undo() });
        if !moved {
            return;
        }
        if mark {
            self.ink_stale = true;
            if let Screen::Note(i) = self.screen {
                self.touch(i);
            }
        } else if let Some(q) = frame {
            self.question_ink_changed(q);
        } else {
            self.ink_changed();
        }
    }

    /// The pen is hovering, so a palm may be down.
    pub fn hover(&mut self, now: f64) {
        self.last_pen = now;
    }

    /// The system back button. False means the app should close.
    pub fn back(&mut self) -> bool {
        self.dirty = true;
        if self.pad.take().is_some() || self.sure.take().is_some() {
        } else if self.typing.is_some() {
            self.stop_typing(false);
        } else if self.menu.take().is_some() || self.selection.take().is_some() || self.picked.take().is_some() {
        } else if self.tools_out {
            self.tools_out = false;
        } else if self.reading || self.panel {
            (self.reading, self.panel) = (false, false);
        } else if self.qpanel.is_some() {
            // Back takes the panel first; focus is the next layer down.
            self.close_question_panel();
        } else if self.focus.is_some() {
            self.look_at(None);
        } else if self.full {
            self.set_full(false);
        } else if self.screen != Screen::Library {
            self.leave_for_home();
        } else if self.drawer && self.drawer_over() {
            self.slide_drawer(false);
        } else if self.section != Section::All {
            self.section = Section::All;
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
        self.prune_auto();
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
        let panel_gone = self.qpanel.as_ref().is_some_and(|p| n.questions.get(p.q).is_none_or(|q| !q.alive));
        if self.focus.is_some_and(gone) {
            self.look_at(None);
        }
        if panel_gone {
            self.close_question_panel();
        }
        self.refresh_word_hint();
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

    /// Opens the help card of the line a tap or a drag landed on.
    pub(crate) fn open_help(&mut self, h: Hit) {
        match h {
            Hit::LiveStep(q, l) => self.open_live_tip(q, l),
            Hit::LiveStepAuto(key, l) => self.open_live_tip_auto(key, l),
            Hit::Word(k, para) if !self.ignored(k, para) => self.open_word_hint(k, para),
            _ => {}
        }
    }

    fn open_live_tip(&mut self, q: usize, l: usize) {
        let Screen::Note(i) = self.screen else { return };
        let n = &self.notes[i];
        if n.questions.get(q).is_none_or(|q| !q.alive || q.script.is_some()) {
            return;
        }
        let Some(line) = n.lines(q).get(l).copied() else { return };
        let frame = n.questions[q].frame;
        let located = slip(n.line_states().get(&q), n.line_texts.get(&q), l);
        let words = if self.unanswered(Work::Boxed(q), l) { (UNANSWERED.to_string(), None) } else { self.live_message(i, q, l) };
        let x = line.left.max(frame.x + 16.0);
        let w = (frame.right() - x - 24.0).max(180.0);
        self.note_help_handwritten(i, q, l);
        self.show_live_tip(q, None, l, [x, line.bottom, w], words, located);
    }

    /// The same tap feedback on a decided line of loose handwriting: the
    /// checker's own words for that line, in a tip anchored to the line.
    fn open_live_tip_auto(&mut self, key: u64, l: usize) {
        let Screen::Note(i) = self.screen else { return };
        let Some(spec) = self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == self.notes[i].id).then(|| specs.iter().find(|s| s.key == key)).flatten()).cloned() else { return };
        if !crate::auto::valid(&self.notes[i], &spec) {
            return;
        }
        let Some(line) = spec.lines.get(l) else { return };
        let given = matches!(self.notes[i].auto_states.get(&key).and_then(|s| s.get(l)), Some(LineState::Premise));
        let open = self.unanswered(Work::Loose(key), l);
        if !given && !open && self.live_mark_auto(key, l).is_none() {
            return;
        }
        let n = &self.notes[i];
        let located = slip(n.auto_states.get(&key), n.auto_texts.get(&key), l);
        let words = if open { (UNANSWERED.to_string(), None) } else { self.live_message_auto(i, key, l) };
        let x = line.left.min(PAGE_W - 204.0);
        // With no box to stay in, the words may run to the page's edge.
        let w = (PAGE_W - x - 24.0).clamp(180.0, 620.0);
        self.note_help_loose(i, key, l);
        self.show_live_tip(0, Some(key), l, [x, line.bottom, w], words, located);
    }

    /// Opens a step's tip at its first level, `at` its left, the line's
    /// bottom and its width: where a slip is, without the correction, when
    /// one change is proved, or else the answer level. A spread goes on
    /// to the typeset corrected line, then to the online consent card.
    fn show_live_tip(&mut self, q: usize, auto: Option<u64>, line: usize, at: [f32; 3], (message, answer): (String, Option<String>), located: Option<crate::insight::Located>) {
        let hint_text = located.as_ref().map(crate::insight::located_hint);
        let Screen::Note(i) = self.screen else { return };
        let correction = self.line_correction(i, q, auto, line);
        self.hint = None;
        self.word_hint = None;
        self.unfolded = None;
        self.live_tip = Some(LiveTip {
            q,
            auto,
            line,
            level: self.first_level(hint_text.is_some()),
            hint_text,
            located,
            correction,
            goal: None,
            bottom: at[1],
            x: at[0],
            w: at[2],
            message,
            answer,
            explain: None,
        });
        self.hint_open = Ease::at(0.0);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    /// The level of the answer: the typeset corrected line when the
    /// checker proves one, else the checker's evidence words. It sits
    /// after the located hint, or first when the writer asked for answers.
    pub(crate) fn answer_level(&self) -> u8 {
        if self.shelf.prefs.answers { 1 } else { 2 }
    }

    /// The level help opens at, with or without a located hint to give.
    /// Asking for answers skips the hint and opens at the answer.
    fn first_level(&self, has_hint: bool) -> u8 {
        if has_hint && !self.shelf.prefs.answers { 1 } else { self.answer_level() }
    }

    /// The level on show: the online card sits past the answer.
    fn level_now(&self, level: u8, explain: bool) -> u8 {
        let answer = self.answer_level();
        if explain { answer + 1 } else { level.min(answer) }
    }

    /// Whether help at `level` shows its answer: at the answer level, or
    /// anywhere once answers are asked for or the online card is open.
    pub(crate) fn shows_answer(&self, level: u8, explain: bool) -> bool {
        explain || self.shelf.prefs.answers || level >= self.answer_level()
    }

    /// Eases the open help on to its next level, without it going away first.
    fn reopen_help(&mut self) {
        self.hint_open = Ease::at(0.5);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    /// The levels a spread and a pinch would move open help to.
    fn level_arms(&self, level: u8, has_hint: bool, explain: Option<&ExplainUi>, can_explain: impl Fn() -> bool) -> (Option<StepArm>, Option<StepArm>) {
        let answer = self.answer_level();
        match explain {
            Some(ExplainUi::Waiting { .. }) => (None, None),
            Some(_) => (None, Some(StepArm::CloseExplain)),
            None if level.min(answer) < answer => (Some(StepArm::OpenAnswer), Some(StepArm::CloseTip)),
            None => {
                let back = if has_hint && answer > 1 { StepArm::CloseAnswer } else { StepArm::CloseTip };
                (can_explain().then_some(StepArm::OpenExplain), Some(back))
            }
        }
    }

    /// What a spread and a pinch across this step would do.
    fn step_arms(&self, i: usize, q: usize, l: usize, auto: Option<u64>) -> (Option<StepArm>, Option<StepArm>) {
        let open = self.live_tip.as_ref().filter(|t| self.hint_open.to == 1.0 && (t.auto, t.q, t.line) == (auto, q, l));
        match open {
            None => (Some(StepArm::OpenTip), None),
            Some(t) => self.level_arms(t.level, t.hint_text.is_some(), t.explain.as_ref(), || self.step_explain_eligible(i, q, l, auto)),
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
        self.explainer_removing = false;
        self.dirty = true;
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
        self.explain_request = None;
        if let Some(tip) = &mut self.live_tip {
            tip.explain = None;
        }
        if let Some(h) = &mut self.word_hint {
            h.explain = None;
        }
    }

    /// The shell reports whether the saved key really came out of its store.
    /// Until it has, the key still counts as saved.
    pub fn explainer_saved(&mut self, ok: bool) {
        if !std::mem::take(&mut self.explainer_removing) {
            return;
        }
        if ok {
            self.explainer.key_saved = false;
        }
        self.revoke_explainer_cache();
        self.say(if ok { "Saved key removed" } else { "Couldn't remove the saved key" });
        self.dirty = true;
    }

    /// Whether a wrong step may offer an online explanation. Where it isn't
    /// set up the offer is never drawn, rather than drawn and refused.
    pub(crate) fn can_explain(&self) -> bool {
        !self.explainer_removing && self.explainer.ready()
    }

    pub(crate) fn remove_explainer_key(&mut self) {
        // Revoke at the tap, not only when the shell confirms: cached
        // answers go and any reply still in flight is retired, so nothing
        // can land after the writer asked for the key to come out.
        self.explainer_removing = true;
        self.revoke_explainer_cache();
        self.asks.push(Ask::ExplainerSave(ExplainerSave {
            base_url: self.explainer.base_url.clone(),
            model: self.explainer.model.clone(),
            key: None,
            remove_key: true,
        }));
        self.dirty = true;
    }

    /// The sendable context for one line: only a step the checker proved
    /// wrong, with the last checked step before it and the exact witness.
    fn explain_context_for(&self, i: usize, q: usize, l: usize, auto: Option<u64>) -> Option<ExplainContext> {
        let n = &self.notes[i];
        let (state, texts, states) = match auto {
            Some(key) => {
                let states = n.auto_states.get(&key)?;
                (states.get(l)?, n.auto_texts.get(&key)?, states)
            }
            None => {
                let states = n.line_states().get(&q)?;
                (states.get(l)?, n.line_texts.get(&q)?, states)
            }
        };
        let LineState::Wrong { counterexample } = state else { return None };
        let lane = explainer::lane_of(counterexample);
        let current = texts.get(l)?.clone();
        if current.trim().is_empty() {
            return None;
        }
        let mut previous = None;
        for j in (0..l).rev() {
            let checked = matches!(
                states.get(j),
                Some(
                    LineState::Premise
                        | LineState::Proven
                        | LineState::Recovered
                        | LineState::Given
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
                )
            );
            if checked {
                previous = texts
                    .get(j)
                    .cloned()
                    .filter(|text| !text.trim().is_empty());
                break;
            }
        }
        let witness = match auto {
            Some(key) => self.live_message_auto(i, key, l).0,
            None => self.live_message(i, q, l).0,
        };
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
        if !self.can_explain() {
            return;
        }
        let Some(tip) = &self.live_tip else { return };
        let (q, l, auto) = (tip.q, tip.line, tip.auto);
        let Some(ctx) = self.explain_context_for(i, q, l, auto) else { return };
        let fingerprint = explainer::fingerprint(&self.explainer, &ctx);
        // A cache hit needs a key still present. The cache key binds the
        // full destination, model, checker version and context, so a hit
        // is only ever for the same destination the writer consented to
        // send that exact text to; with no key there is no hit at all and
        // the consent card (which then refuses to send) shows instead.
        if self.explainer.has_key() {
            if let Some(text) = self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)) {
                let text = text.to_string();
                let level = self.answer_level();
                if let Some(tip) = &mut self.live_tip {
                    tip.explain = Some(ExplainUi::Done(text));
                    tip.level = level;
                }
                self.dirty = true;
                return;
            }
        }
        let level = self.answer_level();
        let explain = match explainer::build(&self.explainer, &ctx) {
            Ok(built) => ExplainUi::Consent {
                host: built.url.clone(),
                ctx,
                preview: built.preview,
                fingerprint,
            },
            Err(_) => ExplainUi::Failed(ExplainerError::NotSetUp),
        };
        if let Some(tip) = &mut self.live_tip {
            tip.explain = Some(explain);
            tip.level = level;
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
            ctx, fingerprint, ..
        }) = consent
        else {
            return;
        };
        let (q, l, auto) = (self.live_tip.as_ref().unwrap().q, self.live_tip.as_ref().unwrap().line, self.live_tip.as_ref().unwrap().auto);
        let refuse = |app: &mut App, explain: Option<ExplainUi>| {
            if let Some(tip) = &mut app.live_tip {
                tip.explain = explain;
            }
            app.dirty = true;
        };
        if self.explainer_removing {
            return refuse(self, None);
        }
        if !self.explainer.has_key() {
            return refuse(self, Some(ExplainUi::Failed(ExplainerError::NoKey)));
        }
        let Some(now) = self.explain_context_for(i, q, l, auto) else {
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
        let note = self.notes[i].id;
        self.explain_serial += 1;
        let id = self.explain_serial;
        self.explain_flight = Some(ExplainFlight {
            id,
            note,
            q,
            auto,
            line: l,
            fingerprint,
            word: None,
            cache_key,
            generation: self.explainer_gen,
            deadline: self.now + explainer::TIMEOUT_SECS as f64 + explainer::EXPIRY_SLACK_SECS,
        });
        self.explain_request = Some(ExplainerRequest {
            id,
            url: built.url,
            body: built.body,
            timeout_secs: explainer::TIMEOUT_SECS,
        });
        refuse(self, Some(ExplainUi::Waiting { fingerprint }));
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
            Some(tip) if flight.word.is_none() && tip.q == flight.q && tip.auto == flight.auto && tip.line == flight.line
                && matches!(&tip.explain, Some(ExplainUi::Waiting { fingerprint }) if *fingerprint == flight.fingerprint)
        );
        if waiting {
            if let Some(tip) = &mut self.live_tip {
                tip.explain = Some(ExplainUi::Failed(ExplainerError::Timeout));
            }
        }
        let word_waiting = matches!(
            (&self.word_hint, flight.word),
            (Some(h), Some((item, para))) if h.item == item && h.para == para
                && matches!(&h.explain, Some(ExplainUi::Waiting { fingerprint }) if *fingerprint == flight.fingerprint)
        );
        if word_waiting {
            if let Some(h) = &mut self.word_hint {
                h.explain = Some(ExplainUi::Failed(ExplainerError::Timeout));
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
        if !sink.send(request) {
            self.finish_explainer(id, ExplainerReply::failed(explainer::Transport::Offline));
        }
    }

    /// The shell brings a reply back. It is shown only while the note, line,
    /// transcripts, verdict evidence and provider settings are still exactly
    /// what was sent; anything else drops it silently. Returns whether the
    /// reply was used. Verdicts never change here.
    pub fn finish_explainer(&mut self, id: u64, reply: ExplainerReply) -> bool {
        let flight = match &self.explain_flight {
            Some(flight) if flight.id == id => self.explain_flight.take().expect("checked above"),
            _ => return false,
        };
        let clear = |app: &mut App| {
            if let Some(tip) = &mut app.live_tip {
                tip.explain = None;
            }
            if let Some(h) = &mut app.word_hint {
                h.explain = None;
            }
            app.dirty = true;
        };
        let waiting = matches!(
            &self.live_tip,
            Some(tip) if flight.word.is_none() && tip.q == flight.q && tip.auto == flight.auto && tip.line == flight.line
                && matches!(&tip.explain, Some(ExplainUi::Waiting { fingerprint }) if *fingerprint == flight.fingerprint)
        ) || matches!(
            (&self.word_hint, flight.word),
            (Some(h), Some((item, para))) if h.item == item && h.para == para
                && matches!(&h.explain, Some(ExplainUi::Waiting { fingerprint }) if *fingerprint == flight.fingerprint)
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
        let ctx = match flight.word {
            Some((item, para)) => self.word_explain_ctx(item, para),
            None => self.explain_context_for(i, flight.q, flight.line, flight.auto),
        };
        let Some(ctx) = ctx else {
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
        match flight.word {
            Some(_) => {
                if let Some(h) = &mut self.word_hint {
                    h.explain = Some(explain);
                }
            }
            None => {
                if let Some(tip) = &mut self.live_tip {
                    tip.explain = Some(explain);
                }
            }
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
            _ => match self.word_hint.as_ref().and_then(|h| h.explain.as_ref()) {
                Some(ExplainUi::Consent { host, preview, .. }) => Some((host, preview)),
                _ => None,
            },
        }
    }

    /// The short failure message under a tip, when the last call failed.
    pub fn shown_explanation_error(&self) -> Option<String> {
        match self.live_tip.as_ref().and_then(|t| t.explain.as_ref()) {
            Some(ExplainUi::Failed(error)) => Some(error.message()),
            _ => None,
        }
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
    pub(crate) fn live_message(&self, i: usize, q: usize, l: usize) -> (String, Option<String>) {
        let n = &self.notes[i];
        let Some(state) = n.line_states().get(&q).and_then(|s| s.get(l)).cloned() else {
            let text = if self.reader_seen {
                "This line has not been checked yet."
            } else {
                "Handwriting checking is unavailable on this device."
            };
            return (text.into(), None);
        };
        let texts = n.line_texts.get(&q);
        let previous = (0..l)
            .rev()
            .find(|&k| {
                matches!(
                    n.line_states().get(&q).and_then(|s| s.get(k)),
                    Some(LineState::Premise | LineState::Proven | LineState::Recovered)
                )
            })
            .and_then(|k| texts.and_then(|t| t.get(k)))
            .map(String::as_str);
        let current = texts.and_then(|t| t.get(l)).map(String::as_str);
        let (mut message, answer) = self.state_message(&state, previous, current);
        // A red handwritten line names what was read, so a misread can be
        // spotted at once: the red came from this transcript, not the ink.
        if matches!(state, LineState::Wrong { .. } | LineState::Carried { .. }) {
            if let Some(current) = current {
                message.push_str(&format!(" Read as {current}."));
            }
        }
        (message, answer)
    }

    /// [`App::live_message`] for a line of loose handwriting, reading the
    /// automatic question's own states and texts.
    fn live_message_auto(&self, i: usize, key: u64, l: usize) -> (String, Option<String>) {
        let n = &self.notes[i];
        let Some(state) = n.auto_states.get(&key).and_then(|s| s.get(l)).cloned() else {
            return ("This line has not been checked yet.".into(), None);
        };
        let texts = n.auto_texts.get(&key);
        let previous = (0..l)
            .rev()
            .find(|&k| {
                matches!(
                    n.auto_states.get(&key).and_then(|s| s.get(k)),
                    Some(LineState::Premise | LineState::Proven | LineState::Recovered)
                )
            })
            .and_then(|k| texts.and_then(|t| t.get(k)))
            .map(String::as_str);
        let current = texts.and_then(|t| t.get(l)).map(String::as_str);
        let (mut message, answer) = self.state_message(&state, previous, current);
        if matches!(state, LineState::Wrong { .. } | LineState::Carried { .. }) {
            if let Some(current) = current {
                message.push_str(&format!(" Read as {current}."));
            }
        }
        (message, answer)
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
        let trig_witness = |evidence: &TrigEvidence| match evidence {
            TrigEvidence::Value { actual, claimed } => {
                format!("the value is {}, not {}", actual.display(), claimed.display())
            }
            TrigEvidence::Identity { at, left, right } => format!(
                "at x = {}, the sides are {} and {}",
                at.display(),
                left.display(),
                right.display()
            ),
            TrigEvidence::Domain { at, left, right } => match (left, right) {
                (None, Some(value)) => format!(
                    "the left side is undefined at x = {}, where the right side is {}",
                    at.display(),
                    value.display()
                ),
                (Some(value), None) => format!(
                    "the right side is undefined at x = {}, where the left side is {}",
                    at.display(),
                    value.display()
                ),
                _ => format!("the written domains differ at x = {}", at.display()),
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
                (Some(at), _) => format!("x = {} is a solution, but it is missing", at.display()),
                (None, Some(at)) => format!("x = {} is not a solution", at.display()),
                _ => "the solution sets differ".to_string(),
            },
        };
        // A yellow tip names the exact point and the undefined side only;
        // the defined side's value adds nothing to a true claim.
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
        let witness = |c: &crate::math::Counterexample| {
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
                return trig_witness(evidence);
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
                    } => format!("{} = {} also solves the line above", c.letter(), at.written()),
                    crate::math::AlgebraicEvidence::Point { at, missing: false } => {
                        format!("{} = {} does not solve the line above", c.letter(), at.written())
                    }
                    crate::math::AlgebraicEvidence::Root { at } => format!("{} = {at} does not solve the line above", c.letter()),
                };
            }
            if c.is_identity() {
                if let Some(at) = c.domain_point() {
                    return format!("one side is undefined at {} = {}", c.letter(), number(at));
                }
                if let Some((_, value)) = c.values().first() {
                    return format!("the sides differ at {} = {}", c.letter(), number(*value));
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
        match state {
            LineState::Premise => ("Grey context: this is the starting line.".into(), None),
            LineState::Proven => ("Proven from the last proven step.".into(), None),
            LineState::Recovered => ("Recovered from the last proven step.".into(), None),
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
                    crate::math::StepError::LeavesOut { at } => return (format!("Grey: true as far as it goes, but it leaves out x = {}.", number(*at)), None),
                    crate::math::StepError::Rounded => "Grey: right to the places written, but not equal. Write ≈ for a rounded value.",
                    crate::math::StepError::Unreadable => "Grey: the ink could not be read.",
                    crate::math::StepError::AmbiguousReading => "Grey: the ink could be read two ways, and they do not agree.",
                    crate::math::StepError::WeakReading => "Grey: this may be wrong, but the reading is not certain enough to mark it.",
                    crate::math::StepError::IsolatedWrong => "Grey: the next line recovers from the line before this one, so this may have been misread or already corrected.",
                    crate::math::StepError::IncompleteSolutions => "Grey: those solutions are correct, but the full set is not there yet.",
                    crate::math::StepError::ExtraSolutions => "Grey: this also has an answer the equation above does not. Try each answer in the equation you started from.",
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
                    crate::math::StepError::UnsupportedConic => "Grey: this conic claim is outside the exact forms (an ellipse, hyperbola or parabola with no xy term).",
                    crate::math::StepError::UnsupportedPolar => "Grey: this polar or parametric claim is outside the exact forms at special angles.",
                    crate::math::StepError::UnsupportedTriangle => "Grey: these triangle givens do not determine that value exactly at special angles.",
                    crate::math::StepError::UnsupportedSignChart => "Grey: this sign chart or domain claim is outside the exact rational forms.",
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
                let integral_claim = counterexample.integral_evidence().is_some();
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
                            "Not the radius of convergence"
                        }
                        Some(crate::math::SeriesEvidence::Endpoint { .. }) => {
                            "Not the endpoint convergence"
                        }
                        _ => "Not the convergence verdict",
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
                            "Not the monotonic interval"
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
                    format!("Not the same solution set: {}.", witness(counterexample))
                } else if trig_claim {
                    format!("Not the trigonometric value: {}.", witness(counterexample))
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
                    format!("Not the descriptive statistic: {}.", witness(counterexample))
                } else if counterexample.is_identity() {
                    format!("Not identical: {}.", witness(counterexample))
                } else if numeric {
                    format!("Not equal: {}.", witness(counterexample))
                } else if counterexample.algebraic().is_none() && counterexample.number_pair().is_none() {
                    // One point where exactly one of the two lines holds.
                    format!("{} fits one line but not the other.", witness(counterexample))
                } else {
                    format!("Not the same solutions: {}.", witness(counterexample))
                };
                let identity = counterexample.is_identity() || trig_claim || unit_claim;
                let found = if numeric || identity || limit_claim || derivative_claim || unit_claim || application_claim || integral_claim || division_claim || long_division_claim || series_claim || discrete_claim || probability_claim || stats_claim || precalc_claim { None } else { previous.zip(current_text).and_then(|(p, c)| crate::hint::hint(p, c)) };
                match found {
                    Some(crate::hint::Hint::Repair(repair)) => {
                        let answer = current_text.and_then(|c| repair.apply(c));
                        let message = crate::hint::Hint::Repair(repair.clone()).message();
                        (format!("{base} {message}"), answer)
                    }
                    Some(crate::hint::Hint::Generic) => (format!("{base} Check this step."), None),
                    None => (base, None),
                }
            }
            LineState::Carried { root, counterexample } => {
                (format!("Follows the error on step {}: {}.", root + 1, witness(counterexample)), None)
            }
        }
    }

    /// Whether the opens-by-writing tidy may run at all right now:
    /// the setting is on, a handwritten note is showing, no selection
    /// is active, nothing is being played, drawn or held, no hint is
    /// open, and the pointer is not mid-gesture. Printed pages and
    /// graph sketches are excluded line by line below.
    fn tidy_eligible_now(&self) -> bool {
        self.shelf.prefs.tidy_lines
            && matches!(self.screen, Screen::Note(_))
            && self.selection.is_none()
            && self.player.is_none()
            && self.live.is_none()
            && self.live_tip.is_none()
            && self.word_hint.is_none()
            && self.unfolded.is_none()
            && self.pinch.is_none()
            && self.menu.is_none()
            && self.sure.is_none()
            && self.focus.is_none()
            && self.typing.is_none()
    }

    /// Fingerprints of every grouped handwritten line in note `i`,
    /// for telling a tidied line from one whose tidy was undone.
    fn note_line_fps(&self, i: usize) -> Vec<u64> {
        let n = &self.notes[i];
        n.alive().flat_map(|q| n.rows(q).groups.iter().map(|g| g.fingerprint).collect::<Vec<_>>()).collect()
    }

    /// Tidies the finished handwritten lines of question `q` that are
    /// clearly above `above_y` (the start of a new line), or every
    /// eligible line when `above_y` is None (the idle pause). Only
    /// proven lines move: an unsure or unread line stays exactly as
    /// written. One pass is one undo step, points only, slid by
    /// the usual morph. Verdicts are restored by line position so a
    /// tidy never flashes a mark while the reader catches up.
    pub(crate) fn auto_tidy_question(&mut self, i: usize, q: usize, above_y: Option<f32>) {
        if !self.tidy_eligible_now() {
            return;
        }
        let fps = self.note_line_fps(i);
        self.tidy_done.retain(|(b, a)| fps.contains(b) || fps.contains(a));
        for (b, a) in self.tidy_done.clone() {
            if fps.contains(&b) && !fps.contains(&a) {
                self.tidy_suppressed.insert(b);
            }
        }
        let (question, graph_bounds): (bool, Vec<Rect>) = {
            let n = &self.notes[i];
            (
                n.questions.get(q).is_some_and(|qq| qq.alive && qq.script.is_none()),
                n.live_items().filter(|it| matches!(it.body, Body::Graph(_))).map(|it| it.bounds).collect(),
            )
        };
        if !question {
            return;
        }
        let (rows, states) = {
            let n = &self.notes[i];
            (n.rows(q), n.lines(q))
        };
        let mut undo: Vec<(usize, Item)> = Vec::new();
        let mut moved: Vec<(u64, Vec<usize>)> = Vec::new();
        let before_states = self.notes[i].line_states().get(&q).cloned();
        for (li, g) in rows.groups.iter().enumerate() {
            if above_y.is_some_and(|y| g.bottom >= y - 6.0) {
                continue;
            }
            if self.tidy_suppressed.contains(&g.fingerprint)
                || self.tidy_done.iter().any(|(b, a)| *b == g.fingerprint || *a == g.fingerprint)
            {
                continue;
            }
            if !states.get(li).is_some_and(|l| matches!(l.state, State::Right | State::Wrong | State::DomainOnly)) {
                continue;
            }
            let ids: Vec<usize> = g.strokes.iter().map(|&si| rows.ids[si]).collect();
            if ids.iter().any(|&k| graph_bounds.iter().any(|b| b.overlaps(&self.notes[i].items()[k].bounds))) {
                continue;
            }
            let items: Vec<(usize, &Item)> = ids.iter().map(|&k| (k, &self.notes[i].items()[k])).collect();
            let mut moves = crate::clean::tidy(&items);
            if moves.len() != ids.len() {
                moves = crate::clean::level(&items);
            }
            if moves.is_empty() {
                continue;
            }
            for (k, pts) in moves {
                undo.push((k, self.notes[i].items()[k].clone()));
                self.notes[i].items_mut()[k].retrace(pts);
            }
            moved.push((g.fingerprint, ids));
        }
        if undo.is_empty() {
            return;
        }
        let morph = undo.iter().map(|(k, old)| (*k, old.points().to_vec())).collect();
        self.notes[i].record(Undo::Swap(undo));
        let after = self.notes[i].rows(q);
        // Keep the verdicts where they were by position: the same
        // lines in the same order show the same marks while any
        // re-read settles, instead of flashing grey.
        if let Some(st) = before_states.filter(|_| after.groups.len() == rows.groups.len()) {
            self.notes[i].set_line_states(q, st);
        }
        for (before, ids) in moved {
            let same = |g: &&crate::lines::Group| g.strokes.iter().map(|&si| after.ids[si]).eq(ids.iter().copied());
            if let Some(g) = after.groups.iter().find(same) {
                self.tidy_done.push((before, g.fingerprint));
            }
        }
        self.aid.morph_from(self.now, morph);
        self.ink_stale = true;
        self.notes[i].edited = store::now();
        self.touch(i);
    }

    /// The idle tick: about five seconds after the last pen or hover
    /// moment, the last written question's finished lines tidy.
    fn auto_tidy_idle(&mut self) {
        if !self.tidy_eligible_now() {
            return;
        }
        if self.last_activity <= 0.0 || self.now - self.last_activity < 5.0 {
            return;
        }
        let Screen::Note(i) = self.screen else { return };
        let Some((id, q)) = self.write_seen.filter(|(id, _)| *id == self.notes[i].id) else { return };
        let n = &self.notes[i];
        let seen = (id, n.rev(), n.line_states().get(&q).map_or(0, Vec::len));
        if self.tidy_seen != Some(seen) {
            self.auto_tidy_question(i, q, None);
            self.tidy_seen = Some(seen);
        }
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
        if let Some(was) = &h.plain {
            return was == text;
        }
        // A correction is proved against one line: if that line moved,
        // the card goes rather than show an answer for gone text.
        if h.correction.is_some() {
            let now_before = words::context(text, h.para).map(|(p, _)| p.to_string()).or_else(|| {
                let cur = words::paragraph(text, h.para);
                cur.and_then(|cur| crate::math::is_derivative(cur).then(|| cur.to_string()))
            });
            if now_before.as_deref() != h.before.as_deref() {
                return false;
            }
        }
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
        if let Some((previous, current)) = words::context(text, para) {
            if let Some(found) = crate::hint::hint(previous, current) {
                let answer = match &found {
                    crate::hint::Hint::Repair(r) => r.apply(current),
                    crate::hint::Hint::Generic => None,
                };
                // A generic hint gives way to the exact algebraic witness,
                // which names the value the line leaves out or adds.
                let algebraic = matches!(found, crate::hint::Hint::Generic)
                    && matches!(
                        &state,
                        Some(LineState::Wrong { counterexample })
                            if counterexample.algebraic().is_some()
                    );
                if algebraic {
                    let state = state.as_ref()?;
                    let (message, answer) =
                        self.state_message(state, Some(previous), Some(current));
                    return Some(WordCard {
                        message,
                        answer,
                        source,
                        previous: None,
                        evidence: None,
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
        let Body::Words { text, .. } = &self.notes[i].items()[k].body else { return };
        let Some(card) = self.word_hint_content(text, para) else { return };
        let state = words::checks(text).get(para).cloned().flatten();
        let wrong = state.filter(|s| matches!(s, LineState::Wrong { .. }));
        // A derivative claim stands on its own; a step needs the one before.
        let (previous, current) = match words::context(text, para) {
            Some((previous, current)) => (Some(previous), current),
            None => (None, card.source.as_str()),
        };
        let from = previous.or(crate::math::is_derivative(current).then_some(current));
        let located = wrong.as_ref().and(from).and_then(|from| crate::insight::locate(from, current));
        // The proved corrected line, only for a wrong paragraph: grey and
        // carried lines never gain an answer here.
        let correction = wrong.as_ref().and(from).and_then(|from| crate::insight::correction(from, current)).map(std::rc::Rc::new);
        let witness = located.as_ref().and(wrong).map(|state| self.state_message(&state, previous, Some(current)).0);
        let hint_text = located.as_ref().map(crate::insight::located_hint);
        let before = from.map(str::to_string);
        self.note_help_typed(i, k, para);
        self.hint = None;
        self.live_tip = None;
        self.unfolded = None;
        self.word_hint = Some(WordHint {
            level: self.first_level(hint_text.is_some()),
            hint_text,
            located,
            witness,
            correction,
            goal: None,
            before,
            explain: None,
            item: k,
            para,
            source: card.source,
            message: card.message,
            answer: card.answer,
            previous: card.previous,
            evidence: card.evidence,
            domain: card.domain,
            plain: None,
        });
        self.hint_open = Ease::at(0.0);
        self.hint_open.go(1.0, self.now, 0.32);
    }

    /// A card under a typed line that is not wrong, saying `message`. A drag
    /// on the line opens it.
    pub(crate) fn open_plain_card(&mut self, k: usize, para: usize, message: String) {
        let Screen::Note(i) = self.screen else { return };
        let Body::Words { text, .. } = &self.notes[i].items()[k].body else { return };
        let Some(source) = words::paragraph(text, para).map(str::to_string) else { return };
        let plain = Some(text.clone());
        self.note_help_typed(i, k, para);
        self.hint = None;
        self.live_tip = None;
        self.unfolded = None;
        self.word_hint = Some(WordHint { level: 1, hint_text: None, located: None, witness: None, correction: None, goal: None, before: None, explain: None, item: k, para, source, message, answer: None, previous: None, evidence: None, domain: None, plain });
    }

    /// The visible hint text, for tests and accessibility.
    pub fn shown_hint(&self) -> Option<&str> {
        if let Some(h) = &self.word_hint {
            return Some(self.word_words(h));
        }
        self.hint.filter(|_| self.hint_open.to > 0.0).map(|_| "hint")
    }

    /// What a typed card says at its level.
    pub(crate) fn word_words<'a>(&self, h: &'a WordHint) -> &'a str {
        if self.shelf.prefs.answers {
            return h.answer.as_deref().or_else(|| h.correction.as_deref().map(|c| c.line.as_str())).unwrap_or(&h.message);
        }
        let deeper = h.level > 1 || h.explain.is_some();
        let first = if deeper { &h.witness } else { &h.hint_text };
        first.as_deref().unwrap_or(&h.message)
    }

    /// What a handwritten step's tip says at its level.
    pub(crate) fn tip_words<'a>(&self, t: &'a LiveTip) -> &'a str {
        let first = t.level == 1 && t.explain.is_none() && !self.shelf.prefs.answers;
        t.hint_text.as_deref().filter(|_| first).unwrap_or(&t.message)
    }

    /// The hint level the open typed card sits at, for tests and the shell.
    pub fn word_hint_level(&self) -> Option<u8> {
        self.word_hint.as_ref().map(|h| self.level_now(h.level, h.explain.is_some()))
    }

    /// The visible live feedback, for tests and accessibility.
    pub fn shown_live_tip(&self) -> Option<&str> {
        self.live_tip.as_ref().map(|t| self.tip_words(t))
    }

    /// The hint level the open tip sits at, for tests and the shell.
    pub fn live_tip_level(&self) -> Option<u8> {
        self.live_tip.as_ref().map(|t| self.level_now(t.level, t.explain.is_some()))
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

    /// The corrected line shown typeset by the open tip, at its answer
    /// level and when it typesets. None at the hint, with no proved
    /// correction, or when the line cannot be typeset.
    pub fn live_tip_correction(&self) -> Option<&str> {
        let t = self.live_tip.as_ref()?;
        let corr = t.correction.as_ref()?;
        if !self.shows_answer(t.level, t.explain.is_some()) {
            return None;
        }
        crate::mathtext::layout(&corr.line, &self.scene.text)?;
        Some(corr.line.as_str())
    }

    /// The corrected line shown typeset by the open typed card, at its
    /// answer level and when it typesets.
    pub fn word_tip_correction(&self) -> Option<&str> {
        let h = self.word_hint.as_ref()?;
        let corr = h.correction.as_ref()?;
        if !self.shows_answer(h.level, h.explain.is_some()) {
            return None;
        }
        crate::mathtext::layout(&corr.line, &self.scene.text)?;
        Some(corr.line.as_str())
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

    /// Whether the checker has left a verdict on this line of work.
    /// The confident transcript of one handwritten line, if it has been read.
    pub(crate) fn line_transcript(&self, i: usize, q: usize, l: usize) -> Option<String> {
        self.notes[i].line_texts.get(&q).and_then(|t| t.get(l)).cloned()
    }

    /// The proved correction of wrong line `l`: of box `q`, or of the loose
    /// working `auto`. None unless the checker called the line wrong and
    /// proves the corrected one. Worked out once per page of lines, so the
    /// paper may ask on every frame.
    pub(crate) fn line_correction(&self, i: usize, q: usize, auto: Option<u64>, l: usize) -> Option<std::rc::Rc<crate::insight::Correction>> {
        let n = self.notes.get(i)?;
        let (states, texts) = match auto {
            Some(key) => (n.auto_states.get(&key), n.auto_texts.get(&key)),
            None => (n.line_states().get(&q), n.line_texts.get(&q)),
        };
        let (before, line) = wrong_after(states, texts, l)?;
        let page: Vec<&str> = texts?.iter().map(String::as_str).collect();
        let key = (page[..l].join("\n"), line.to_string());
        if let Some(known) = self.corrections.borrow().get(&key) {
            return known.clone();
        }
        let found = crate::insight::page_correction(&page, l, before).map(std::rc::Rc::new);
        let mut kept = self.corrections.borrow_mut();
        if kept.len() >= MAX_TYPESET {
            kept.clear();
        }
        kept.insert(key, found.clone());
        found
    }

    /// The located hint for one confidently read line, when the one
    /// change that slipped is proved. The panel shows this before any
    /// corrected step.
    pub(crate) fn located_hint_text(&self, i: usize, q: usize, l: usize) -> Option<String> {
        let n = self.notes.get(i)?;
        let located = slip(n.line_states().get(&q), n.line_texts.get(&q), l)?;
        Some(crate::insight::located_hint(&located))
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
            self.touch_typeset(key);
            return cached;
        }
        let lay = crate::mathtext::layout(&text, &self.scene.text).map(std::rc::Rc::new);
        if self.typeset_cache.insert(key, (text, lay.clone())).is_some() {
            self.touch_typeset(key);
        } else {
            self.typeset_order.push_back(key);
            while self.typeset_cache.len() > MAX_TYPESET {
                match self.typeset_order.pop_front() {
                    Some(old) => {
                        self.typeset_cache.remove(&old);
                    }
                    None => break,
                }
            }
        }
        lay
    }

    /// Mark one cache entry most recently used.
    fn touch_typeset(&mut self, key: (Id, usize, usize)) {
        if let Some(at) = self.typeset_order.iter().position(|k| *k == key) {
            if let Some(k) = self.typeset_order.remove(at) {
                self.typeset_order.push_back(k);
            }
        } else {
            self.typeset_order.push_back(key);
        }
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
        let note = self.notes[i].clone();
        let text = self.scene.text.clone();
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
            return state_live_mark(state);
        }
        Some(if self.reader_seen { LiveMark::Pending } else { LiveMark::Unavailable })
    }

    /// The mark a decided loose line carries, if any. Unlike a boxed
    /// question, an automatic one shows nothing at all until the checker
    /// has decided the line: no pending or unavailable shape, no grey.
    pub fn live_mark_auto(&self, key: u64, l: usize) -> Option<LiveMark> {
        let Screen::Note(i) = self.screen else { return None };
        let note = &self.notes[i];
        note.auto_states.get(&key).and_then(|s| s.get(l)).and_then(state_live_mark)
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

    /// A finger dragging, or the page moved some other way: what moves is
    /// whatever the first finger is on.
    pub fn scroll(&mut self, dx: f32, dy: f32) {
        self.stop_moving();
        self.slide(dx, dy);
    }

    /// Scroll wheel and trackpad, with the pointer at `x`, `y`. Nothing is
    /// held down, so what moves is whatever is under the pointer.
    pub fn scroll_at(&mut self, x: f32, y: f32, dx: f32, dy: f32) {
        self.stop_moving();
        self.slide_at(Some((x, y)), dx, dy);
    }

    fn slide(&mut self, dx: f32, dy: f32) {
        self.slide_at(self.touches.down.first().map(|t| (t.2, t.3)), dx, dy);
    }

    fn slide_at(&mut self, at: Option<(f32, f32)>, dx: f32, dy: f32) {
        self.dirty = true;
        if self.screen == Screen::Settings {
            self.topic_y = (self.topic_y - dy).clamp(0.0, (self.topic_tall - self.h).max(0.0));
        } else if self.screen == Screen::Progress {
            self.progress_y = (self.progress_y - dy).clamp(0.0, (self.progress_tall - self.h).max(0.0));
        } else if self.screen == Screen::Library && at.is_some_and(|p| p.0 < self.side_w) {
            self.side_y = (self.side_y - dy).clamp(0.0, self.side_tall.max(0.0));
        } else if self.screen == Screen::Library {
            self.scroll_y = (self.scroll_y - dy).clamp(0.0, (self.tall - self.h).max(0.0));
        } else if self.qpanel.is_some() && at.is_some_and(|p| self.qpanel_rect.has(p.0, p.1)) {
            if let Some(p) = &mut self.qpanel {
                p.y = (p.y - dy).clamp(0.0, self.qpanel_max);
            }
            self.dirty = true;
        } else if self.panel && at.is_some_and(|p| p.0 > self.w - PANEL) {
            self.panel_y = (self.panel_y - dy).clamp(0.0, (self.panel_tall - self.h).max(0.0));
        } else {
            self.camera.x += dx;
            self.camera.y += dy;
            self.dock.tuck.go(0.0, self.now, 0.22);
            self.clamp();
        }
    }

    pub fn zoom(&mut self, x: f32, y: f32, by: f32) {
        if self.note().is_none() || self.shelf.prefs.still {
            return;
        }
        if self.zoom_plot_at(x, y, by) {
            return;
        }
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

    /// How many fingers and pens are down and free to move the page.
    pub(crate) fn touches_down(&self) -> usize {
        self.touches.down.len()
    }

    pub(crate) fn forget_touches(&mut self) {
        self.drop_unfolding();
        (self.pressed, self.held, self.touches) = (None, None, Touches::default());
        self.pinch = None;
    }

    /// Moves the page up or down, taking a moment over it.
    pub(crate) fn glide(&mut self, dy: f32) {
        self.travel = Some((self.camera, Camera { y: self.camera.y + dy, ..self.camera }, self.now));
    }

    fn touch_down(&mut self, p: &Pointer) {
        let now = self.now;
        {
            let t = &mut self.touches;
            if t.down.is_empty() {
                *t = Touches { start: now, last: now, ..Default::default() };
            }
            t.down.retain(|d| d.0 != p.id);
            if self.qpanel.is_some() && self.qpanel_rect.has(p.x, p.y) {
                t.panel = true;
            }
            t.down.push((p.id, p.kind, p.x, p.y));
            t.most = t.most.max(t.down.len());
            t.speed = [0.0; 2];
        }
        // A second finger astride a worksheet edge may be opening room;
        // a third finger takes any such gesture away again.
        if self.touches.down.len() == 2 && p.kind == Kind::Finger {
            self.arm_pinch();
        } else if self.touches.down.len() > 2 {
            self.pinch_overflow();
        }
    }

    /// A claimed pinch opening room, as (question, space in page units).
    pub(crate) fn pinch_opening(&self) -> Option<(usize, f32)> {
        self.pinch.filter(|pr| pr.kind == PinchKind::Room && pr.claimed).map(|pr| (pr.q, pr.extra))
    }

    /// Takes hold of the steps under the line at the pointer, when there are
    /// any left to bring `out` or to fold away.
    pub(crate) fn steps_near(&mut self, x: f32, y: f32, out: bool) -> Option<crate::unfold::Pad> {
        let reach = 34.0;
        let (a, b) = ([x, y - reach], [x, y + reach]);
        let target = [self.step_pinch_target(a, b), self.word_pinch_target(a, b)].into_iter().flatten().filter(|t| t.steps).min_by(|p, q| {
            let far = |t: &StepTarget| (t.anchor - self.camera.to_world(x, y)[1]).abs();
            far(p).total_cmp(&far(q))
        })?;
        let (work, line) = (target.work, target.line);
        let base = self.unfolded_here(work, line).map_or(0.0, |u| u.open.to);
        let all = self.rows_under(work, line).map_or(0, |rows| rows.len());
        let room = if out { base < all as f32 } else { base > 0.0 };
        (room && self.begin_unfold(work, line)).then_some(crate::unfold::Pad { base, all, wide: 1.0 })
    }

    /// Takes hold of the edge two fingers landed astride, if there is one:
    /// a worksheet box's bottom edge, or one checked step's line. When
    /// both qualify, the anchor nearest the fingers' midpoint wins.
    /// Nothing is shown yet: the gesture is held undecided against zoom
    /// until the fingers part mostly vertically, or a breath passes.
    fn arm_pinch(&mut self) {
        // A finger that has just put a text box down will not tap, but with
        // a second one it can still spread on what was typed.
        if self.pinch.is_some() || self.touches.tapped && !self.touches.wrote {
            return;
        }
        let down = self.touches.down.clone();
        if !down.iter().all(|d| d.1 == Kind::Finger) {
            return;
        }
        let (a, b) = ([down[0].2, down[0].3], [down[1].2, down[1].3]);
        let room_q = self.pinch_target(a, b);
        let step = self.step_pinch_target(a, b);
        let word = self.word_pinch_target(a, b);
        let mid_y = (self.camera.to_world(a[0], a[1])[1] + self.camera.to_world(b[0], b[1])[1]) / 2.0;
        let room = room_q.and_then(|q| {
            let anchor = self.note()?.questions[q].frame.bottom();
            Some(StepTarget { kind: PinchKind::Room, work: Work::Boxed(q), steps: false, item: 0, q, auto: None, line: 0, anchor, open: None, close: None, fix_key: 0 })
        });
        let far = |t: &StepTarget| (t.anchor - mid_y).abs();
        // Equal distances go to the step, as the smaller target.
        let Some(target) = step.into_iter().chain(word).chain(room).min_by(|a, b| far(a).total_cmp(&far(b))) else { return };
        let StepTarget { kind, work, steps, item, q, auto, line, open: step_open, close: step_close, fix_key, .. } = target;
        let base = self.unfolded_here(work, line).map_or(0.0, |u| u.open.to);
        let all = if steps { self.rows_under(work, line).map_or(0, |rows| rows.len()) } else { 0 };
        let Some(n) = self.note() else { return };
        let max_extra = if kind == PinchKind::Word || auto.is_some() {
            0.0
        } else {
            crate::room::ROOM_MAX.min(crate::room::room_left(n.questions[q].frame))
        };
        self.pinch = Some(PinchRoom {
            kind,
            work,
            steps: all > 0,
            base,
            all,
            line,
            auto,
            step_open,
            step_close,
            q,
            item,
            fix_key,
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

    /// [`App::step_tip_eligible`] for a line of loose handwriting.
    fn step_tip_eligible_auto(&self, i: usize, key: u64, l: usize) -> bool {
        let Some(spec) = self.auto_now.as_ref().and_then(|(x, _, specs)| (*x == self.notes[i].id).then(|| specs.iter().find(|s| s.key == key)).flatten()) else { return false };
        if !crate::auto::valid(&self.notes[i], spec) || spec.lines.get(l).is_none() {
            return false;
        }
        matches!(self.live_mark_auto(key, l), Some(LiveMark::Check | LiveMark::Cross | LiveMark::Diamond))
    }

    /// Whether a spread on the open local tip may reveal the online
    /// layer: exactly what opening consent by tap can show (a cached
    /// answer, or the consent card), never a failed setup. Revealing
    /// it sends nothing; only the card's own Send does.
    fn step_explain_eligible(&self, i: usize, q: usize, l: usize, auto: Option<u64>) -> bool {
        if !self.can_explain() {
            return false;
        }
        let Some(ctx) = self.explain_context_for(i, q, l, auto) else { return false };
        if self.explainer.has_key() && self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)).is_some() {
            return true;
        }
        explainer::build(&self.explainer, &ctx).is_ok()
    }

    /// The level move a settled step gesture takes, rechecked at
    /// release: ink, proof and camera are never touched here, and no
    /// request is queued. Closing the consent layer only hides it, so
    /// a spread can reveal the same card again.
    fn apply_step_arm(&mut self, q: usize, l: usize, auto: Option<u64>, arm: StepArm) {
        let Screen::Note(i) = self.screen else { return };
        let same = |t: &LiveTip| t.q == q && t.auto == auto && t.line == l;
        match arm {
            StepArm::OpenTip => match auto {
                Some(key) => {
                    if self.step_tip_eligible_auto(i, key, l) {
                        self.open_live_tip_auto(key, l);
                    }
                }
                None => {
                    if self.step_tip_eligible(i, q, l) {
                        self.open_live_tip(q, l);
                    }
                }
            },
            StepArm::OpenAnswer | StepArm::CloseAnswer => {
                let level = if arm == StepArm::OpenAnswer { self.answer_level() } else { 1 };
                if let Some(tip) = self.live_tip.as_mut().filter(|t| same(t)) {
                    tip.level = level;
                    tip.explain = None;
                    self.dirty = true;
                    self.reopen_help();
                }
            }
            StepArm::OpenExplain => {
                let open = self.live_tip.as_ref().is_some_and(|t| same(t) && t.explain.is_none());
                if open && self.step_explain_eligible(i, q, l, auto) {
                    self.open_explain_consent();
                }
            }
            StepArm::CloseExplain => {
                if let Some(tip) = &mut self.live_tip {
                    if same(tip)
                        && matches!(tip.explain, Some(ExplainUi::Consent { .. } | ExplainUi::Done(_) | ExplainUi::Failed(_)))
                    {
                        tip.explain = None;
                        self.dirty = true;
                    }
                }
            }
            // A spread over an unread loose line never reaches here:
            // the pinch settles it as a typed line instead.
            StepArm::TypeLine => {}
            StepArm::CloseTip => {
                if self.live_tip.as_ref().is_some_and(same) {
                    self.hint_open.go(0.0, self.now, 0.25);
                    self.dirty = true;
                }
            }
        }
    }

    /// The level move a settled typed-box gesture takes.
    fn apply_word_arm(&mut self, item: usize, para: usize, arm: StepArm) {
        if arm == StepArm::OpenTip {
            return self.open_word_hint(item, para);
        }
        if self.word_hint.as_ref().is_none_or(|h| (h.item, h.para) != (item, para)) {
            return;
        }
        match arm {
            StepArm::OpenExplain if self.word_explain_eligible(item, para) => self.fill_word_consent(item, para),
            StepArm::CloseTip => self.hint_open.go(0.0, self.now, 0.25),
            StepArm::OpenAnswer | StepArm::CloseAnswer | StepArm::CloseExplain => {
                let level = if arm == StepArm::OpenAnswer { self.answer_level() } else { 1 };
                if let Some(h) = &mut self.word_hint {
                    h.explain = None;
                    match arm {
                        StepArm::OpenAnswer => h.level = level,
                        StepArm::CloseAnswer => h.level = 1,
                        _ => {}
                    }
                }
                if arm != StepArm::CloseExplain {
                    self.reopen_help();
                }
            }
            _ => {}
        }
        self.dirty = true;
    }

    fn word_explain_ctx(&self, item: usize, para: usize) -> Option<explainer::ExplainContext> {
        let Screen::Note(i) = self.screen else { return None };
        let text = match &self.notes[i].items().get(item)?.body {
            Body::Words { text, .. } => text.clone(),
            _ => return None,
        };
        let source = words::paragraph(&text, para)?.trim().to_string();
        let state = words::checks(&text).get(para).cloned().flatten()?;
        let LineState::Wrong { counterexample } = &state else { return None };
        let previous = words::context(&text, para).map(|(p, _)| p.to_string());
        let current = source.clone();
        let (witness, _) = self.state_message(&state, previous.as_deref(), Some(&current));
        Some(explainer::ExplainContext {
            previous,
            current,
            witness,
            lane: explainer::lane_of(counterexample),
        })
    }

    pub(crate) fn word_explain_eligible(&self, item: usize, para: usize) -> bool {
        if !self.can_explain() {
            return false;
        }
        let Some(ctx) = self.word_explain_ctx(item, para) else { return false };
        if self.explainer.has_key() && self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)).is_some() {
            return true;
        }
        explainer::build(&self.explainer, &ctx).is_ok()
    }

    /// What a spread and a pinch across this typed line would do.
    fn word_arms(&self, item: usize, para: usize) -> (Option<StepArm>, Option<StepArm>) {
        match self.word_hint.as_ref().filter(|h| self.hint_open.to == 1.0 && (h.item, h.para) == (item, para)) {
            None => (Some(StepArm::OpenTip), None),
            Some(h) => self.level_arms(h.level, h.hint_text.is_some(), h.explain.as_ref(), || self.word_explain_eligible(item, para)),
        }
    }

    /// Fills a typed paragraph's consent card the way a handwritten
    /// step's is filled: a cache hit shows the words, else the card.
    /// Nothing is sent here; only Send does that.
    fn fill_word_consent(&mut self, item: usize, para: usize) {
        let Some(ctx) = self.word_explain_ctx(item, para) else { return };
        let fingerprint = explainer::fingerprint(&self.explainer, &ctx);
        let level = self.answer_level();
        if self.explainer.has_key() {
            if let Some(text) = self.explain_cache.get(explainer::cache_key(&self.explainer, &ctx)) {
                let text = text.to_string();
                if let Some(h) = &mut self.word_hint {
                    h.explain = Some(ExplainUi::Done(text));
                    h.level = level;
                }
                self.dirty = true;
                return;
            }
        }
        let explain = match explainer::build(&self.explainer, &ctx) {
            Ok(built) => ExplainUi::Consent {
                host: built.url.clone(),
                ctx,
                preview: built.preview,
                fingerprint,
            },
            Err(_) => ExplainUi::Failed(ExplainerError::NotSetUp),
        };
        if let Some(h) = &mut self.word_hint {
            h.explain = Some(explain);
            h.level = level;
        }
        self.dirty = true;
    }

    fn send_word_explanation(&mut self) {
        let Screen::Note(i) = self.screen else { return };
        let Some((item, para)) = self.word_hint.as_ref().map(|h| (h.item, h.para)) else { return };
        let consent = self.word_hint.as_ref().and_then(|h| h.explain.clone());
        let Some(ExplainUi::Consent { ctx, fingerprint, .. }) = consent else { return };
        let refuse = |app: &mut App, explain: Option<ExplainUi>| {
            if let Some(h) = &mut app.word_hint {
                h.explain = explain;
            }
            app.dirty = true;
        };
        if self.explainer_removing {
            return refuse(self, None);
        }
        if !self.explainer.has_key() {
            return refuse(self, Some(ExplainUi::Failed(ExplainerError::NoKey)));
        }
        let Some(now) = self.word_explain_ctx(item, para) else { return refuse(self, None) };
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
        let note = self.notes[i].id;
        self.explain_serial += 1;
        let id = self.explain_serial;
        self.explain_flight = Some(ExplainFlight {
            id,
            note,
            q: 0,
            auto: None,
            line: para,
            fingerprint,
            word: Some((item, para)),
            cache_key,
            generation: self.explainer_gen,
            deadline: self.now + explainer::TIMEOUT_SECS as f64 + explainer::EXPIRY_SLACK_SECS,
        });
        self.explain_request = Some(ExplainerRequest {
            id,
            url: built.url,
            body: built.body,
            timeout_secs: explainer::TIMEOUT_SECS,
        });
        refuse(self, Some(ExplainUi::Waiting { fingerprint }));
    }

    fn cancel_word_explanation(&mut self) {
        let had_consent = matches!(
            self.word_hint.as_ref().and_then(|h| h.explain.as_ref()),
            Some(ExplainUi::Consent { .. })
        );
        if had_consent {
            self.revoke_explainer_cache();
        }
        if let Some(h) = &mut self.word_hint {
            h.explain = None;
        }
        self.dirty = true;
    }

    /// The checked step two fingers at screen `a` and `b` can move a
    /// level on, or open the steps between two right lines, or None
    /// for ordinary zoom. A wrong handwritten step must be a line the
    /// checker decided, both fingers inside its one question and
    /// astride the line's bottom edge; a right step opens its gap when
    /// the fingers straddle its top edge and the checker proves steps
    /// between it and the line before. No graph under either finger,
    /// and no overlay, modal control, pen stroke, text box being
    /// edited or open graph claiming the fingers first. Scripted
    /// lines keep their tap hint. The edge nearest the midpoint wins.
    fn step_pinch_target(&self, a: [f32; 2], b: [f32; 2]) -> Option<StepTarget> {
        if self.reading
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
        // A finger resting on a step of the same work may still begin the
        // gesture, and on a small page it often rests a line or two away:
        // claiming it lifts that press, so its release settles the gesture
        // instead of tapping the tip. Any other press — a button, a card,
        // consent's Send — guards the gesture.
        let (pressed_boxed, pressed_auto) = match self.pressed {
            None => (None, None),
            Some((_, Hit::LiveStep(q, _), _, _)) => (Some(q), None),
            Some((_, Hit::LiveStepAuto(key, _), _, _)) => (None, Some(key)),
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
        let lo = wa[1].min(wb[1]);
        let mid_y = (wa[1] + wb[1]) / 2.0;
        let open_tip = self.live_tip.as_ref().filter(|_| self.hint_open.to == 1.0).map(|t| (t.auto, t.q, t.line));
        let mut best: Option<(f32, StepTarget)> = None;
        for q in n.alive() {
            let frame = n.questions[q].frame;
            if n.questions[q].script.is_some() || self.focus.is_some_and(|f| f != q) {
                continue;
            }
            if pressed_auto.is_some() || pressed_boxed.is_some_and(|p| p != q) {
                continue;
            }
            let inside_x = |x: f32| x >= frame.x - margin && x <= frame.right() + margin;
            if !inside_x(wa[0]) || !inside_x(wb[0]) || lo < frame.y - margin {
                continue;
            }
            if n.alive().any(|o| o != q && (n.questions[o].frame.has(wa[0], wa[1]) || n.questions[o].frame.has(wb[0], wb[1]))) {
                continue;
            }
            let lines = n.lines(q);
            let work = Work::Boxed(q);
            // Lines under open steps have moved down with their ink.
            let moved = |l: usize| self.unfolded.as_ref().filter(|u| u.work == work && l > u.line).map_or(0.0, |_| self.unfolded_height());
            for (l, line) in lines.iter().enumerate() {
                let judged = matches!(line.state, State::Right | State::Wrong | State::DomainOnly);
                let spot = Spot {
                    bottom: line.bottom + moved(l),
                    next: lines.get(l + 1).map(|n| [n.top + moved(l + 1), n.bottom + moved(l + 1)]),
                    left: line.left.min(lines.get(l + 1).map_or(line.left, |n| n.left)),
                    right: line.right.max(lines.get(l + 1).map_or(line.right, |n| n.right)),
                    floor: frame.bottom() + self.unfolded_height(),
                    tip: open_tip == Some((None, q, l)),
                };
                let (open, close) = if judged { self.step_arms(i, q, l, None) } else { (None, None) };
                if let Some((d, target)) = self.spot_target(spot, [wa, wb], StepTarget { kind: PinchKind::Step, work, steps: false, item: 0, q, auto: None, line: l, anchor: 0.0, open, close, fix_key: 0 }) {
                    if best.is_none_or(|(bd, _)| d < bd) {
                        best = Some((d, target));
                    }
                }
            }
        }
        // The same gesture on a decided line of loose handwriting, with
        // the question's ink bounds standing in for a box frame.
        for spec in self.auto_specs() {
            if !crate::auto::valid(n, &spec) || pressed_boxed.is_some() || pressed_auto.is_some_and(|p| p != spec.key) {
                continue;
            }
            let frame = spec.bounds();
            let inside_x = |x: f32| x >= frame.x - margin && x <= frame.right() + margin;
            if !inside_x(wa[0]) || !inside_x(wb[0]) || lo < frame.y - margin {
                continue;
            }
            if n.alive().any(|o| n.questions[o].frame.has(wa[0], wa[1]) || n.questions[o].frame.has(wb[0], wb[1])) {
                continue;
            }
            let work = Work::Loose(spec.key);
            for (l, line) in spec.lines.iter().enumerate() {
                let judged = matches!(self.live_mark_auto(spec.key, l), Some(LiveMark::Check | LiveMark::Cross | LiveMark::Diamond));
                let next = spec.lines.get(l + 1);
                let spot = Spot {
                    bottom: line.bottom,
                    next: next.map(|n| [n.top, n.bottom]),
                    left: line.left.min(next.map_or(line.left, |n| n.left)),
                    right: line.right.max(next.map_or(line.right, |n| n.right)),
                    // Ink bounds end at the last line, so a finger below it
                    // has further to reach than in a drawn box.
                    floor: frame.bottom() + 3.0 * margin,
                    tip: open_tip == Some((Some(spec.key), 0, l)),
                };
                let (open, close) = if judged { self.step_arms(i, 0, l, Some(spec.key)) } else { (None, None) };
                if let Some((d, target)) = self.spot_target(spot, [wa, wb], StepTarget { kind: PinchKind::Step, work, steps: false, item: 0, q: 0, auto: Some(spec.key), line: l, anchor: 0.0, open, close, fix_key: 0 }) {
                    if best.is_none_or(|(bd, _)| d < bd) {
                        best = Some((d, target));
                    }
                }
            }
        }
        // An unread loose line has no step to open, but the spread
        // that would zoom from it instead offers its typed line. The
        // same vertical test decides, so a horizontal pinch still
        // zooms; equal distances stay with the step above.
        if let Some(target) = self.unread_loose_target(wa, wb) {
            let anchor = target.bounds.bottom();
            let d = (mid_y - anchor).abs();
            if best.as_ref().is_none_or(|(bd, _)| d < *bd) {
                best = Some((d, StepTarget { kind: PinchKind::Type, work: Work::Loose(0), steps: false, item: 0, q: 0, auto: target.auto, line: target.line, anchor, open: Some(StepArm::TypeLine), close: None, fix_key: target.key }));
            }
        }
        best.map(|(_, st)| st)
    }

    /// What two fingers at world `a` and `b` would do to one line of work.
    /// They must lie across its bottom edge, the top edge of the line below,
    /// or the steps already open between; anywhere in that space is on the
    /// mark. Steps win wherever there are any, and the line's tip only moves
    /// when the fingers are across the line itself.
    fn spot_target(&self, spot: Spot, [a, b]: [[f32; 2]; 2], target: StepTarget) -> Option<(f32, StepTarget)> {
        let margin = 24.0 / self.camera.zoom.max(0.05);
        let (lo, hi) = (a[1].min(b[1]), a[1].max(b[1]));
        let mid = (a[1] + b[1]) / 2.0;
        let shown = self.unfolded_here(target.work, target.line).is_some();
        let across = |y: f32| lo < y && y <= hi;
        let foot = spot.next.map_or(spot.bottom, |[top, _]| top).max(spot.bottom);
        let on_line = across(spot.bottom);
        let on_steps = shown && lo < spot.bottom + self.unfolded_height() && hi >= spot.bottom;
        // Fingers centred on the line below are about that line, not this one.
        let on_gap = spot.next.is_some_and(|[top, bottom]| across(top) && mid <= top + 0.35 * (bottom - top));
        if !(on_line || on_steps || on_gap) {
            return None;
        }
        if shown || spot.tip {
            // The lower finger may rest on what is open below the line.
            if hi > foot.max(spot.bottom + self.unfolded_height()) + 340.0 {
                return None;
            }
        } else {
            let (left, right) = (spot.left - 16.0 - margin, spot.right + 32.0 + margin);
            if hi > spot.floor + margin || [a[0], b[0]].iter().any(|x| !(left..=right).contains(x)) {
                return None;
            }
        }
        let steps = self.rows_under(target.work, target.line).is_some();
        let anchor = if steps { mid.clamp(spot.bottom, foot) } else { spot.bottom };
        let (open, close) = if on_line { (target.open.filter(|_| !steps), target.close) } else { (None, None) };
        let target = StepTarget { anchor, steps, open, close, ..target };
        (steps || open.is_some() || close.is_some()).then(|| ((mid - anchor).abs() - if steps { 0.01 } else { 0.0 }, target))
    }

    /// The typed paragraph row two fingers astride can move a hint
    /// level on, or None for ordinary zoom. Same guards as a
    /// handwritten step; the row must be a paragraph the checker
    /// proved wrong that the writer has not ignored.
    fn word_pinch_target(&self, a: [f32; 2], b: [f32; 2]) -> Option<StepTarget> {
        if self.reading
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
        let pressed_word = match self.pressed {
            None => None,
            Some((_, Hit::Word(k, _), _, _)) => Some(k),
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
        let (lo, hi) = (wa[1].min(wb[1]), wa[1].max(wb[1]));
        let mid_y = (wa[1] + wb[1]) / 2.0;
        let gap = self.gap();
        let mut best: Option<(f32, StepTarget)> = None;
        for (k, item) in n.items().iter().enumerate() {
            if !item.alive || self.focus.is_some() && item.question != self.focus {
                continue;
            }
            let Body::Words { text, size, look, ticks, .. } = &item.body else { continue };
            let [mx, my] = item.middle();
            let mut b = item.bounds;
            b.y += gap.shift(item.question, mx, my);
            let runs = words::runs(&self.scene.text, text, *size, look, *ticks, b.w, self.shelf.prefs.sums);
            for (row, run) in runs.iter().enumerate() {
                let para = run.para;
                if pressed_word.is_some_and(|p| p != k) {
                    continue;
                }
                if run.para_state.is_none() || runs.get(row + 1).is_some_and(|r| r.para == para) {
                    continue;
                }
                let work = Work::Typed(k);
                let shown = self.unfolded_here(work, para).map_or(0.0, |_| self.unfolded_height());
                let (top, bottom) = (b.y + run.y, b.y + run.y + run.h);
                if !(lo < bottom + shown && hi >= bottom) {
                    continue;
                }
                let (lx, lx1) = (b.x - margin, b.x + b.w + margin);
                if !(lx <= wa[0] && wa[0] <= lx1 && lx <= wb[0] && wb[0] <= lx1) {
                    continue;
                }
                if !(top - margin <= mid_y && mid_y <= bottom + shown + margin) {
                    continue;
                }
                // A line the writer chose to ignore stays quiet, and one with
                // nothing to say keeps ordinary zoom.
                if self.ignored(k, para) {
                    continue;
                }
                let steps = self.rows_under(work, para).is_some();
                let wrong = matches!(run.para_state, Some(LineState::Wrong { .. } | LineState::Carried { .. } | LineState::TrigDomainOnly { .. } | LineState::ImplicitDomainOnly { .. }));
                let (open, close) = if wrong && self.word_hint_content(text, para).is_some() { self.word_arms(k, para) } else { (None, None) };
                let open = open.filter(|_| !steps);
                if !steps && open.is_none() && close.is_none() {
                    continue;
                }
                let d = (mid_y - bottom).abs();
                if best.is_none_or(|(bd, _)| d < bd) {
                    best = Some((d, StepTarget { kind: PinchKind::Word, work, steps, item: k, q: k, auto: None, line: para, anchor: bottom, open, close, fix_key: 0 }));
                }
            }
        }
        best.map(|(_, st)| st)
    }

    /// Whether fingers are moving steps open or shut right now.
    pub(crate) fn pinch_unfolding(&self) -> bool {
        self.pinch.is_some_and(|pr| pr.claimed && pr.kind == PinchKind::Unfold)
    }

    /// The gesture was taken away: the steps go back to how they were.
    fn drop_unfolding(&mut self) {
        if let Some(pr) = self.pinch.filter(|pr| pr.claimed && pr.kind == PinchKind::Unfold) {
            self.unfold_to(pr.base);
            self.settle_unfold(false);
        }
    }

    /// The steps showing under this very line.
    fn unfolded_here(&self, work: Work, l: usize) -> Option<&crate::unfold::Unfolded> {
        self.unfolded.as_ref().filter(|u| (u.work, u.line) == (work, l) && u.open.to > 0.0)
    }

    /// A third finger came down: an undecided gesture is handed back to
    /// zoom with everything it held back; a claimed one is let go and
    /// its remaining fingers are consumed to their lift, since the page
    /// was already shown opening and cannot be handed back.
    fn pinch_overflow(&mut self) {
        let Some(pr) = self.pinch else { return };
        if pr.claimed {
            self.drop_unfolding();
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
        self.scroll(mid[0] - pr.start_mid[0], mid[1] - pr.start_mid[1]);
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
                self.scroll(dx, dy);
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
                        }
                        if pr.kind == PinchKind::Unfold {
                            self.unfold_to(crate::unfold::reach(pr.base, pr.all, span_y - pr.start_span_y, pr.start_span_y));
                        }
                        self.pinch = Some(pr);
                        self.dirty = true;
                    }
                    Some(mut pr) => {
                        let extra = ((span_y - pr.start_span_y) / zoom.max(0.05)).clamp(0.0, pr.max_extra);
                        let decide = match pr.kind {
                            PinchKind::Room => crate::room::pinch_decide(span_x - pr.start_span_x, span_y - pr.start_span_y),
                            PinchKind::Step | PinchKind::Unfold | PinchKind::Word | PinchKind::Type => crate::room::pinch_decide_two_way(
                                span_x - pr.start_span_x,
                                span_y - pr.start_span_y,
                                pr.step_open.is_some() || pr.steps && pr.base < pr.all as f32,
                                pr.step_close.is_some() || pr.base > 0.0,
                            ),
                        };
                        match decide {
                            crate::room::Pinch::Claim => {
                                pr.claimed = true;
                                if pr.kind == PinchKind::Room {
                                    pr.extra = extra;
                                }
                                pr.last_span_y = span_y;
                                pr.last_time = now;
                                pr.velocity = 0.0;
                                // Claiming lifts a press on this very step,
                                // so the release settles this gesture
                                // instead of tapping the tip.
                                let lifts = |h: Hit| match (pr.work, h) {
                                    (Work::Loose(key), Hit::LiveStepAuto(k, l)) => k == key && (l == pr.line || pr.steps && l == pr.line + 1),
                                    (Work::Boxed(q), Hit::LiveStep(k, l)) => k == q && (l == pr.line || pr.steps && l == pr.line + 1),
                                    (Work::Typed(item), Hit::Word(k, l)) => (k, l) == (item, pr.line),
                                    _ => false,
                                };
                                if matches!(pr.kind, PinchKind::Step | PinchKind::Word) && self.pressed.is_some_and(|(_, h, ..)| lifts(h)) {
                                    self.pressed = None;
                                }
                                // Spreading unfolds the steps wherever there are
                                // any; closing folds them, or the open tip.
                                if pr.steps && (span_y > pr.start_span_y || pr.base > 0.0) && self.begin_unfold(pr.work, pr.line) {
                                    pr.kind = PinchKind::Unfold;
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
                        self.scroll(dx / 2.0, dy / 2.0);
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
        let (most, moved, start, last, done, empty, speed, on_panel) = {
            let t = &mut self.touches;
            let Some(i) = t.down.iter().position(|d| d.0 == p.id) else { return };
            t.down.remove(i);
            (t.most, t.moved, t.start, t.last, t.tapped, t.down.is_empty(), t.speed, t.panel)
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
                PinchKind::Unfold => {
                    // Too little travel to mean anything puts it back.
                    if span_change.abs() < crate::room::PINCH_STEP_MIN {
                        self.unfold_to(pr.base);
                        self.settle_unfold(false);
                    } else {
                        self.unfold_to(crate::unfold::reach(pr.base, pr.all, span_change, pr.start_span_y));
                        self.settle_unfold(span_change > 0.0);
                    }
                }
                PinchKind::Step => {
                    let arm = if span_change > 0.0 { pr.step_open } else { pr.step_close };
                    if let Some(arm) = arm.filter(|_| crate::room::pinch_settles_step(span_change, pr.velocity)) {
                        self.apply_step_arm(pr.q, pr.line, pr.auto, arm);
                    }
                }
                PinchKind::Word => {
                    let arm = if span_change > 0.0 { pr.step_open } else { pr.step_close };
                    if let Some(arm) = arm.filter(|_| crate::room::pinch_settles_step(span_change, pr.velocity)) {
                        self.apply_word_arm(pr.item, pr.line, arm);
                    }
                }
                PinchKind::Type => {
                    if pr.step_open == Some(StepArm::TypeLine) && crate::room::pinch_settles_step(span_change, pr.velocity) {
                        self.open_reading_for(pr.auto, Some(pr.q), pr.fix_key);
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
            1 if now - last < 0.06 && !on_panel => self.fling = Some((speed, now)),
            _ => {}
        }
    }

    fn fit(&self) -> f32 {
        ((self.w - 2.0 * MARGIN) / PAGE_W).max(0.1)
    }

    fn rest(&self) -> Camera {
        Camera { x: MARGIN, y: self.head() + MARGIN, zoom: self.fit() }
    }

    /// Takes back the room the tools needed at the top while typing. Not
    /// under a pen or a finger, which would be writing on a moving page.
    fn settle_page(&mut self) {
        if self.screen == Screen::Library || self.live.is_some() || self.touches_down() > 0 || self.travel.is_some() {
            return;
        }
        let was = self.camera;
        self.clamp();
        let to = std::mem::replace(&mut self.camera, was);
        if to.y != was.y {
            self.glide(to.y - was.y);
        }
    }

    fn clamp(&mut self) {
        let low = self.note().map_or(0.0, |n| n.bottom());
        let z = self.camera.zoom;
        let wide = PAGE_W * z;
        self.camera.x = if wide + 2.0 * MARGIN <= self.w + 1.0 {
            (self.w - wide) / 2.0
        } else {
            self.camera.x.clamp(self.w - wide - MARGIN, MARGIN)
        };
        let top = self.head() + MARGIN;
        self.camera.y = self.camera.y.clamp((self.h - self.foot() - 42.0 - low * z).min(top), top);
    }

    pub(crate) fn go_page(&mut self, p: usize) {
        let z = self.fit();
        let to = Camera { y: self.head() + MARGIN - p as f32 * STRIDE * z, ..self.rest() };
        self.focus = None;
        self.focus_fade.go(0.0, self.now, 0.2);
        self.travel = Some((self.camera, to, self.now));
    }

    /// Zoom to one question, or back to the page.
    pub fn look_at(&mut self, q: Option<usize>) {
        let was = self.focus;
        self.focus = q;
        let Some(n) = self.note() else { return };
        let to = match q.or(was) {
            Some(k) if q.is_some() && k < n.questions.len() => {
                let f = n.questions[k].frame;
                // The tools sit below it. An open question panel is
                // kept out of the framing too.
                let (side, below) = self.question_panel_takes();
                let (head, foot) = (self.head(), self.foot() + below);
                let (w, h) = ((self.w - side - 56.0).max(120.0), (self.h - head - foot - 32.0).max(80.0));
                let zoom = (w / f.w).min(h / f.h).min(self.fit() * 2.2);
                Camera {
                    x: (self.w - side - f.w * zoom) / 2.0 - f.x * zoom,
                    y: head + (self.h - head - foot - f.h * zoom) / 2.0 - f.y * zoom,
                    zoom,
                }
            }
            Some(k) => {
                let r = self.rest();
                let y = n.questions.get(k).map_or(0.0, |q| q.frame.y);
                Camera { y: (r.y - (y - 44.0).max(0.0) * r.zoom), ..r }
            }
            None => self.rest(),
        };
        self.travel = Some((self.camera, to, self.now));
        self.fling = None;
        self.faded = q.or(self.faded);
        self.focus_fade.go(q.is_some() as u8 as f32, self.now, 0.3);
        self.ink_stale = true;
        self.dirty = true;
    }

    pub(crate) fn gap(&self) -> Gap {
        if let Some(open) = self.note().and_then(|n| self.unfolded_gap(n)) {
            return open;
        }
        let (Some((q, l)), Some(n)) = (self.hint, self.note()) else { return Gap::default() };
        Gap::open(n, q, l, HINT * self.hint_open.now(self.now))
    }

    // ---- the checking demo ----

    pub fn replay(&mut self) {
        let Screen::Note(i) = self.screen else { return };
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
            self.live = Some((-1, Live::replay(points[..shown].to_vec())));
            self.chrome.go(0.0, now, 0.16);
            if k >= 1.0 {
                let (s, ..) = p.writing.take().unwrap();
                self.live = None;
                self.chrome_at = Some(now + CHROME_BACK);
                if let Some(n) = self.note_mut() {
                    n.add(s);
                }
                self.ink_changed();
                p.at = now;
            }
        } else {
            self.live = None;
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

    #[test]
    fn only_a_wrong_line_has_a_correction() {
        let dir = folder("correction");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let mut note = Note::blank(92, "correction", crate::theme::INK);
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        note.line_texts.insert(0, vec!["2x + 6 = 14".into(), "2x = 9".into(), "x = 4".into()]);
        let states = crate::check::check(&["2x + 6 = 14", "2x = 9", "x = 4"]).lines;
        assert!(matches!(states[1], LineState::Wrong { .. }));
        assert!(note.set_line_states(0, states));
        app.notes.push(note);
        let i = app.notes.len() - 1;
        assert_eq!(app.line_correction(i, 0, None, 1).unwrap().line.replace(' ', ""), "2x=8");
        assert!(app.line_correction(i, 0, None, 0).is_none());
        assert!(app.line_correction(i, 0, None, 2).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_lone_wrong_claim_has_a_correction() {
        // A claim judged wrong on its own has no line before it; its
        // correction is proved against the empty previous line.
        let dir = folder("lone-claim");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let mut note = Note::blank(93, "lone claim", crate::theme::INK);
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
        note.line_texts.insert(0, vec!["int x^2 dx = 2x + C".into()]);
        let states = crate::check::check(&["int x^2 dx = 2x + C"]).lines;
        assert!(matches!(states[0], LineState::Wrong { .. }), "{states:?}");
        assert!(note.set_line_states(0, states));
        app.notes.push(note);
        let i = app.notes.len() - 1;
        let c = app.line_correction(i, 0, None, 0).expect("a proved correction");
        assert_eq!(c.line, "int x^2 dx = x^3/3 + C");
        // No hint opens a lone claim; the answer level shows the witness.
        assert!(app.located_hint_text(i, 0, 0).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn typeset_cache_is_bounded() {
        let dir = folder("cache-bound");
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        let mut note = Note::blank(91, "cache test", crate::theme::INK);
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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
        note.questions.push(Question { frame: crate::draw::rect(20.0, 20.0, 300.0, 100.0), alive: true, script: None, completed: false, formatted: false, premise: None, division: None });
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

    #[test]
    fn quiet_words_drop_what_the_answer_already_says() {
        assert_eq!(
            quiet_words("x = 5 fits one line but not the other. Check this number. Read as x=5.", "x = 4", Some("x=4")),
            "x = 5 fits one line but not the other. Check this number.",
            "the reading goes, the evidence stays"
        );
        assert_eq!(
            quiet_words("Check this number. Try x=4.", "x = 4", Some("x=4")),
            "Check this number.",
            "a Try sentence the maths now shows is dropped"
        );
        assert_eq!(
            quiet_words("The exact derivative is 2x. Check the rule.", "2x", None),
            "Check the rule.",
            "a sentence stating the corrected line is dropped"
        );
        assert_eq!(
            quiet_words("x = 5 fits one line but not the other. Check this number.", "x = 4", Some("x=4")),
            "x = 5 fits one line but not the other. Check this number.",
            "evidence that does not repeat the answer is kept whole"
        );
    }
}

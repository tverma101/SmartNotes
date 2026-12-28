//! Desktop shell, for working on the app without a tablet.
//! Mouse draws, right button pans, trackpad scrolls and pinches, Cmd/Ctrl+Z undoes.
//! Notes are kept in SMARTNOTES_DIR, or ~/.smartnotes.
mod explainer;
mod files;
mod reader;

use smartnotes::app::{App, Ask, Can, Kind, PdfProblem, Phase, Pointer, SaveProblem};
use smartnotes::explainer::ExplainerReply;
use smartnotes::gpu::Screen;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};
use rfd::FileDialog;
use winit::application::ApplicationHandler;
use winit::dpi::LogicalSize;
use winit::event::{ElementState, MouseButton, MouseScrollDelta, StartCause, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop, EventLoopProxy};
use winit::keyboard::{Key, ModifiersState, NamedKey};
use winit::window::{Fullscreen, Window, WindowId};

enum Event {
    /// A reader batch the worker has already checked in core; the UI
    /// thread only applies it (stamp check and insert).
    InkChecked(u64, smartnotes::reader::Outcome),
    // Constructed only by the opt-in ONNX worker; the handler below
    // stays compiled in ordinary builds so the event loop is unchanged.
    #[allow(dead_code)]
    ReaderNote(String),
    PdfOpened { id: u64, result: Result<files::Opened, PdfProblem> },
    PdfSaved { result: Result<(), SaveProblem> },
    ExplainDone(u64, ExplainerReply),
    ExplainerSaved(bool),
}

struct Shell {
    app: App,
    clock: Instant,
    out: Option<(Screen, Arc<Window>)>,
    reader: Option<reader::Reader>,
    explainer: explainer::Explainer,
    dir: PathBuf,
    proxy: EventLoopProxy<Event>,
    at: (f32, f32),
    held: Option<Kind>,
    keys: ModifiersState,
}

impl Shell {
    fn now(&self) -> f64 {
        self.clock.elapsed().as_secs_f64()
    }
    fn point(&mut self, kind: Kind, phase: Phase) {
        let (x, y) = self.at;
        let time = self.now();
        self.app.pointer(&Pointer { id: 0, kind, phase, x, y, pressure: 0.5, time });
    }
    /// Hands settled questions to the reader worker, off the UI thread.
    /// The one-batch rule and the refused-batch fallback live in core.
    fn send_reads(&mut self) {
        let Some(reader) = &self.reader else { return };
        self.app.pump_reader(reader);
    }
    /// Hands a consented explanation to the explainer worker, off the UI thread.
    fn send_explains(&mut self) {
        self.app.pump_explainer(&self.explainer);
    }
    /// Answers the file requests the app makes. Dialogs run here; page
    /// rendering and copying run on a worker thread.
    fn answer(&mut self, ask: Ask) {
        match ask {
            Ask::Pdf(id) => {
                let Some(path) = FileDialog::new().set_title("Open a worksheet").add_filter("PDF", &["pdf"]).pick_file() else {
                    self.app.pdf_cancelled(id);
                    return;
                };
                let (dir, proxy) = (self.dir.clone(), self.proxy.clone());
                std::thread::spawn(move || {
                    let result = files::open_pdf(&path, &dir, id);
                    let _ = proxy.send_event(Event::PdfOpened { id, result });
                });
            }
            Ask::Export(source, name) => {
                let name: String = name.chars().map(|c| if matches!(c, '/' | '\\') { '_' } else { c }).collect();
                let stem = if name.to_ascii_lowercase().ends_with(".pdf") { &name[..name.len() - 4] } else { &name };
                let suggested = format!("{stem}.pdf");
                let Some(destination) = FileDialog::new().set_title("Save worksheet as PDF").set_file_name(&suggested).add_filter("PDF", &["pdf"]).save_file() else {
                    let _ = std::fs::remove_file(&source);
                    self.app.export_cancelled();
                    return;
                };
                let proxy = self.proxy.clone();
                std::thread::spawn(move || {
                    let result = files::save_pdf(&source, &destination);
                    if result.is_ok() {
                        let _ = std::fs::remove_file(&source);
                    }
                    let _ = proxy.send_event(Event::PdfSaved { result });
                });
            }
            Ask::ExplainerSave(save) => {
                // One queued worker applies saves in order, so a quick
                // second save can never land before the first.
                explainer::apply_save_queued(self.dir.clone(), save, self.proxy.clone());
            }
            Ask::Full(on) => {
                if let Some((_, w)) = &self.out {
                    w.set_fullscreen(on.then_some(Fullscreen::Borderless(None)));
                }
            }
            _ => {}
        }
    }

    /// Draw if something changed, then sleep until the next thing is due.
    fn settle(&mut self, el: &ActiveEventLoop) {
        let now = self.now();
        if self.app.wake().is_some_and(|t| t <= now) {
            if let Some((_, w)) = &self.out {
                w.request_redraw();
            }
        }
        el.set_control_flow(match self.app.wake() {
            Some(t) if t > now => ControlFlow::WaitUntil(Instant::now() + Duration::from_secs_f64(t - now)),
            _ => ControlFlow::Wait,
        });
    }
}

impl ApplicationHandler<Event> for Shell {
    fn resumed(&mut self, el: &ActiveEventLoop) {
        if self.out.is_some() {
            return;
        }
        let attrs = Window::default_attributes().with_title("SmartNotes").with_inner_size(LogicalSize::new(1200, 750));
        let window = Arc::new(el.create_window(attrs).expect("a window"));
        let size = window.inner_size();
        let instance = wgpu::Instance::default();
        let surface = instance.create_surface(window.clone()).expect("a surface");
        let screen = Screen::new(&instance, surface, size.width, size.height).expect("a GPU");
        let d = window.scale_factor() as f32;
        self.app.resize(size.width as f32 / d, size.height as f32 / d, d);
        self.out = Some((screen, window));
        // A full-screen ask made before the window existed was dropped.
        self.app.shell_attached();
    }

    fn new_events(&mut self, el: &ActiveEventLoop, _: StartCause) {
        self.settle(el);
    }

    fn user_event(&mut self, el: &ActiveEventLoop, event: Event) {
        match event {
            Event::InkChecked(id, outcome) => {
                self.app.apply_checked_batch(id, outcome);
            }
            Event::ReaderNote(note) => {
                self.app.set_reader_note(Some(note));
            }
            Event::PdfOpened { id, result } => match result {
                Ok(opened) => self.app.pdf_ready_with_text(id, opened.count, opened.total, &opened.name, &opened.layers),
                Err(problem) => self.app.pdf_failed(id, problem),
            },
            Event::PdfSaved { result } => match result {
                Ok(()) => self.app.export_saved(),
                Err(problem) => self.app.export_failed(problem),
            },
            Event::ExplainDone(id, reply) => {
                self.app.finish_explainer(id, reply);
            }
            Event::ExplainerSaved(ok) => {
                self.app.explainer_saved(ok);
            }
        }
        self.send_reads();
        self.send_explains();
        self.settle(el);
    }

    fn about_to_wait(&mut self, el: &ActiveEventLoop) {
        self.settle(el);
    }

    /// However the app ends: the window's close button, or Quit from the menu,
    /// which never asks the window to close.
    fn exiting(&mut self, _: &ActiveEventLoop) {
        self.app.save();
        explainer::flush_saves();
    }

    fn window_event(&mut self, el: &ActiveEventLoop, _: WindowId, e: WindowEvent) {
        match e {
            WindowEvent::CloseRequested => el.exit(),
            WindowEvent::RedrawRequested => {
                let now = self.now();
                if let Some((screen, _)) = &mut self.out {
                    screen.draw(self.app.frame(now));
                }
                // File dialogs come after the frame; rendering and copying
                // are handed to a worker.
                let asks = std::mem::take(&mut self.app.asks);
                for ask in asks {
                    self.answer(ask);
                }
                self.send_reads();
                self.send_explains();
            }
            WindowEvent::Resized(s) => {
                if let Some((screen, w)) = &mut self.out {
                    let d = w.scale_factor() as f32;
                    screen.resize(s.width, s.height);
                    self.app.resize(s.width as f32 / d, s.height as f32 / d, d);
                    // Leaving full screen with the window's own control
                    // resizes it; follow, so the next F11 isn't lost.
                    self.app.shell_full(w.fullscreen().is_some());
                }
            }
            WindowEvent::ScaleFactorChanged { scale_factor, .. } => {
                if let Some((screen, w)) = &mut self.out {
                    let s = w.inner_size();
                    let d = scale_factor as f32;
                    screen.resize(s.width, s.height);
                    self.app.resize(s.width as f32 / d, s.height as f32 / d, d);
                }
            }
            WindowEvent::Focused(false) => {
                if let Some(kind) = self.held.take() {
                    self.point(kind, Phase::Cancel);
                }
            }
            WindowEvent::CursorMoved { position, .. } => {
                let d = self.app.scene.density as f64;
                self.at = ((position.x / d) as f32, (position.y / d) as f32);
                if let Some(k) = self.held {
                    self.point(k, Phase::Move);
                }
            }
            WindowEvent::MouseInput { state, button, .. } => {
                let kind = if button == MouseButton::Left { Kind::Mouse } else { Kind::Finger };
                if state == ElementState::Pressed {
                    if let Some(prev) = self.held.replace(kind) {
                        if prev != kind {
                            self.point(prev, Phase::Cancel);
                        }
                    }
                    self.point(kind, Phase::Down);
                } else if self.held == Some(kind) {
                    self.held = None;
                    self.point(kind, Phase::Up);
                }
            }
            WindowEvent::MouseWheel { delta, .. } => {
                let d = self.app.scene.density;
                let (dx, dy) = match delta {
                    MouseScrollDelta::LineDelta(x, y) => (x * 30.0, y * 30.0),
                    MouseScrollDelta::PixelDelta(p) => (p.x as f32 / d, p.y as f32 / d),
                };
                if self.keys.super_key() || self.keys.control_key() {
                    self.app.zoom(self.at.0, self.at.1, (dy * 0.01).exp());
                } else {
                    self.app.scroll(self.at.0, self.at.1, dx, dy);
                }
            }
            WindowEvent::PinchGesture { delta, .. } => self.app.zoom(self.at.0, self.at.1, 1.0 + delta as f32),
            WindowEvent::ModifiersChanged(m) => self.keys = m.state(),
            WindowEvent::KeyboardInput { event, .. } if event.state == ElementState::Pressed => {
                let command = self.keys.super_key() || self.keys.control_key();
                match event.logical_key.as_ref() {
                    Key::Named(NamedKey::Escape) => {
                        if !event.repeat && !self.app.escape() {
                            self.app.back();
                        }
                    }
                    Key::Named(NamedKey::F11) => {
                        if !event.repeat {
                            self.app.toggle_full();
                        }
                    }
                    Key::Named(NamedKey::Backspace) => self.app.key('\u{8}'),
                    Key::Character("z" | "Z") if command => {
                        if self.keys.shift_key() { self.app.redo() } else { self.app.undo() }
                    }
                    _ if !command => event.text.iter().flat_map(|t| t.chars()).for_each(|c| self.app.key(c)),
                    _ => {}
                }
            }
            _ => {}
        }
        self.settle(el);
    }
}

fn main() {
    let home = || PathBuf::from(std::env::var_os("HOME").or_else(|| std::env::var_os("USERPROFILE")).unwrap_or_default()).join(".smartnotes");
    let dir = std::env::var_os("SMARTNOTES_DIR").map_or_else(home, PathBuf::from);
    let event_loop = EventLoop::<Event>::with_user_event().build().expect("an event loop");
    let proxy = event_loop.create_proxy();
    let (reader, reader_note) = reader::Reader::from_env(proxy.clone());
    let explainer = explainer::start(proxy.clone(), dir.clone());
    let mut app = App::load(1200.0, 750.0, 2.0, &dir);
    if reader.is_some() {
        app.reader_available();
    }
    app.set_reader_note(reader_note);
    app.apply_explainer_settings(explainer::load_settings(&dir));
    app.can = Can { pdfs: true, export: true, ..Can::default() };
    let mut shell = Shell {
        app,
        clock: Instant::now(),
        out: None,
        reader,
        explainer,
        dir,
        proxy,
        at: (0.0, 0.0),
        held: None,
        keys: ModifiersState::empty(),
    };
    event_loop.run_app(&mut shell).expect("the app to run");
}

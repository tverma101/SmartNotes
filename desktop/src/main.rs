//! Desktop shell, for working on the app without a tablet.
//! Mouse draws, right button pans, trackpad scrolls and pinches, Cmd/Ctrl+Z undoes.
//! Notes are kept in SMARTNOTES_DIR, or ~/.smartnotes.
mod reader;

use smartnotes::app::{App, Kind, Phase, Pointer};
use smartnotes::gpu::Screen;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{Duration, Instant};
use winit::application::ApplicationHandler;
use winit::dpi::LogicalSize;
use winit::event::{ElementState, MouseButton, MouseScrollDelta, StartCause, WindowEvent};
use winit::event_loop::{ActiveEventLoop, ControlFlow, EventLoop};
use winit::keyboard::{Key, ModifiersState, NamedKey};
use winit::window::{Window, WindowId};

enum Event {
    InkRead(u64, Vec<smartnotes::reader::Read>),
}

struct Shell {
    app: App,
    clock: Instant,
    out: Option<(Screen, Arc<Window>)>,
    reader: Option<reader::Local>,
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
    /// Hands one settled question to the reader worker, off the UI thread.
    /// A batch the worker cannot take comes back unsure at once.
    fn send_reads(&mut self) {
        let Some(reader) = &self.reader else { return };
        while let Some(batch) = self.app.take_reader_batch() {
            let id = batch.id;
            if reader.send(batch) {
                break;
            }
            self.app.finish_reader_batch(id, Vec::new());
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
        let attrs = Window::default_attributes().with_title("SmartNotes").with_inner_size(LogicalSize::new(1200, 750));
        let window = Arc::new(el.create_window(attrs).expect("a window"));
        let size = window.inner_size();
        let instance = wgpu::Instance::default();
        let surface = instance.create_surface(window.clone()).expect("a surface");
        let screen = Screen::new(&instance, surface, size.width, size.height).expect("a GPU");
        let d = window.scale_factor() as f32;
        self.app.resize(size.width as f32 / d, size.height as f32 / d, d);
        self.out = Some((screen, window));
    }

    fn new_events(&mut self, el: &ActiveEventLoop, _: StartCause) {
        self.settle(el);
    }

    fn user_event(&mut self, el: &ActiveEventLoop, event: Event) {
        let Event::InkRead(id, reads) = event;
        self.app.finish_reader_batch(id, reads);
        self.send_reads();
        self.settle(el);
    }

    fn about_to_wait(&mut self, el: &ActiveEventLoop) {
        self.settle(el);
    }

    fn window_event(&mut self, el: &ActiveEventLoop, _: WindowId, e: WindowEvent) {
        match e {
            WindowEvent::CloseRequested => {
                self.app.save();
                el.exit();
            }
            WindowEvent::RedrawRequested => {
                let now = self.now();
                if let Some((screen, _)) = &mut self.out {
                    screen.draw(self.app.frame(now));
                    // Nothing here to answer them, and `can` says so.
                    self.app.asks.clear();
                }
                self.send_reads();
            }
            WindowEvent::Resized(s) => {
                if let Some((screen, w)) = &mut self.out {
                    let d = w.scale_factor() as f32;
                    screen.resize(s.width, s.height);
                    self.app.resize(s.width as f32 / d, s.height as f32 / d, d);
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
                    self.held = Some(kind);
                    self.point(kind, Phase::Down);
                } else if self.held.take() == Some(kind) {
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
                    self.app.scroll(dx, dy);
                }
            }
            WindowEvent::PinchGesture { delta, .. } => self.app.zoom(self.at.0, self.at.1, 1.0 + delta as f32),
            WindowEvent::ModifiersChanged(m) => self.keys = m.state(),
            WindowEvent::KeyboardInput { event, .. } if event.state == ElementState::Pressed => {
                let command = self.keys.super_key() || self.keys.control_key();
                match event.logical_key.as_ref() {
                    Key::Named(NamedKey::Escape) => {
                        self.app.back();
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
    let reader = reader::Local::from_env(event_loop.create_proxy());
    let mut shell = Shell {
        app: App::load(1200.0, 750.0, 2.0, &dir),
        clock: Instant::now(),
        out: None,
        reader,
        at: (0.0, 0.0),
        held: None,
        keys: ModifiersState::empty(),
    };
    event_loop.run_app(&mut shell).expect("the app to run");
}

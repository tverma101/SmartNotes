//! Puts a `Scene` on a texture. Two draw styles (normal, highlighter), no
//! textures but the glyph atlas, and finished ink stays on the GPU.
use crate::draw::{Picture, Scene, Shape, ATLAS};
use crate::model::Id;
use crate::store;
use std::collections::HashMap;
use wgpu::*;

pub const FORMAT: TextureFormat = TextureFormat::Rgba8Unorm;

struct Buf {
    buf: Buffer,
    cap: usize,
    len: u32,
}

impl Buf {
    fn new(dev: &Device, cap: usize) -> Self {
        let buf = dev.create_buffer(&BufferDescriptor {
            label: None,
            size: (cap * size_of::<Shape>()) as u64,
            usage: BufferUsages::VERTEX | BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        Buf { buf, cap, len: 0 }
    }
    fn send(&mut self, dev: &Device, q: &Queue, shapes: &[Shape]) {
        if shapes.len() > self.cap {
            *self = Buf::new(dev, shapes.len().next_power_of_two());
        }
        self.len = shapes.len() as u32;
        if !shapes.is_empty() {
            q.write_buffer(&self.buf, 0, bytemuck::cast_slice(shapes));
        }
    }
}

pub struct Gpu {
    pub dev: Device,
    pub queue: Queue,
    normal: RenderPipeline,
    marker: RenderPipeline,
    marker_night: RenderPipeline,
    picture: RenderPipeline,
    images: HashMap<Id, (BindGroup, u64)>,
    image_layout: BindGroupLayout,
    sampler: Sampler,
    clock: u64,
    views: [(Buffer, BindGroup); 2],
    atlas: Texture,
    atlas_group: BindGroup,
    ink: Buf,
    ink_marker: Buf,
    ink_rev: Option<u64>,
    frame: Buf,
    scratch: Vec<Shape>,
}

impl Gpu {
    /// Opens the GPU that can draw to `surface` (or any GPU, for a snapshot).
    pub async fn open(inst: &Instance, surface: Option<&Surface<'_>>) -> Result<(Adapter, Device, Queue), String> {
        let adapter = inst
            .request_adapter(&RequestAdapterOptions {
                power_preference: PowerPreference::LowPower,
                compatible_surface: surface,
                ..Default::default()
            })
            .await
            .map_err(|e| e.to_string())?;
        let (dev, queue) = adapter
            .request_device(&DeviceDescriptor {
                required_limits: Limits::downlevel_defaults().using_resolution(adapter.limits()),
                ..Default::default()
            })
            .await
            .map_err(|e| e.to_string())?;
        Ok((adapter, dev, queue))
    }

    pub fn new(dev: Device, queue: Queue, format: TextureFormat) -> Self {
        let shader = dev.create_shader_module(include_wgsl!("shader.wgsl"));
        let view_layout = dev.create_bind_group_layout(&BindGroupLayoutDescriptor {
            label: None,
            entries: &[BindGroupLayoutEntry {
                binding: 0,
                visibility: ShaderStages::VERTEX_FRAGMENT,
                ty: BindingType::Buffer { ty: BufferBindingType::Uniform, has_dynamic_offset: false, min_binding_size: None },
                count: None,
            }],
        });
        let atlas_layout = dev.create_bind_group_layout(&BindGroupLayoutDescriptor {
            label: None,
            entries: &[
                BindGroupLayoutEntry {
                    binding: 0,
                    visibility: ShaderStages::FRAGMENT,
                    ty: BindingType::Texture {
                        sample_type: TextureSampleType::Float { filterable: true },
                        view_dimension: TextureViewDimension::D2,
                        multisampled: false,
                    },
                    count: None,
                },
                BindGroupLayoutEntry {
                    binding: 1,
                    visibility: ShaderStages::FRAGMENT,
                    ty: BindingType::Sampler(SamplerBindingType::Filtering),
                    count: None,
                },
            ],
        });
        let layout = dev.create_pipeline_layout(&PipelineLayoutDescriptor {
            label: None,
            bind_group_layouts: &[Some(&view_layout), Some(&atlas_layout)],
            ..Default::default()
        });
        let pipeline = |entry: &str, blend: BlendState| {
            dev.create_render_pipeline(&RenderPipelineDescriptor {
                label: None,
                layout: Some(&layout),
                vertex: VertexState {
                    module: &shader,
                    entry_point: Some("vs"),
                    compilation_options: Default::default(),
                    buffers: &[Some(VertexBufferLayout {
                        array_stride: size_of::<Shape>() as u64,
                        step_mode: VertexStepMode::Instance,
                        attributes: &vertex_attr_array![0 => Float32x4, 1 => Float32x4, 2 => Unorm8x4, 3 => Unorm8x4, 4 => Uint32],
                    })],
                },
                primitive: PrimitiveState { topology: PrimitiveTopology::TriangleStrip, ..Default::default() },
                depth_stencil: None,
                multisample: Default::default(),
                fragment: Some(FragmentState {
                    module: &shader,
                    entry_point: Some(entry),
                    compilation_options: Default::default(),
                    targets: &[Some(ColorTargetState { format, blend: Some(blend), write_mask: ColorWrites::ALL })],
                }),
                multiview_mask: None,
                cache: None,
            })
        };
        let darker = BlendComponent { src_factor: BlendFactor::One, dst_factor: BlendFactor::One, operation: BlendOperation::Min };
        let normal = pipeline("fs", BlendState::PREMULTIPLIED_ALPHA_BLENDING);
        let marker = pipeline("fs_marker", BlendState { color: darker, alpha: darker });
        let lighter = BlendComponent { operation: BlendOperation::Max, ..darker };
        let marker_night = pipeline("fs_marker_night", BlendState { color: lighter, alpha: lighter });
        let picture = pipeline("fs_picture", BlendState::PREMULTIPLIED_ALPHA_BLENDING);
        let views = [0, 1].map(|_| {
            let b = dev.create_buffer(&BufferDescriptor {
                label: None,
                size: 32,
                usage: BufferUsages::UNIFORM | BufferUsages::COPY_DST,
                mapped_at_creation: false,
            });
            let g = dev.create_bind_group(&BindGroupDescriptor {
                label: None,
                layout: &view_layout,
                entries: &[BindGroupEntry { binding: 0, resource: b.as_entire_binding() }],
            });
            (b, g)
        });
        let atlas = dev.create_texture(&TextureDescriptor {
            label: None,
            size: Extent3d { width: ATLAS, height: ATLAS, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: TextureDimension::D2,
            format: TextureFormat::R8Unorm,
            usage: TextureUsages::TEXTURE_BINDING | TextureUsages::COPY_DST,
            view_formats: &[],
            texture_binding_view_dimension: None,
        });
        let sampler = dev.create_sampler(&SamplerDescriptor {
            mag_filter: FilterMode::Linear,
            min_filter: FilterMode::Linear,
            mipmap_filter: MipmapFilterMode::Linear,
            ..Default::default()
        });
        let atlas_group = dev.create_bind_group(&BindGroupDescriptor {
            label: None,
            layout: &atlas_layout,
            entries: &[
                BindGroupEntry { binding: 0, resource: BindingResource::TextureView(&atlas.create_view(&Default::default())) },
                BindGroupEntry { binding: 1, resource: BindingResource::Sampler(&sampler) },
            ],
        });
        let (ink, ink_marker, frame) = (Buf::new(&dev, 4096), Buf::new(&dev, 256), Buf::new(&dev, 2048));
        Gpu {
            dev,
            queue,
            normal,
            marker,
            marker_night,
            picture,
            images: HashMap::new(),
            image_layout: atlas_layout,
            sampler,
            clock: 0,
            views,
            atlas,
            atlas_group,
            ink,
            ink_marker,
            ink_rev: None,
            frame,
            scratch: Vec::new(),
        }
    }

    /// Loads pictures as they come into view and lets go of old ones.
    /// A picture decoded when it came in is reused from the scene's
    /// cache; one decoded here joins the cache, so nothing is decoded
    /// or rescaled twice while it is kept.
    fn fetch(&mut self, scene: &mut Scene) {
        self.clock += 1;
        if scene.pictures.is_empty() && scene.ui_pictures.is_empty() {
            return;
        }
        let dir = scene.assets.clone();
        let wanted: Vec<Id> = scene.pictures.iter().chain(scene.ui_pictures.iter().map(|p| &p.1)).map(|(id, ..)| *id).collect();
        for id in wanted {
            if let Some(i) = self.images.get_mut(&id) {
                i.1 = self.clock;
                continue;
            }
            // A picture that won't open stays blank.
            let found = match scene.decoded(id) {
                Some(b) => Some(b),
                None => {
                    let b = if id >= crate::demo::BUILT_IN {
                        crate::demo::built_in(id)
                    } else {
                        dir.as_deref().and_then(|d| store::picture(d, id))
                    };
                    if let Some(ref b) = b {
                        scene.remember(id, b);
                    }
                    b
                }
            };
            let mut b = found.unwrap_or(store::Bitmap { w: 1, h: 1, rgba: vec![0; 4] });
            let size = Extent3d { width: b.w, height: b.h, depth_or_array_layers: 1 };
            let tex = self.dev.create_texture(&TextureDescriptor {
                label: None,
                size,
                mip_level_count: size.max_mips(TextureDimension::D2),
                sample_count: 1,
                dimension: TextureDimension::D2,
                format: TextureFormat::Rgba8Unorm,
                usage: TextureUsages::TEXTURE_BINDING | TextureUsages::COPY_DST,
                view_formats: &[],
                texture_binding_view_dimension: None,
            });
            for mip_level in 0..tex.mip_level_count() {
                let layout = TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(b.w * 4), rows_per_image: None };
                let size = Extent3d { width: b.w, height: b.h, ..size };
                self.queue.write_texture(TexelCopyTextureInfo { mip_level, ..tex.as_image_copy() }, &b.rgba, layout, size);
                b = b.half();
            }
            let group = self.dev.create_bind_group(&BindGroupDescriptor {
                label: None,
                layout: &self.image_layout,
                entries: &[
                    BindGroupEntry { binding: 0, resource: BindingResource::TextureView(&tex.create_view(&Default::default())) },
                    BindGroupEntry { binding: 1, resource: BindingResource::Sampler(&self.sampler) },
                ],
            });
            self.images.insert(id, (group, self.clock));
        }
        while self.images.len() > 12 {
            let Some((&id, _)) = self.images.iter().filter(|i| i.1 .1 < self.clock).min_by_key(|i| i.1 .1) else { break };
            self.images.remove(&id);
        }
    }

    pub fn draw(&mut self, target: &TextureView, width: u32, height: u32, scene: &mut Scene) {
        self.fetch(scene);
        if std::mem::take(&mut scene.text.changed) {
            self.queue.write_texture(
                self.atlas.as_image_copy(),
                &scene.text.pixels,
                TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(ATLAS), rows_per_image: None },
                self.atlas.size(),
            );
        }
        if self.ink_rev != Some(scene.ink_rev) {
            self.ink.send(&self.dev, &self.queue, &scene.ink.shapes);
            self.ink_marker.send(&self.dev, &self.queue, &scene.marker.shapes);
            self.ink_rev = Some(scene.ink_rev);
        }
        let d = scene.density;
        let c = scene.camera;
        let (w, h) = (width as f32, height as f32);
        let page = [(c.x * d).round(), (c.y * d).round(), w, h, c.zoom * d, 0.0, 0.0, 0.0];
        let chrome = [0.0, 0.0, w, h, d, 0.0, 0.0, 0.0];
        self.queue.write_buffer(&self.views[0].0, 0, bytemuck::cast_slice(&page));
        self.queue.write_buffer(&self.views[1].0, 0, bytemuck::cast_slice(&chrome));

        self.scratch.clear();
        fn part(scratch: &mut Vec<Shape>, l: &[Shape]) -> std::ops::Range<u32> {
            let start = scratch.len() as u32;
            scratch.extend_from_slice(l);
            start..scratch.len() as u32
        }
        let under = part(&mut self.scratch, &scene.under.shapes);
        let quad = |(_, r, uv): &Picture| Shape { a: [r.x, r.y, r.w, r.h], b: *uv, fill: [255; 4], edge: [255; 4], kind: 2, pad: 0 };
        let pictures = {
            let start = self.scratch.len() as u32;
            for p in &scene.pictures {
                self.scratch.push(quad(p));
            }
            start..self.scratch.len() as u32
        };
        let mid = part(&mut self.scratch, &scene.mid.shapes);
        let live_marker = part(&mut self.scratch, &scene.live_marker.shapes);
        let live = part(&mut self.scratch, &scene.live.shapes);
        let over = part(&mut self.scratch, &scene.over.shapes);
        let ui = part(&mut self.scratch, &scene.ui.shapes);
        let ui_pictures = {
            let start = self.scratch.len() as u32;
            for p in &scene.ui_pictures {
                self.scratch.push(quad(&p.1));
            }
            start..self.scratch.len() as u32
        };
        self.frame.send(&self.dev, &self.queue, &self.scratch);

        let clear = if scene.night {
            // Match dim(BASE) (#171717) in Rgba8Unorm so dark frames and resizes never flash white.
            let c = 23.0 / 255.0;
            Color { r: c, g: c, b: c, a: 1.0 }
        } else {
            Color::WHITE
        };
        let mut enc = self.dev.create_command_encoder(&Default::default());
        {
            let mut p = enc.begin_render_pass(&RenderPassDescriptor {
                color_attachments: &[Some(RenderPassColorAttachment {
                    view: target,
                    depth_slice: None,
                    resolve_target: None,
                    ops: Operations { load: LoadOp::Clear(clear), store: StoreOp::Store },
                })],
                ..Default::default()
            });
            p.set_bind_group(1, &self.atlas_group, &[]);
            p.set_bind_group(0, &self.views[0].1, &[]);
            let marker = if scene.night { &self.marker_night } else { &self.marker };
            if !under.is_empty() {
                p.set_pipeline(&self.normal);
                p.set_vertex_buffer(0, self.frame.buf.slice(..));
                p.draw(0..4, under);
            }
            for (n, (id, ..)) in scene.pictures.iter().enumerate() {
                if let Some((group, _)) = self.images.get(id) {
                    p.set_bind_group(1, group, &[]);
                    p.set_pipeline(&self.picture);
                    p.set_vertex_buffer(0, self.frame.buf.slice(..));
                    let at = pictures.start + n as u32;
                    p.draw(0..4, at..at + 1);
                }
            }
            p.set_bind_group(1, &self.atlas_group, &[]);
            let mut go = |pipe: &RenderPipeline, buf: &Buffer, range: std::ops::Range<u32>| {
                if !range.is_empty() {
                    p.set_pipeline(pipe);
                    p.set_vertex_buffer(0, buf.slice(..));
                    p.draw(0..4, range);
                }
            };
            go(&self.normal, &self.frame.buf, mid);
            go(marker, &self.ink_marker.buf, 0..self.ink_marker.len);
            go(marker, &self.frame.buf, live_marker);
            go(&self.normal, &self.ink.buf, 0..self.ink.len);
            go(&self.normal, &self.frame.buf, live);
            go(&self.normal, &self.frame.buf, over);
            if !ui.is_empty() {
                p.set_bind_group(0, &self.views[1].1, &[]);
                p.set_pipeline(&self.normal);
                p.set_vertex_buffer(0, self.frame.buf.slice(..));
                let mut from = ui.start;
                for (n, (after, (id, ..))) in scene.ui_pictures.iter().enumerate() {
                    let Some((group, _)) = self.images.get(id) else { continue };
                    let to = ui.start + *after as u32;
                    p.draw(0..4, from..to);
                    from = to;
                    p.set_bind_group(1, group, &[]);
                    p.set_pipeline(&self.picture);
                    let at = ui_pictures.start + n as u32;
                    p.draw(0..4, at..at + 1);
                    p.set_bind_group(1, &self.atlas_group, &[]);
                    p.set_pipeline(&self.normal);
                }
                p.draw(0..4, from..ui.end);
            }
        }
        self.queue.submit([enc.finish()]);
    }
}

/// A window's worth of pixels.
pub struct Screen {
    surface: Surface<'static>,
    config: SurfaceConfiguration,
    gpu: Gpu,
}

impl Screen {
    pub fn new(inst: &Instance, surface: Surface<'static>, width: u32, height: u32) -> Result<Self, String> {
        let (adapter, dev, queue) = pollster::block_on(Gpu::open(inst, Some(&surface)))?;
        let caps = surface.get_capabilities(&adapter);
        let mut config = surface.get_default_config(&adapter, width.max(1), height.max(1)).ok_or("this screen can't be drawn to")?;
        // Colours are picked by eye in sRGB, so blend them there too.
        config.format = caps.formats.iter().copied().find(|f| *f == f.remove_srgb_suffix()).unwrap_or(config.format);
        // Newest frame wins: the pen's ink should not queue behind old frames.
        config.present_mode = if caps.present_modes.contains(&PresentMode::Mailbox) { PresentMode::Mailbox } else { PresentMode::Fifo };
        config.desired_maximum_frame_latency = 1;
        surface.configure(&dev, &config);
        Ok(Screen { gpu: Gpu::new(dev, queue, config.format), surface, config })
    }

    pub fn resize(&mut self, width: u32, height: u32) {
        (self.config.width, self.config.height) = (width.max(1), height.max(1));
        self.surface.configure(&self.gpu.dev, &self.config);
    }

    pub fn draw(&mut self, scene: &mut Scene) {
        use CurrentSurfaceTexture as T;
        for _ in 0..2 {
            match self.surface.get_current_texture() {
                T::Success(frame) | T::Suboptimal(frame) => {
                    let view = frame.texture.create_view(&Default::default());
                    self.gpu.draw(&view, self.config.width, self.config.height, scene);
                    self.gpu.queue.present(frame);
                    return;
                }
                T::Outdated | T::Lost => self.surface.configure(&self.gpu.dev, &self.config),
                _ => return,
            }
        }
    }
}

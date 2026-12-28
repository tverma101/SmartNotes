//! The SmartNotes AI page: what checking looks like, and what's still to come.
use crate::app::*;
use crate::demo;
use crate::draw::{rect, Face, Rect, EDGE};
use crate::hand;
use crate::icons::*;
use crate::model::{Nib, Point, State};
use crate::paper::{bar_width, ribbon};
use crate::settings::{line, Column, End, Line, Set};
use crate::theme::*;

impl App {
    /// The colour for a result.
    pub(crate) fn mark(&self, s: State) -> Rgba {
        match s {
            State::Unread => IDLE,
            State::Reading => COBALT,
            State::DomainOnly => YELLOW,
            State::Right if self.shelf.prefs.safe => rgb(0x1769c9),
            State::Wrong if self.shelf.prefs.safe => rgb(0xd86a00),
            State::Right => OK,
            State::Wrong => BAD,
        }
    }

    /// Another sample note, for when the first one is gone or in use.
    pub(crate) fn sample(&mut self) -> usize {
        let id = self.new_id();
        let now = crate::store::now();
        let mut note = demo::equations();
        note.name = self.free_name(&note.name);
        (note.id, note.edited, note.made) = (id, now, now);
        self.notes.push(note);
        self.notes.len() - 1
    }

    /// Opens the sample note and plays it. One that's been written on is a
    /// note like any other by now, and stays as it is.
    pub(crate) fn play_demo(&mut self) {
        let old = self.notes.iter().position(|n| n.trashed.is_none() && !n.locked && demo::untouched(n));
        let i = old.unwrap_or_else(|| self.sample());
        self.touch(i);
        self.open(i);
        self.replay();
    }

    pub(crate) fn draw_ai(&mut self, c: &mut Column) {
        self.draw_hero(c);
        self.draw_reader(c);
        let p = &self.shelf.prefs;
        let (answers, bar) = (p.answers, p.bar);
        let a = |on: bool, name: &'static str| (name, Hit::Set(Set::Answers(on)), answers == on);
        let b = |k: u8, name: &'static str| (name, Hit::Set(Set::Bar(k)), bar == k);
        self.group(
            c,
            "Marks",
            vec![
                line("On a wrong line", "Tap the mark to see it", End::Pick(vec![a(false, "Give a hint"), a(true, "Show the answer")])),
                line("Diamond mark", "True wherever both sides are defined", End::Word("yellow".into())),
                line("Mark size", "", End::Pick(vec![b(0, "Thin"), b(1, "Medium"), b(2, "Thick")])),
                line("Blue and orange marks", "Easier to tell apart than green and red", End::Switch(Set::Safe)),
                line("Pop when solved", "A finished question stands out", End::Switch(Set::Party)),
            ],
        );
        self.group(c, "Worksheets", vec![
            line("Box the questions", "When a PDF or photo comes in", End::Switch(Set::Find)),
            line("Room to work", "Blank working space under each question", End::Switch(Set::Room)),
        ]);
        self.group(c, "Sums", vec![
            line("Work out sums", "Type 12 × 4 = in a text box", End::Switch(Set::Sums)),
            line("Answer sums as I write", "Handwritten 12 × 4 = shows its answer", End::Switch(Set::LiveSums)),
        ]);
        self.group(c, "Progress", vec![line("Keep a progress history", "Counted on this tablet and kept in your backups", End::Switch(Set::Progress))]);
        self.draw_questions(c);
        // Online explaining is opt-in and bring-your-own-key: core holds the
        // address and model here, the shell holds the key in its secure
        // store. Nothing is sent until the writer taps Explain on a step the
        // checker has already proved wrong, and checks the consent card.
        self.draw_explainer(c);
        if !self.explainer_error.is_empty() {
            let error = self.explainer_error.clone();
            self.note_under(c, &error);
        }
        self.note_under(
            c,
            "Only a step the checker has proved wrong can be explained, and only after you tap Send. Reading and checking stay offline, and a reply never changes a mark.",
        );
        if self.explainer.key_from_environment {
            self.note_under(
                c,
                "A key from the environment is used for the address above as-is. Saving or removing here never saves or removes that key.",
            );
        }
        self.group(
            c,
            "Coming later",
            vec![line("Search handwriting", "Find a word you wrote by hand", End::Soon)],
        );
        self.note_under(c, "A line the checker can't decide stays grey.");
    }

    /// Online explanations, laid out like T3 Code's provider settings: one
    /// card with a list of providers on the left, each saying whether it
    /// needs a key, and the chosen provider's address, key, models and Save
    /// on the right. On a narrow column the list sits above instead. Picking
    /// a provider or model only fills the draft; Save goes to the shell.
    fn draw_explainer(&mut self, c: &mut Column) {
        const PAD: f32 = 20.0;
        const RAIL_W: f32 = 212.0;
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, c.x + 4.0, c.y + 18.0, SOFT, "Online explanations");
        c.y += 32.0;
        let top = c.y;
        let wide = c.w >= 600.0;
        // The card goes behind what is drawn here once its height is known.
        let mark = self.scene.ui.shapes.len();
        let shown = self.explainer_preset_shown();
        let (rail_bottom, dx, dy, dw) = if wide {
            let b = self.draw_explainer_rail(c.x + 8.0, top + 8.0, RAIL_W - 16.0, 1, shown);
            (b + 8.0, c.x + RAIL_W + PAD, top + 18.0, c.w - RAIL_W - 2.0 * PAD)
        } else {
            let cols = if c.w >= 460.0 { 3 } else { 2 };
            let b = self.draw_explainer_rail(c.x + 8.0, top + 8.0, c.w - 16.0, cols, shown);
            (b + 8.0, c.x + PAD, b + 26.0, c.w - 2.0 * PAD)
        };
        let detail_bottom = self.draw_explainer_detail(dx, dy, dw, shown) + PAD;
        let r = rect(c.x, top, c.w, rail_bottom.max(detail_bottom) - top);
        let n = self.scene.ui.shapes.len();
        let l = &mut self.scene.ui;
        l.card(r, 16.0);
        if wide {
            l.fill(rect(c.x + RAIL_W, top + 1.0, 1.0, r.h - 2.0), LINE);
        } else {
            l.fill(rect(c.x + PAD, rail_bottom + 8.0, c.w - 2.0 * PAD, 1.0), LINE);
        }
        let behind: Vec<_> = l.shapes.drain(n..).collect();
        l.shapes.splice(mark..mark, behind);
        c.y = r.bottom() + 12.0;
    }

    /// The provider list: one row per free preset plus Custom, each with a
    /// short word on what it needs. Returns where it ends.
    fn draw_explainer_rail(&mut self, x: f32, y: f32, w: f32, cols: usize, shown: Option<usize>) -> f32 {
        const ROW_H: f32 = 52.0;
        let presets = &crate::explainer::FREE_PRESETS;
        let n = presets.len() + 1;
        let col_w = w / cols as f32;
        let base = self.explain_shown_base().to_string();
        for i in 0..n {
            let b = rect(
                x + (i % cols) as f32 * col_w,
                y + (i / cols) as f32 * ROW_H,
                col_w - if cols > 1 { 6.0 } else { 0.0 },
                ROW_H - 4.0,
            );
            let (name, status, hit, on) = match presets.get(i) {
                Some(p) => (p.name, self.explainer_provider_status(p), Hit::ExplainerPreset(i as u8), shown == Some(i)),
                None => {
                    let on = shown.is_none() && !base.is_empty();
                    let status = if on { self.explainer_custom_status() } else { "Any compatible address".into() };
                    ("Custom", status, Hit::ExplainerCustom, on)
                }
            };
            let (ink, soft) = if on { (CARD, alpha(CARD, 0.72)) } else { (TEXT, SOFT) };
            let room = b.w - 24.0;
            let status = self.scene.text.fit(Face::Regular, 13.0, &status, room);
            let l = &mut self.scene.ui;
            if on {
                l.chosen(b, 10.0);
            }
            l.text(&mut self.scene.text, Face::SemiBold, 15.5, b.x + 12.0, b.y + 21.0, ink, name);
            l.text(&mut self.scene.text, Face::Regular, 13.0, b.x + 12.0, b.y + 39.0, soft, &status);
            self.hit(b, hit);
        }
        y + n.div_ceil(cols) as f32 * ROW_H
    }

    /// What a provider row says under its name.
    fn explainer_provider_status(&self, p: &crate::explainer::Preset) -> String {
        let saved = self.explainer.base_url.trim().trim_end_matches('/');
        let local = p.base_url.starts_with("http://127.0.0.1") || p.base_url.starts_with("http://localhost");
        let need = match (local, p.key_mode) {
            (true, _) => "On this device",
            (false, crate::explainer::KeyMode::Optional) => "No key needed",
            (false, crate::explainer::KeyMode::Required) => "Needs a free key",
        };
        if self.explainer.configured() && saved == p.base_url {
            format!("In use · {need}")
        } else {
            need.into()
        }
    }

    /// What the Custom row says when it is the one shown.
    fn explainer_custom_status(&self) -> String {
        match crate::explainer::parse_endpoint(self.explain_shown_base()) {
            Ok(e) => e.host_label(),
            Err(_) => "Address not valid yet".into(),
        }
    }

    /// The chosen provider: its name and note, address and key rows, the
    /// model list, and Save. Returns where it ends.
    fn draw_explainer_detail(&mut self, x: f32, mut y: f32, w: f32, shown: Option<usize>) -> f32 {
        let base = self.explain_shown_base().to_string();
        let preset = shown.map(|k| &crate::explainer::FREE_PRESETS[k]);
        let (title, note) = match preset {
            Some(p) => (p.name, p.note),
            None if base.is_empty() => (
                "Choose a provider",
                "Kilo works without a key. The others have free tiers: pick one, add its key, then Save.",
            ),
            None => (
                "Custom provider",
                "Any OpenAI-compatible address, such as Cloudflare Workers AI, Hugging Face, vLLM or LM Studio.",
            ),
        };
        let saved = self.explainer.base_url.trim().trim_end_matches('/');
        let in_use = self.explainer.configured() && !base.is_empty() && saved == base;
        let pill = if in_use { 64.0 } else { 0.0 };
        let l = &mut self.scene.ui;
        l.text(&mut self.scene.text, Face::SemiBold, 20.0, x, y + 20.0, TEXT, title);
        if in_use {
            let b = rect(x + w - pill, y + 2.0, pill, 26.0);
            l.round(b, 13.0, EDGE, CARD, TEXT);
            l.text_mid(&mut self.scene.text, Face::SemiBold, 12.5, b.x + pill / 2.0, b.y + 17.5, TEXT, "In use");
        }
        y += 32.0;
        for s in self.scene.text.wrap(Face::Regular, 14.5, note, w).into_iter().take(3) {
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 14.5, x, y + 15.0, SOFT, s.trim_end());
            y += 20.0;
        }
        y += 10.0;
        if base.is_empty() && preset.is_none() {
            return y;
        }
        let address = self.explain_endpoint_word();
        let key = self.explain_key_word();
        y = self.explainer_field(x, y, w, "Address", &address, Hit::ExplainerEndpoint);
        y = self.explainer_field(x, y, w, "API key", &key, Hit::ExplainerKey);
        self.scene.ui.fill(rect(x, y, w, 1.0), LINE);
        y = self.draw_explainer_models(x, y + 16.0, w);
        self.scene.ui.fill(rect(x, y + 4.0, w, 1.0), LINE);
        self.draw_explainer_footer(x, y + 18.0, w)
    }

    /// One tappable "label   value  >" row with a line above it.
    fn explainer_field(&mut self, x: f32, y: f32, w: f32, label: &str, value: &str, hit: Hit) -> f32 {
        const H: f32 = 48.0;
        const LABEL_W: f32 = 84.0;
        let value = self.scene.text.fit(Face::Regular, 14.5, value, w - LABEL_W - 28.0);
        let l = &mut self.scene.ui;
        l.fill(rect(x, y, w, 1.0), LINE);
        l.text(&mut self.scene.text, Face::SemiBold, 15.0, x, y + 30.0, TEXT, label);
        l.text(&mut self.scene.text, Face::Regular, 14.5, x + LABEL_W, y + 30.0, SOFT, &value);
        icon(l, NEXT, x + w - 8.0, y + H / 2.0, 0.65, TEXT);
        self.hit(rect(x, y, w, H), hit);
        y + H
    }

    /// Models for the chosen provider, one per row like T3 Code's picker:
    /// search, a Free / All switch, vendor headings, a tick on the chosen
    /// one, and a way to type any model ID. Taps keep the exact wire slug.
    fn draw_explainer_models(&mut self, x: f32, mut y: f32, w: f32) -> f32 {
        use crate::explainer::{group_models_for_picker, ModelScope, ModelTier};
        const ROW_H: f32 = 40.0;
        const HEAD_H: f32 = 28.0;
        let (entries, is_live) = self.explainer_model_entries();
        self.explain_models_drawn = entries.iter().map(|e| e.slug.clone()).collect();
        let total = entries.len();
        let shown_model = self.explain_model.clone().unwrap_or_else(|| self.explainer.model.clone());
        let loading = self.explain_models_loading;
        let filter = self.explain_models_filter.trim().to_string();
        let free_count = entries.iter().filter(|e| e.tier != ModelTier::Standard && !e.is_variant_noise).count();
        // A list with nothing free or auto (most presets' suggestions) has no
        // Free view: showing it would hide every model but the chosen one.
        let scope = match self.explain_models_scope.clone() {
            ModelScope::Free if free_count == 0 => ModelScope::All,
            scope => scope,
        };
        // The Free view hides models; the switch must be there to show them.
        let hides = matches!(scope, ModelScope::Free) && free_count < total;

        // Header: "Model" and the load button.
        let btn_label = if loading {
            "Loading…"
        } else if is_live {
            "Refresh"
        } else {
            "Load all models"
        };
        let btn_w = self.scene.text.width(Face::SemiBold, 13.5, btn_label) + 28.0;
        let btn = rect(x + w - btn_w, y - 4.0, btn_w, 32.0);
        let l = &mut self.scene.ui;
        l.text(&mut self.scene.text, Face::SemiBold, 15.0, x, y + 17.0, TEXT, "Model");
        l.round(btn, 9.0, EDGE, BASE, if loading { SOFT } else { TEXT });
        l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, btn.x + btn_w / 2.0, btn.y + 21.0, if loading { SOFT } else { TEXT }, btn_label);
        self.hit(btn, Hit::ExplainerLoadModels);
        y += 36.0;
        let note = if !self.explain_models_note.is_empty() {
            self.explain_models_note.clone()
        } else if is_live {
            format!("{total} models")
        } else if total > 0 {
            "Suggested for this provider. Load all models for the full list.".into()
        } else {
            "Load all models to list them, or type a model ID.".into()
        };
        let note = self.scene.text.fit(Face::Regular, 13.5, &note, w);
        self.scene.ui.text(&mut self.scene.text, Face::Regular, 13.5, x, y + 4.0, SOFT, &note);
        y += 18.0;

        // Search, and the Free / All switch.
        if total > 4 || !filter.is_empty() || hides {
            let field = rect(x, y, w, 40.0);
            let text = if filter.is_empty() { format!("Search {total} models") } else { filter.clone() };
            let clear = !filter.is_empty();
            let room = w - 44.0 - if clear { 36.0 } else { 12.0 };
            let text = self.scene.text.fit(Face::Regular, 14.5, &text, room);
            let l = &mut self.scene.ui;
            l.round(field, 10.0, EDGE, BASE, if clear { TEXT } else { LINE });
            icon(l, SEARCH, field.x + 20.0, field.y + 20.0, 0.62, SOFT);
            l.text(&mut self.scene.text, Face::Regular, 14.5, field.x + 38.0, field.y + 25.5, if clear { TEXT } else { SOFT }, &text);
            self.hit(field, Hit::ExplainerModelFilter);
            if clear {
                let b = rect(field.right() - 38.0, field.y, 38.0, 40.0);
                icon(&mut self.scene.ui, CLOSE, b.x + 19.0, b.y + 20.0, 0.55, TEXT);
                self.hit(b, Hit::ExplainerModelClearFilter);
            }
            y += 50.0;
            let tabs = self.explainer_model_tabs(&entries);
            let segs: Vec<(usize, String, bool)> = tabs
                .iter()
                .enumerate()
                .filter(|(_, (s, _, _))| matches!(s, ModelScope::Free | ModelScope::All))
                .map(|(k, (s, label, _))| (k, label.replace("Auto & Free", "Free & auto"), *s == scope))
                .collect();
            if segs.len() > 1 {
                let mut sx = x;
                for (k, label, on) in segs {
                    let sw = self.scene.text.width(Face::SemiBold, 13.0, &label) + 26.0;
                    let b = rect(sx, y, sw, 32.0);
                    let l = &mut self.scene.ui;
                    if on {
                        l.chosen(b, 16.0);
                    } else {
                        l.round(b, 16.0, EDGE, CARD, LINE);
                    }
                    let (face, ink) = if on { (Face::SemiBold, CARD) } else { (Face::Regular, TEXT) };
                    l.text_mid(&mut self.scene.text, face, 13.0, b.x + sw / 2.0, b.y + 21.0, ink, &label);
                    self.hit(b, Hit::ExplainerModelTab(k as u16));
                    sx += sw + 8.0;
                }
                y += 42.0;
            }
        }

        // The list itself: headings by vendor while browsing, the vendor
        // beside each name while searching (results are ranked, not grouped).
        let grouped = group_models_for_picker(&entries, &shown_model, &filter, &scope);
        let matched: usize = grouped.iter().map(|(_, items)| items.len()).sum();
        let headings = filter.is_empty() && grouped.len() > 1;
        let limit = self.explain_models_limit;
        let mut drawn = 0usize;
        let mut listed = false;
        'groups: for (group, items) in &grouped {
            if headings {
                if drawn >= limit {
                    break;
                }
                let label = group.to_ascii_uppercase();
                self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 11.5, x + 10.0, y + 19.0, SOFT, &label);
                y += HEAD_H;
            }
            for (idx, entry) in items {
                if drawn >= limit {
                    break 'groups;
                }
                let b = rect(x, y, w, ROW_H - 2.0);
                let on = entry.slug == shown_model;
                let badge = matches!(scope, ModelScope::All | ModelScope::SubProvider(_)) && entry.tier == ModelTier::Free;
                let side = if headings { String::new() } else { entry.sub_provider.clone() };
                let face = if on { Face::SemiBold } else { Face::Regular };
                let room = w - 52.0 - if badge { 44.0 } else { 0.0 };
                let (name, name_w) = self.scene.text.fit_width(face, 14.5, &entry.short_name, room);
                let side_room = room - name_w - 10.0;
                let side = if side.is_empty() || side_room < 40.0 { None } else { Some(self.scene.text.fit(Face::Regular, 13.0, &side, side_room)) };
                let l = &mut self.scene.ui;
                if on {
                    l.round(b, 9.0, 0.0, BASE, BASE);
                }
                let mut tx = l.text(&mut self.scene.text, face, 14.5, x + 10.0, y + 25.0, TEXT, &name) + 10.0;
                if let Some(side) = side {
                    tx = l.text(&mut self.scene.text, Face::Regular, 13.0, tx, y + 25.0, SOFT, &side) + 10.0;
                }
                if badge {
                    let bb = rect(tx, y + 10.0, 38.0, 20.0);
                    l.round(bb, 6.0, 1.0, CARD, LINE);
                    l.text_mid(&mut self.scene.text, Face::SemiBold, 11.0, bb.x + 19.0, bb.y + 14.0, SOFT, "free");
                }
                if on {
                    icon(l, CHECK, x + w - 18.0, y + ROW_H / 2.0 - 1.0, 0.6, TEXT);
                }
                self.hit(b, Hit::ExplainerPickModel(*idx as u16));
                y += ROW_H;
                drawn += 1;
                listed = true;
            }
        }
        if total > 0 && matched == 0 {
            let msg = if filter.is_empty() { "Nothing in this list. Try All." } else { "No models match. Clear the search to see them all." };
            self.scene.ui.text(&mut self.scene.text, Face::Regular, 14.0, x + 10.0, y + 22.0, SOFT, msg);
            y += 34.0;
        }
        if matched > drawn {
            let more = (matched - drawn).min(MORE_MODELS);
            let label = format!("Show {more} more");
            let rest = format!("{} of {matched} shown", drawn);
            let bw = self.scene.text.width(Face::SemiBold, 13.5, &label) + 28.0;
            let b = rect(x, y + 6.0, bw, 32.0);
            let l = &mut self.scene.ui;
            l.round(b, 9.0, EDGE, CARD, TEXT);
            l.text_mid(&mut self.scene.text, Face::SemiBold, 13.5, b.x + bw / 2.0, b.y + 21.0, TEXT, &label);
            l.text(&mut self.scene.text, Face::Regular, 13.5, b.right() + 12.0, b.y + 21.0, SOFT, &rest);
            self.hit(b, Hit::ExplainerModelMore);
            y += 46.0;
        }

        // Any model ID at all: the row says which one when it isn't listed.
        let unlisted = !shown_model.trim().is_empty() && !entries.iter().any(|e| e.slug == shown_model);
        let value = if unlisted { shown_model } else { "Type any model ID".into() };
        if listed || unlisted || total > 0 {
            y += 4.0;
        }
        self.explainer_field(x, y, w, "Model ID", &value, Hit::ExplainerModel)
    }

    /// Save, what state the settings are in, and Remove key.
    fn draw_explainer_footer(&mut self, x: f32, y: f32, w: f32) -> f32 {
        let save = rect(x, y, 104.0, 40.0);
        let saving = self.explainer_pending.is_some();
        let state = if saving {
            "Saving…"
        } else if self.explainer_draft_changed() {
            "Not saved yet"
        } else if self.explainer.configured() {
            "Saved"
        } else {
            ""
        };
        let l = &mut self.scene.ui;
        l.chosen(save, 10.0);
        l.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, save.x + 52.0, save.y + 26.0, CARD, "Save");
        l.text(&mut self.scene.text, Face::Regular, 14.0, save.right() + 14.0, save.y + 25.5, SOFT, state);
        self.hit(save, Hit::ExplainerSaveSettings);
        // Remove key deletes the saved provider's key only on that provider's
        // own pane (or any pane, when the saved address no longer parses);
        // elsewhere it only throws away a key typed there.
        if self.explainer_key_owned() || !self.explain_key.is_empty() {
            let label = "Remove key";
            let bw = self.scene.text.width(Face::SemiBold, 14.0, label) + 28.0;
            let b = rect(x + w - bw, y, bw, 40.0);
            let l = &mut self.scene.ui;
            l.round(b, 10.0, EDGE, CARD, TEXT);
            l.text_mid(&mut self.scene.text, Face::SemiBold, 14.0, b.x + bw / 2.0, b.y + 26.0, TEXT, label);
            self.hit(b, Hit::ExplainerRemoveKey);
        }
        y + 40.0
    }

    /// Whether handwriting gets read here, and the switch for it. A shell
    /// that can't download a reader offers no download or delete row: what
    /// it came with is all there is.
    fn draw_reader(&mut self, c: &mut Column) {
        if self.can.reader_download {
            return self.draw_reader_download(c);
        }
        const NAME: &str = "Read my handwriting";
        const WARN: &str = "Stays on this device. It can misread a line.";
        let rows = match self.reader_download {
            ReaderDownload::Ready => vec![
                line(NAME, WARN, End::Word("On".into())),
                line("Turn off reading", "Written lines stay grey. Typed lines are still checked.", End::Go(Hit::ReaderDisable)),
            ],
            ReaderDownload::Disabled => vec![
                line(NAME, "Written lines stay grey. Typed lines are still checked.", End::Word("Off".into())),
                line("Turn on reading", WARN, End::Go(Hit::ReaderEnable)),
            ],
            _ => vec![line(NAME, "This copy has no reader. Written lines stay grey; typed lines are still checked.", End::Word("Not included".into()))],
        };
        self.group(c, "Handwriting reading", rows);
        if let Some(note) = self.reader_note.clone() {
            self.note_under(c, &note);
        }
    }

    /// The opt-in handwriting reader: off until downloaded, then ready,
    /// downloading, failed or deleted, all from this one page. Nothing
    /// but the download touches the network, and reading itself stays
    /// on the device.
    fn draw_reader_download(&mut self, c: &mut Column) {
        const NAME: &str = "Handwriting reading (experimental)";
        const WARN: &str = "Experimental: it can misread lines. Typed checking still works.";
        let mut rows = Vec::new();
        match &self.reader_download {
            ReaderDownload::Off => {
                rows.push(line(NAME, WARN, End::Word("Off".into())));
                rows.push(line(
                    "Download reader",
                    "Once, then reading stays on this device. Ink never leaves the device.",
                    End::Go(Hit::ReaderDownload),
                ));
            }
            ReaderDownload::Downloading(percent) => {
                rows.push(line(NAME, WARN, End::Word(format!("Downloading {percent}%"))));
                rows.push(line("Cancel download", "Nothing partial is installed.", End::Go(Hit::ReaderDownloadCancel)));
            }
            ReaderDownload::Ready => {
                rows.push(line(NAME, WARN, End::Word("Ready".into())));
                rows.push(line("Download again", "Replace the installed reader.", End::Go(Hit::ReaderDownload)));
                rows.push(line("Turn off reading", "Lines stay grey. The download is kept.", End::Go(Hit::ReaderDisable)));
                rows.push(line("Delete reader", "Frees the space. You can download it again.", End::Go(Hit::Sure(Sure::DeleteReader))));
            }
            ReaderDownload::Disabled => {
                rows.push(line(NAME, WARN, End::Word("Off".into())));
                rows.push(line("Turn on reading", "Uses the reader already downloaded.", End::Go(Hit::ReaderEnable)));
                rows.push(line("Delete reader", "Frees the space. You can download it again.", End::Go(Hit::Sure(Sure::DeleteReader))));
            }
            ReaderDownload::Failed(message) => {
                rows.push(line(NAME, WARN, End::Word("Failed".into())));
                rows.push(line("Download again", message, End::Go(Hit::ReaderDownload)));
            }
        }
        self.group(c, "Handwriting reading", rows);
        if let Some(note) = self.reader_note.clone() {
            self.note_under(c, &note);
        }
    }

    /// What checking looks like, with the marks as they're set.
    fn draw_hero(&mut self, c: &mut Column) {
        let two = c.w >= 560.0;
        let h = 356.0;
        let r = rect(c.x, c.y, c.w, h);
        let how = match self.reader_download {
            _ if self.reader_active() => "Write math on any blank page, or box a question to check steps.",
            ReaderDownload::Disabled => "Box a question and type your steps. Reading handwriting is off.",
            _ => "Box a question and type your steps in it.",
        };
        let l = &mut self.scene.ui;
        l.block(r, 20.0);
        l.card(r, 20.0);
        let t = &mut self.scene.text;
        l.text(t, Face::SemiBold, 24.0, r.x + 24.0, r.y + 46.0, TEXT, "Checks your math as you write");
        l.text(t, Face::Regular, 16.0, r.x + 24.0, r.y + 72.0, SOFT, how);

        // A strip of page with a question or two on it.
        let page = rect(r.x + EDGE, r.y + 94.0, r.w - 2.0 * EDGE, 186.0);
        l.fill(page, PAPER);
        l.pattern(page, crate::draw::Pattern::Dots, 22.0, 0.9, rgb(0xd5dcd6));
        l.fill(rect(page.x, page.y, page.w, 1.0), LINE);
        l.fill(rect(page.x, page.bottom(), page.w, 1.0), LINE);
        let half = if two { (page.w - 84.0) / 2.0 } else { page.w - 48.0 };
        let said = if self.shelf.prefs.answers { "It should be 2x + 6 = 14." } else { "Look again at 2(x + 3)." };
        self.draw_sample(rect(page.x + 32.0, page.y + 20.0, half.min(300.0), 144.0), "1", &[("2(x+3)=14", State::Right), ("2x+3=14", State::Wrong)], said);
        if two {
            self.draw_sample(rect(page.x + 52.0 + half, page.y + 20.0, half.min(300.0), 138.0), "2", &[("x+5=9", State::Right), ("x=4", State::Right)], "");
        }
        let b = rect(r.x + 20.0, r.bottom() - 62.0, 192.0, 48.0);
        let l = &mut self.scene.ui;
        l.chosen(b, 14.0);
        icon(l, PLAY, b.x + 28.0, b.y + 24.0, 0.8, CARD);
        l.text(&mut self.scene.text, Face::SemiBold, 17.0, b.x + 50.0, b.y + 30.0, CARD, "Play the demo");
        self.hit(b, Hit::PlayDemo);
        c.y = r.bottom() + 36.0;
    }

    /// One boxed question.
    fn draw_sample(&mut self, f: Rect, number: &str, lines: &[(&str, State)], said: &str) {
        let solved = lines.iter().all(|l| l.1 == State::Right);
        let colors: Vec<Rgba> = lines.iter().map(|l| self.mark(l.1)).collect();
        let (party, bar) = (self.shelf.prefs.party, bar_width(self.shelf.prefs.bar));
        let l = &mut self.scene.ui;
        if solved && party {
            let o = 9.0;
            l.frame(rect(f.x + o, f.y + o, f.w, f.h), EDGE, INK, INK);
            l.frame(f, EDGE, PAPER, INK);
        } else {
            l.frame(f, EDGE, alpha(PAPER, 0.0), INK);
        }
        let step = 46.0;
        for (i, (work, state)) in lines.iter().enumerate() {
            let y = f.y + 62.0 + i as f32 * step;
            for (_, strokes) in hand::write(work, f.x + 58.0, y, 23.0, 11 + i as u32) {
                for s in strokes {
                    let s: Vec<Point> = s.into_iter().map(|p| Point { r: p.r * 0.72, ..p }).collect();
                    ribbon(l, &s, Nib::Ball, 0.0, INK);
                }
            }
            let (top, end) = (if i == 0 { f.y } else { y - 34.0 }, y + step - 34.0);
            let c = colors[i];
            if *state == State::Wrong {
                let x = f.x - 11.0;
                l.fill(rect(x, top, 13.0, end - top), PAPER);
                l.fill(rect(x, top, bar, end - top), c);
                l.fill(rect(x, top, 13.0, bar.min(4.0)), c);
                l.fill(rect(x, end - bar.min(4.0), 13.0, bar.min(4.0)), c);
            } else {
                l.fill(rect(f.x, top, bar, end - top), c);
            }
        }
        let tab = if solved { colors[0] } else { INK };
        if solved {
            l.frame(f, bar.min(4.0), alpha(PAPER, 0.0), tab);
        }
        let t = rect(f.x, f.y, 38.0, 28.0);
        l.fill(t, tab);
        l.text_mid(&mut self.scene.text, Face::SemiBold, 15.0, t.x + 19.0, t.y + 20.0, PAPER, number);
        if !said.is_empty() {
            l.text(&mut self.scene.text, Face::Regular, 15.0, f.x + 58.0, f.bottom() - 10.0, PLUM, said);
        }
    }

    /// Every boxed question, the ones needing a look first.
    fn draw_questions(&mut self, c: &mut Column) {
        let mut all: Vec<(usize, usize, State)> = Vec::new();
        for (i, n) in self.notes.iter().enumerate().filter(|(_, n)| n.trashed.is_none() && !n.locked) {
            all.extend(
                n.alive()
                    .filter(|&q| !n.questions[q].auto)
                    .map(|q| (i, q, n.state(q))),
            );
        }
        let count = |s: State| all.iter().filter(|q| q.2 == s).count();
        let (solved, wrong) = (count(State::Right), count(State::Wrong));
        self.scene.ui.text(&mut self.scene.text, Face::SemiBold, 15.0, c.x + 4.0, c.y + 18.0, SOFT, "Your questions");
        c.y += 32.0;
        if all.is_empty() {
            let tip = line("None yet", "In a note, tap the box tool and drag around a question", End::Word(String::new()));
            return self.group(c, "", vec![tip]);
        }
        let w = (c.w - 24.0) / 3.0;
        let tiles = [(all.len(), "Boxed", TEXT), (solved, "Solved", self.mark(State::Right)), (wrong, "To fix", self.mark(State::Wrong))];
        for (i, (n, name, color)) in tiles.into_iter().enumerate() {
            let r = rect(c.x + i as f32 * (w + 12.0), c.y, w, 88.0);
            let l = &mut self.scene.ui;
            l.card(r, 16.0);
            l.text(&mut self.scene.text, Face::SemiBold, 34.0, r.x + 20.0, r.y + 46.0, color, &n.to_string());
            l.text(&mut self.scene.text, Face::Regular, 15.0, r.x + 20.0, r.y + 71.0, SOFT, name);
        }
        c.y += 100.0;
        // Solved ones need nothing more.
        let rank = |s: State| match s {
            State::Wrong => 0,
            State::Reading | State::DomainOnly => 1,
            State::Unread => 2,
            State::Right => 3,
        };
        all.sort_by_key(|q| rank(q.2));
        let lines: Vec<Line> = all
            .iter()
            .filter(|q| q.2 != State::Right)
            .take(5)
            .map(|&(i, q, s)| {
                let n = &self.notes[i];
                let sub = match s {
                    State::Wrong => "Has a mistake",
                    State::Reading => "Started",
                    State::DomainOnly => "True where both sides are defined",
                    _ => "Not checked",
                };
                Line { dot: Some(self.mark(s)), ..line(&format!("{}, question {}", n.name, n.number(q)), sub, End::Go(Hit::GoQuestion(i, q))) }
            })
            .collect();
        if lines.is_empty() {
            c.y += 16.0;
        } else {
            self.group(c, "", lines);
        }
    }
}

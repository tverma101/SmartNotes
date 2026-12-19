//! Desktop PDF files. Rendering and saving happen here; what the pages mean
//! is decided by `core`.
use smartnotes::app::{PdfProblem, SaveProblem, MAX_IMPORT_PAGES};
use smartnotes::store;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug)]
pub struct Opened {
    pub count: u64,
    pub total: u64,
    pub name: String,
    /// Proven text layers aligned with the rendered pages by index.
    /// Empty when the file has none (a scan, or an unprovable layer):
    /// the pages still import as pictures.
    pub layers: Vec<smartnotes::pdftext::ExtractedPage>,
}

/// Renders every page of `pdf` into the notes folder as page assets starting
/// at `first`, and reports how many rendered out of the source's total.
pub fn open_pdf(pdf: &Path, dir: &Path, first: u64) -> Result<Opened, PdfProblem> {
    let name = pdf.file_stem().and_then(|s| s.to_str()).filter(|s| !s.is_empty()).unwrap_or("Worksheet").to_owned();
    let total = page_count(pdf)?;
    if total == 0 {
        return Err(PdfProblem::Empty);
    }
    if total > MAX_IMPORT_PAGES {
        // Core reports the limit and refuses the request; do not render pages
        // that are certain to be discarded.
        return Ok(Opened {
            count: 0,
            total,
            name,
            layers: Vec::new(),
        });
    }
    let prefix = dir.join(format!(".smartnotes-{first}"));
    remove_prefix(&prefix);
    // Scale to the page width only: `-scale-to-y -1` keeps each page's own
    // aspect, so a landscape or legal page is never stretched to portrait.
    // `on_page` then fits and centres that render inside a page.
    let output = Command::new("pdftoppm")
        .args(["-png", "-scale-to-x", "1504", "-scale-to-y", "-1"])
        .arg(pdf)
        .arg(&prefix)
        .output()
        .map_err(command_problem)?;
    if !output.status.success() {
        remove_prefix(&prefix);
        return Err(PdfProblem::Unreadable);
    }
    let mut pages = page_files(&prefix);
    pages.sort_by_key(|path| page_number(path).unwrap_or(u64::MAX));
    if pages.is_empty() {
        remove_prefix(&prefix);
        return Err(PdfProblem::Unreadable);
    }
    let count = pages.len() as u64;
    for (k, page) in pages.into_iter().enumerate() {
        let id = first + k as u64;
        let Some(bitmap) = store::decode_png(&page) else {
            remove_prefix(&prefix);
            for j in 0..k {
                store::discard_picture(dir, first + j as u64);
            }
            return Err(PdfProblem::Keep);
        };
        let _ = fs::remove_file(&page);
        if store::save_picture_nosync_dir(dir, id, &store::on_page(&bitmap)).is_err() {
            remove_prefix(&prefix);
            for j in 0..=k {
                store::discard_picture(dir, first + j as u64);
            }
            return Err(PdfProblem::Keep);
        }
    }
    store::sync_dir(dir);
    remove_prefix(&prefix);
    // The born-digital text layer, extracted from the file itself. This
    // runs on the files thread; a file too large to hold simply offers
    // no premises, like a scan.
    let layers = match fs::metadata(pdf) {
        Ok(m) if m.len() <= 64 * 1024 * 1024 => fs::read(pdf)
            .map(|b| smartnotes::pdftext::extract(&b))
            .unwrap_or_default(),
        _ => Vec::new(),
    };
    Ok(Opened {
        count,
        total,
        name,
        layers,
    })
}

/// Copies a generated worksheet PDF to the destination the writer chose.
pub fn save_pdf(source: &Path, destination: &Path) -> Result<(), SaveProblem> {
    let destination = if destination.extension().is_none() { destination.with_extension("pdf") } else { destination.to_path_buf() };
    if !source.is_file() {
        return Err(SaveProblem::Gone);
    }
    if source == destination || (destination.exists() && fs::canonicalize(source).ok() == fs::canonicalize(&destination).ok()) {
        return Err(SaveProblem::SameName);
    }
    let parent = destination.parent().filter(|p| p.is_dir()).ok_or(SaveProblem::NoFolder)?;
    let file = destination.file_name().and_then(|s| s.to_str()).unwrap_or("worksheet.pdf");
    let temp = parent.join(format!(".{file}.{}.tmp", std::process::id()));
    let copied = fs::copy(source, &temp);
    let saved = copied.and_then(|_| fs::rename(&temp, &destination));
    if saved.is_err() {
        let _ = fs::remove_file(&temp);
        return Err(SaveProblem::Write);
    }
    Ok(())
}

fn command_problem(error: io::Error) -> PdfProblem {
    if error.kind() == io::ErrorKind::NotFound {
        PdfProblem::Tools
    } else {
        PdfProblem::Unreadable
    }
}

fn page_count(pdf: &Path) -> Result<u64, PdfProblem> {
    let output = Command::new("pdfinfo").arg(pdf).output().map_err(command_problem)?;
    if !output.status.success() {
        return Err(PdfProblem::Unreadable);
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .find_map(|line| line.strip_prefix("Pages:").and_then(|n| n.trim().parse().ok()))
        .ok_or(PdfProblem::Unreadable)
}

fn page_files(prefix: &Path) -> Vec<PathBuf> {
    let Some(dir) = prefix.parent() else { return Vec::new() };
    let Some(name) = prefix.file_name().and_then(|s| s.to_str()) else { return Vec::new() };
    let Ok(entries) = fs::read_dir(dir) else { return Vec::new() };
    entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.file_name().and_then(|s| s.to_str()).is_some_and(|s| s.starts_with(&format!("{name}-")) && s.ends_with(".png")))
        .collect()
}

fn page_number(path: &Path) -> Option<u64> {
    path.file_stem()?.to_str()?.rsplit('-').next()?.parse().ok()
}

fn remove_prefix(prefix: &Path) {
    for path in page_files(prefix) {
        let _ = fs::remove_file(path);
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use smartnotes::app::{App, Ask, Hit, PdfProblem, SaveProblem};
    use std::path::{Path, PathBuf};
    use std::sync::atomic::{AtomicU64, Ordering};

    static SERIAL: AtomicU64 = AtomicU64::new(0);

    fn temp(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "smartnotes-desktop-{name}-{}-{}",
            std::process::id(),
            SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    /// A real PDF with `pages` pages, made by the shared exporter.
    fn generated_pdf(dir: &Path, pages: usize) -> PathBuf {
        let mut app = App::load(1200.0, 750.0, 2.0, dir);
        app.new_note();
        for _ in 1..pages {
            app.tap(Hit::AddPage);
        }
        app.tap(Hit::Export);
        let from = match app.asks.last() {
            Some(Ask::Export(path, _)) => path.clone(),
            ask => panic!("expected an export, got {ask:?}"),
        };
        let path = dir.join("two-pages.pdf");
        std::fs::copy(from, &path).unwrap();
        path
    }

    fn note_with(app: &App, id: smartnotes::model::Id) -> &smartnotes::model::Note {
        app.notes.iter().find(|n| n.id == id).unwrap()
    }

    /// A minimal PDF with a red portrait page followed by a blue landscape
    /// page, so a renderer that swaps or drops pages cannot pass.
    fn colored_pdf(dir: &Path) -> PathBuf {
        let pages = [(300, 400, "1 0 0"), (400, 300, "0 0 1")];
        let mut objects = vec![
            "<< /Type /Catalog /Pages 2 0 R >>".to_string(),
            "<< /Type /Pages /Kids [3 0 R 4 0 R] /Count 2 >>".to_string(),
        ];
        for (i, (w, h, _)) in pages.iter().enumerate() {
            objects.push(format!("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {w} {h}] /Contents {} 0 R /Resources << >> >>", 5 + i));
        }
        for (w, h, color) in pages {
            let stream = format!("{color} rg\n0 0 {w} {h} re f\n");
            objects.push(format!("<< /Length {} >>\nstream\n{stream}endstream", stream.len()));
        }
        let mut pdf = b"%PDF-1.4\n".to_vec();
        let mut offsets = Vec::new();
        for (i, body) in objects.iter().enumerate() {
            offsets.push(pdf.len());
            pdf.extend(format!("{} 0 obj\n{body}\nendobj\n", i + 1).bytes());
        }
        let start = pdf.len();
        pdf.extend(format!("xref\n0 {}\n0000000000 65535 f \n", objects.len() + 1).bytes());
        for offset in offsets {
            pdf.extend(format!("{offset:010} 00000 n \n").bytes());
        }
        pdf.extend(format!("trailer\n<< /Size {} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n", objects.len() + 1).bytes());
        let path = dir.join("colored.pdf");
        std::fs::write(&path, pdf).unwrap();
        path
    }

    #[test]
    fn renders_each_page_in_order_at_page_size() {
        let dir = temp("pdf-render");
        let pdf = colored_pdf(&dir);
        let opened = open_pdf(&pdf, &dir, 40).unwrap();
        assert_eq!((opened.count, opened.total), (2, 2));
        assert_eq!(opened.name, "colored");
        for id in [40, 41] {
            assert_eq!(store::picture_size(&dir, id), Some(smartnotes::print::PAGE_PX));
        }
        let center = |id| {
            let b = store::picture(&dir, id).unwrap();
            let at = ((b.h / 2 * b.w + b.w / 2) * 4) as usize;
            [b.rgba[at], b.rgba[at + 1], b.rgba[at + 2]]
        };
        let red = center(40);
        assert!(red[0] > 200 && red[1] < 60 && red[2] < 60, "first page is red: {red:?}");
        let blue = center(41);
        assert!(blue[0] < 60 && blue[1] < 60 && blue[2] > 200, "second page is blue: {blue:?}");
        // The landscape page keeps its own aspect: fitted and centred, with
        // blank paper above and below, never stretched to portrait.
        let landscape = store::picture(&dir, 41).unwrap();
        let px = |b: &store::Bitmap, x: u32, y: u32| {
            let at = ((y * b.w + x) * 4) as usize;
            [b.rgba[at], b.rgba[at + 1], b.rgba[at + 2]]
        };
        let above = px(&landscape, landscape.w / 2, 60);
        assert!(above.iter().all(|c| *c > 200), "blank paper above the fitted landscape page: {above:?}");
        let below = px(&landscape, landscape.w / 2, landscape.h - 60);
        assert!(below.iter().all(|c| *c > 200), "blank paper below it: {below:?}");
        let portrait = store::picture(&dir, 40).unwrap();
        let top = px(&portrait, portrait.w / 2, 60);
        assert!(top[0] > 200 && top[1] < 60, "the portrait page fills its page: {top:?}");
        assert!(!std::fs::read_dir(&dir).unwrap().any(|e| e.unwrap().file_name().to_string_lossy().starts_with(".smartnotes-40")));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_rendered_pdf_imports_undoes_reopens_and_leaves_other_notes_alone() {
        let dir = temp("pdf-import");
        let pdf = generated_pdf(&dir, 2);
        let mut app = App::load(1200.0, 750.0, 2.0, &dir);
        app.new_note();
        let destination = app.note().unwrap().id;
        app.import_pdf();
        let first = match app.asks.last() {
            Some(Ask::Pdf(id)) => *id,
            ask => panic!("expected a PDF request, got {ask:?}"),
        };
        let opened = open_pdf(&pdf, &dir, first).unwrap();
        app.pdf_ready_with_text(
            first,
            opened.count,
            opened.total,
            &opened.name,
            &opened.layers,
        );
        assert_eq!(
            note_with(&app, destination)
                .pages
                .iter()
                .map(|p| p.back)
                .collect::<Vec<_>>(),
            vec![Some(first), Some(first + 1)]
        );
        app.undo();
        assert_eq!(note_with(&app, destination).pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None], "undo takes back both pages");
        app.redo();
        assert_eq!(note_with(&app, destination).pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(first), Some(first + 1)]);
        app.new_note();
        let other = app.note().unwrap().id;
        app.save();
        let reopened = App::load(1200.0, 750.0, 2.0, &dir);
        let again = reopened.notes.iter().find(|n| n.id == destination).unwrap();
        assert_eq!(again.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![Some(first), Some(first + 1)]);
        let untouched = reopened.notes.iter().find(|n| n.id == other).unwrap();
        assert_eq!(untouched.pages.iter().map(|p| p.back).collect::<Vec<_>>(), vec![None]);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn an_unreadable_pdf_is_refused_without_leaving_pages() {
        let dir = temp("pdf-bad");
        let pdf = dir.join("not-a-pdf.pdf");
        std::fs::write(&pdf, b"not a pdf").unwrap();
        assert_eq!(open_pdf(&pdf, &dir, 50).unwrap_err(), PdfProblem::Unreadable);
        assert_eq!(store::picture_size(&dir, 50), None);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn a_missing_save_folder_leaves_the_generated_pdf_intact() {
        let dir = temp("pdf-save-fail");
        let src = generated_pdf(&dir, 1);
        let before = std::fs::read(&src).unwrap();
        assert_eq!(save_pdf(&src, &dir.join("missing").join("worksheet.pdf")), Err(SaveProblem::NoFolder));
        assert_eq!(std::fs::read(&src).unwrap(), before);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn saving_over_the_generated_pdf_is_refused() {
        let dir = temp("pdf-save-same");
        let src = generated_pdf(&dir, 1);
        let before = std::fs::read(&src).unwrap();
        assert_eq!(save_pdf(&src, &src), Err(SaveProblem::SameName));
        assert_eq!(std::fs::read(&src).unwrap(), before);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn saving_copies_the_generated_pdf_and_cleans_its_temp_file() {
        let dir = temp("pdf-save");
        let src = generated_pdf(&dir, 1);
        let dest = dir.join("saved.pdf");
        save_pdf(&src, &dest).unwrap();
        assert_eq!(std::fs::read(&src).unwrap(), std::fs::read(&dest).unwrap());
        assert!(!std::fs::read_dir(&dir).unwrap().any(|e| e.unwrap().file_name().to_string_lossy().contains(".tmp")));
        std::fs::remove_dir_all(dir).unwrap();
    }
}

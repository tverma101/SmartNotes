package com.tverma101.smartnotes;

import android.content.ContentResolver;
import android.content.ContentValues;
import android.content.Context;
import android.database.Cursor;
import android.graphics.Bitmap;
import android.graphics.Color;
import android.graphics.ImageDecoder;
import android.graphics.Matrix;
import android.graphics.pdf.PdfRenderer;
import android.net.Uri;
import android.os.Environment;
import android.os.ParcelFileDescriptor;
import android.provider.MediaStore;
import android.provider.OpenableColumns;
import java.io.EOFException;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.file.StandardCopyOption;
import java.util.Arrays;
import java.util.Comparator;
import java.util.regex.Pattern;
import java.util.zip.ZipEntry;
import java.util.zip.ZipException;
import java.util.zip.ZipInputStream;
import java.util.zip.ZipOutputStream;

/** Pictures and PDFs, in and out of the notes folder. Not for the main thread. */
final class Files {
    /** A page, in pixels. Same shape as a page in model.rs. */
    private static final int PAGE_W = 1504, PAGE_H = 2000;
    private static final int LARGEST_PICTURE = 2000;
    /** Ids Rust sets aside for one PDF. */
    private static final int MOST_PAGES = 1000;
    /** The room one file takes at least, however small. */
    private static final int BLOCK = 4096;
    private static final Object RESTORE_LOCK = new Object();
    /** Whether a restore has begun since the app started, and so owns its folder. */
    private static boolean restored;

    private static final class NoRoom extends IOException {}

    static final class PrintJob {
        final String name;
        final File pdf;
        PrintJob(String name, File pdf) {
            this.name = name;
            this.pdf = pdf;
        }
    }

    /** What a backup holds: the library, the notes, their pictures and their recordings. */
    private static final Pattern KEPT = Pattern.compile("library\\.json|note-\\d+\\.bin|asset-\\d+\\.png|clip-\\d+\\.m4a");

    static void picture(Context c, Uri from, long id) {
        picture(c, ImageDecoder.createSource(c.getContentResolver(), from), id);
    }

    /** A photo the camera left in the out folder. */
    static void photo(Context c, long id) {
        File f = new File(Out.dir(c), "camera.jpg");
        picture(c, ImageDecoder.createSource(f), id);
        f.delete();
    }

    private static void picture(Context c, ImageDecoder.Source from, long id) {
        try {
            Bitmap b = ImageDecoder.decodeBitmap(from, (d, info, s) -> {
                d.setAllocator(ImageDecoder.ALLOCATOR_SOFTWARE);
                int w = info.getSize().getWidth(), h = info.getSize().getHeight();
                float k = Math.min(1f, LARGEST_PICTURE / (float) Math.max(w, h));
                d.setTargetSize(Math.max(1, Math.round(w * k)), Math.max(1, Math.round(h * k)));
            });
            png(c, b, id);
            Pad.done(Pad.PICTURE, id, 1);
        } catch (IOException | RuntimeException e) {
            c.getMainExecutor().execute(() -> toast(c, "That picture won't open"));
        }
    }

    static void pdf(Context c, Uri from, long first) {
        int n = 0;
        int total = -1;
        try (ParcelFileDescriptor f = c.getContentResolver().openFileDescriptor(from, "r");
                PdfRenderer pdf = new PdfRenderer(f)) {
            c.getMainExecutor().execute(() -> toast(c, "Opening PDF"));
            total = pdf.getPageCount();
            if (total > MOST_PAGES) {
                Pad.donePages(Pad.PDF, first, 0, total);
                return;
            }
            java.nio.file.Files.write(new File(c.getFilesDir(), "name-" + first + ".txt").toPath(), title(c, from).getBytes("UTF-8"));
            // The file's own bytes, for core's proven-text extraction.
            // Core decides what the text means; this shell only hands the
            // file over. Over the cap: no file, so no premises (a scan
            // behaves the same). The copy is deleted once read.
            try (InputStream in = c.getContentResolver().openInputStream(from)) {
                File copy = new File(c.getFilesDir(), "pdftext-" + first + ".bin");
                long copied = 0;
                try (OutputStream out = java.nio.file.Files.newOutputStream(copy.toPath())) {
                    byte[] buf = new byte[65536];
                    int r;
                    while ((r = in.read(buf)) > 0) {
                        copied += r;
                        if (copied > 64L * 1024 * 1024) break;
                        out.write(buf, 0, r);
                    }
                }
                if (copied > 64L * 1024 * 1024) copy.delete();
            } catch (IOException | RuntimeException e) {
                new File(c.getFilesDir(), "pdftext-" + first + ".bin").delete();
            }
            Bitmap b = Bitmap.createBitmap(PAGE_W, PAGE_H, Bitmap.Config.ARGB_8888);
            int pages = total;
            for (int i = 0; i < pages; i++) {
                try (PdfRenderer.Page p = pdf.openPage(i)) {
                    b.eraseColor(Color.WHITE);
                    float k = Math.min(PAGE_W / (float) p.getWidth(), PAGE_H / (float) p.getHeight());
                    Matrix m = new Matrix();
                    m.setScale(k, k);
                    m.postTranslate((PAGE_W - p.getWidth() * k) / 2, (PAGE_H - p.getHeight() * k) / 2);
                    p.render(b, null, m, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY);
                }
                png(c, b, first + i);
                n++;
            }
        } catch (IOException | RuntimeException e) {
            // Rust discards a partial import; with none, it says the file won't open.
        }
        Pad.donePages(Pad.PDF, first, n, total);
    }

    static void export(Context c, Uri to, long id) {
        File src = null;
        try {
            src = takeSource(c, id);
            try (InputStream in = java.nio.file.Files.newInputStream(src.toPath());
                    OutputStream out = c.getContentResolver().openOutputStream(to, "wt")) {
                if (out == null) throw new IOException("no output stream");
                copy(in, out);
                c.getMainExecutor().execute(() -> toast(c, "Saved"));
            }
        } catch (IOException | RuntimeException e) {
            c.getMainExecutor().execute(() -> toast(c, "Couldn't save the PDF"));
        } finally {
            if (src != null) src.delete();
        }
    }

    /** Cleans up handoff files and the transient export PDF when an export picker is cancelled. */
    static void dropExport(Context c, long id) {
        new File(c.getFilesDir(), "ask-name-" + id + ".txt").delete();
        new File(c.getFilesDir(), "ask-page-" + id + ".txt").delete();
        try {
            takeSource(c, id).delete();
        } catch (IOException ignored) {
        }
    }

    /** The PDF for this request, removing the ask-path handoff file once consumed. */
    static File takeSource(Context c, long id) throws IOException {
        File meta = new File(c.getFilesDir(), "ask-path-" + id + ".txt");
        try {
            String path = new String(java.nio.file.Files.readAllBytes(meta.toPath()), "UTF-8").trim();
            if (path.isEmpty()) throw new IOException("no export path");
            return new File(path);
        } finally {
            meta.delete();
        }
    }

    /** Prepares a PDF copy in cacheDir/out off the UI thread for printing, removing the transient export PDF. */
    static PrintJob preparePrint(Context c, long id) {
        String name = takeName(c, id);
        File src = null;
        try {
            src = takeSource(c, id);
            File pdf = new File(Out.dir(c), "print-" + id + ".pdf");
            java.nio.file.Files.copy(src.toPath(), pdf.toPath(), StandardCopyOption.REPLACE_EXISTING);
            return new PrintJob(name, pdf);
        } catch (IOException | RuntimeException e) {
            return null;
        } finally {
            if (src != null) src.delete();
        }
    }

    /** Copies the PDF where another app may read it, under the note's name. Null if it can't. */
    static String lend(Context c, long id) {
        String name = takeName(c, id);
        if (name.isEmpty()) name = "Note";
        // Each request has its own file, so a later share cannot replace this one.
        name += "-" + id + ".pdf";
        File src = null;
        try {
            src = takeSource(c, id);
            java.nio.file.Files.copy(src.toPath(), new File(Out.dir(c), name).toPath(), StandardCopyOption.REPLACE_EXISTING);
            return name;
        } catch (IOException e) {
            return null;
        } finally {
            if (src != null) src.delete();
        }
    }

    /** Puts one page of the PDF in the tablet's pictures. */
    static void shot(Context c, long id) {
        String name = takeName(c, id);
        int page = takePage(c, id);
        ContentResolver r = c.getContentResolver();
        Uri at = null;
        File src = null;
        try {
            src = takeSource(c, id);
            try (ParcelFileDescriptor f = ParcelFileDescriptor.open(src, ParcelFileDescriptor.MODE_READ_ONLY);
                    PdfRenderer pdf = new PdfRenderer(f)) {
                Bitmap b;
                try (PdfRenderer.Page p = pdf.openPage(Math.max(0, Math.min(page, pdf.getPageCount() - 1)))) {
                    float k = PAGE_W / (float) p.getWidth();
                    b = Bitmap.createBitmap(PAGE_W, Math.round(p.getHeight() * k), Bitmap.Config.ARGB_8888);
                    b.eraseColor(Color.WHITE);
                    Matrix m = new Matrix();
                    m.setScale(k, k);
                    p.render(b, null, m, PdfRenderer.Page.RENDER_MODE_FOR_DISPLAY);
                }
                ContentValues v = new ContentValues();
                v.put(MediaStore.Images.Media.DISPLAY_NAME, (name.isEmpty() ? "Note" : name) + ", page " + (page + 1) + ".png");
                v.put(MediaStore.Images.Media.MIME_TYPE, "image/png");
                v.put(MediaStore.Images.Media.RELATIVE_PATH, Environment.DIRECTORY_PICTURES + "/SmartNotes");
                v.put(MediaStore.Images.Media.IS_PENDING, 1);
                at = r.insert(MediaStore.Images.Media.getContentUri(MediaStore.VOLUME_EXTERNAL_PRIMARY), v);
                if (at == null) throw new IOException("no room");
                try (OutputStream out = r.openOutputStream(at)) {
                    if (out == null || !b.compress(Bitmap.CompressFormat.PNG, 100, out)) throw new IOException("not saved");
                }
                v.clear();
                v.put(MediaStore.Images.Media.IS_PENDING, 0);
                r.update(at, v, null, null);
                c.getMainExecutor().execute(() -> toast(c, "Saved to Pictures"));
            }
        } catch (IOException | RuntimeException e) {
            if (at != null) r.delete(at, null, null);
            c.getMainExecutor().execute(() -> toast(c, "Couldn't save the picture"));
        } finally {
            if (src != null) src.delete();
        }
    }

    /** Every note in one zip file. */
    static void backup(Context c, Uri to) {
        File[] all = c.getFilesDir().listFiles((d, n) -> KEPT.matcher(n).matches());
        try (OutputStream out = c.getContentResolver().openOutputStream(to, "wt"); ZipOutputStream z = new ZipOutputStream(out)) {
            if (all != null) {
                // The folders go first, then the writing: a backup cut off on
                // its way elsewhere then loses pictures or sound before those.
                Arrays.sort(all, Comparator.comparingInt((File f) -> f.getName().endsWith(".json") ? 0 : f.getName().endsWith(".bin") ? 1 : 2));
                for (File f : all) {
                    z.putNextEntry(new ZipEntry(f.getName()));
                    java.nio.file.Files.copy(f.toPath(), z);
                    z.closeEntry();
                }
            }
            z.finish();
            c.getMainExecutor().execute(() -> toast(c, "Backed up"));
        } catch (IOException | RuntimeException e) {
            c.getMainExecutor().execute(() -> toast(c, "Couldn't make the backup"));
        }
    }

    /** Unpacks a backup into a clean "restore" dir. A damaged one gives what could be read. */
    static void restore(Context c, Uri from) {
        synchronized (RESTORE_LOCK) {
            restored = true;
            File into = new File(c.getFilesDir(), "restore");
            ReaderDownload.deleteTree(into);
            boolean whole;
            try (InputStream in = c.getContentResolver().openInputStream(from)) {
                if (in == null) throw new IOException("no input stream");
                if (!into.mkdirs() && !into.isDirectory()) throw new IOException("no restore dir");
                // Rust copies the notes out of here, so a backup may take
                // half the free space. A crafted archive can't fill the rest.
                whole = unpack(in, into, c.getFilesDir().getUsableSpace() / 2);
                String[] got = into.list();
                if (!whole && (got == null || got.length == 0)) throw new IOException("nothing readable");
            } catch (IOException | RuntimeException e) {
                ReaderDownload.deleteTree(into);
                String why = e instanceof NoRoom ? "There isn't enough room to unpack that backup" : "Couldn't read that backup";
                c.getMainExecutor().execute(() -> toast(c, why));
                return;
            }
            Pad.done(Pad.RESTORE, 0, whole ? 1 : 0);
        }
    }

    /** Deletes what a restore cut short by the app closing left behind. Rust
     *  still reads the folder after a restore here, so then it stays. */
    static void sweepRestore(Context c) {
        synchronized (RESTORE_LOCK) {
            if (!restored) ReaderDownload.deleteTree(new File(c.getFilesDir(), "restore"));
        }
    }

    /** Unpacks a backup's own files, in at most this many bytes. False if it
     *  breaks off or is damaged part way; the files before that are kept. A
     *  backup that can't be read to its end just now, such as one in the
     *  cloud, is not damaged: that throws, and trying again gets all of it. */
    private static boolean unpack(InputStream in, File into, long room) throws IOException {
        byte[] buf = new byte[1 << 16];
        File dst = null;
        try (ZipInputStream z = new ZipInputStream(in)) {
            for (ZipEntry e; (e = z.getNextEntry()) != null; ) {
                if ((room -= BLOCK) < 0) throw new NoRoom();
                if (e.isDirectory() || !KEPT.matcher(e.getName()).matches()) continue;
                dst = new File(into, e.getName());
                try (OutputStream out = new FileOutputStream(dst)) {
                    for (int n; (n = z.read(buf)) > 0; ) {
                        if ((room -= n) < 0) throw new NoRoom();
                        try {
                            out.write(buf, 0, n);
                        } catch (IOException full) {
                            throw new NoRoom();
                        }
                    }
                }
                dst = null;
            }
            return true;
        } catch (EOFException | ZipException | RuntimeException e) {
            if (dst != null) dst.delete();
            return false;
        }
    }

    static void copy(InputStream in, OutputStream out) throws IOException {
        byte[] some = new byte[1 << 16];
        for (int n; (n = in.read(some)) > 0; ) out.write(some, 0, n);
    }

    /** The name for one export request, removing the ask-name handoff file once consumed. */
    static String takeName(Context c, long id) {
        File meta = new File(c.getFilesDir(), "ask-name-" + id + ".txt");
        try {
            byte[] b = java.nio.file.Files.readAllBytes(meta.toPath());
            return clean(new String(b, "UTF-8"));
        } catch (IOException e) {
            return "Note";
        } finally {
            meta.delete();
        }
    }

    private static String clean(String s) {
        return s.replaceAll("[/\\\\:*?\"<>|\\p{Cntrl}]", " ").trim();
    }

    private static int takePage(Context c, long id) {
        File meta = new File(c.getFilesDir(), "ask-page-" + id + ".txt");
        try {
            String s = new String(java.nio.file.Files.readAllBytes(meta.toPath()), "UTF-8").trim();
            return Integer.parseInt(s);
        } catch (IOException | NumberFormatException e) {
            return 0;
        } finally {
            meta.delete();
        }
    }

    private static String title(Context c, Uri from) {
        String[] want = {OpenableColumns.DISPLAY_NAME};
        try (Cursor q = c.getContentResolver().query(from, want, null, null, null)) {
            if (q != null && q.moveToFirst() && !q.isNull(0)) return q.getString(0).replaceAll("(?i)\\.pdf$", "");
        }
        return "";
    }

    private static void png(Context c, Bitmap b, long id) throws IOException {
        File at = new File(c.getFilesDir(), "asset-" + id + ".png");
        File part = File.createTempFile("part-", ".png", c.getCacheDir());
        try {
            try (OutputStream out = new FileOutputStream(part)) {
                if (!b.compress(Bitmap.CompressFormat.PNG, 100, out)) throw new IOException("not a picture");
            }
            java.nio.file.Files.move(part.toPath(), at.toPath(), StandardCopyOption.REPLACE_EXISTING);
        } finally {
            part.delete();
        }
    }

    private static void toast(Context c, String s) {
        android.widget.Toast.makeText(c, s, android.widget.Toast.LENGTH_SHORT).show();
    }
}

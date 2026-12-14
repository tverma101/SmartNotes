package com.tverma101.smartnotes;

import android.content.Context;
import android.system.ErrnoException;
import android.system.Os;
import android.util.Log;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.util.Arrays;

/**
 * The reader bundle build.sh can pack in the APK (assets/reader/), for a
 * copy that reads handwriting as soon as it is installed. Bytes only: the
 * files are laid out in a staging folder and offered to core like any other
 * bundle, and core checks them against its pins before it installs them.
 */
final class PackedReader {
    private static final String FROM = "reader";

    private PackedReader() {
    }

    private static File staging(Context c) {
        return new File(c.getFilesDir(), "reader-packed");
    }

    /**
     * Lays the packed bundle out and points Rust at it. False if there is
     * none, it is the one already installed, or it won't come out: an
     * installed reader then stays as it is.
     */
    static boolean unpack(Context c, File installed) {
        try {
            String[] names = c.getAssets().list(FROM);
            if (names == null || !Arrays.asList(names).contains("MANIFEST.json") || same(c, names, installed)) return false;
            sweep(c);
            File stage = staging(c);
            if (!stage.mkdirs()) throw new IOException("no staging folder");
            for (String name : names) {
                try (InputStream in = c.getAssets().open(FROM + "/" + name);
                        OutputStream out = new FileOutputStream(new File(stage, name))) {
                    Files.copy(in, out);
                }
            }
            Os.setenv("SMARTNOTES_READER_SRC_DIR", stage.getPath(), true);
            return true;
        } catch (IOException | ErrnoException e) {
            Log.w("SmartNotes", "the packed reader could not be unpacked", e);
            sweep(c);
            return false;
        }
    }

    /** The manifest names every file's digest, so equal manifests are equal bundles. */
    private static boolean same(Context c, String[] names, File installed) throws IOException {
        for (String name : names) {
            if (!new File(installed, name).isFile()) return false;
        }
        ByteArrayOutputStream packed = new ByteArrayOutputStream();
        try (InputStream in = c.getAssets().open(FROM + "/MANIFEST.json")) {
            Files.copy(in, packed);
        }
        return Arrays.equals(packed.toByteArray(), java.nio.file.Files.readAllBytes(new File(installed, "MANIFEST.json").toPath()));
    }

    static void sweep(Context c) {
        ReaderDownload.deleteTree(staging(c));
    }
}

package com.tverma101.smartnotes;

import android.content.Context;
import android.util.Log;
import org.json.JSONException;
import org.json.JSONObject;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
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
     * Lays the packed bundle out in staging and returns the staging folder.
     * Null if there is none, it is already intact in `installed`, or it won't
     * come out: an installed reader then stays as it is.
     */
    static File unpack(Context c, File installed) {
        try {
            String[] names = c.getAssets().list(FROM);
            if (names == null || !Arrays.asList(names).contains("MANIFEST.json") || same(c, names, installed)) return null;
            sweep(c);
            File stage = staging(c);
            if (!stage.mkdirs()) throw new IOException("no staging folder");
            for (String name : names) {
                try (InputStream in = c.getAssets().open(FROM + "/" + name);
                        OutputStream out = new FileOutputStream(new File(stage, name))) {
                    Files.copy(in, out);
                }
            }
            return stage;
        } catch (IOException e) {
            Log.w("SmartNotes", "the packed reader could not be unpacked", e);
            sweep(c);
            return null;
        }
    }

    /**
     * Verifies both MANIFEST.json equality and each installed file's SHA-256
     * digest (or exact bytes for files not listed in MANIFEST.json), so a
     * truncated or corrupted `.onnx` file on disk is re-unpacked from assets.
     */
    private static boolean same(Context c, String[] names, File installed) throws IOException {
        for (String name : names) {
            if (!new File(installed, name).isFile()) return false;
        }
        ByteArrayOutputStream packed = new ByteArrayOutputStream();
        try (InputStream in = c.getAssets().open(FROM + "/MANIFEST.json")) {
            Files.copy(in, packed);
        }
        byte[] packedManifest = packed.toByteArray();
        byte[] installedManifest = java.nio.file.Files.readAllBytes(new File(installed, "MANIFEST.json").toPath());
        if (!Arrays.equals(packedManifest, installedManifest)) return false;

        JSONObject filesObj;
        try {
            JSONObject manifest = new JSONObject(new String(packedManifest, StandardCharsets.UTF_8));
            filesObj = manifest.optJSONObject("files");
        } catch (JSONException e) {
            return false;
        }
        for (String name : names) {
            if ("MANIFEST.json".equals(name)) continue;
            File disk = new File(installed, name);
            JSONObject entry = filesObj == null ? null : filesObj.optJSONObject(name);
            String wantSha = entry == null ? null : entry.optString("sha256", "");
            if (wantSha != null && !wantSha.isEmpty()) {
                if (!wantSha.equalsIgnoreCase(sha256Hex(disk))) return false;
            } else {
                ByteArrayOutputStream assetBytes = new ByteArrayOutputStream();
                try (InputStream in = c.getAssets().open(FROM + "/" + name)) {
                    Files.copy(in, assetBytes);
                }
                if (!Arrays.equals(assetBytes.toByteArray(), java.nio.file.Files.readAllBytes(disk.toPath()))) {
                    return false;
                }
            }
        }
        return true;
    }

    private static String sha256Hex(File file) throws IOException {
        MessageDigest md;
        try {
            md = MessageDigest.getInstance("SHA-256");
        } catch (NoSuchAlgorithmException e) {
            throw new IOException(e);
        }
        byte[] buf = new byte[65536];
        try (InputStream in = new FileInputStream(file)) {
            for (int n; (n = in.read(buf)) > 0; ) {
                md.update(buf, 0, n);
            }
        }
        byte[] digest = md.digest();
        StringBuilder sb = new StringBuilder(digest.length * 2);
        for (byte b : digest) {
            sb.append(Character.forDigit((b >> 4) & 0xf, 16));
            sb.append(Character.forDigit(b & 0xf, 16));
        }
        return sb.toString();
    }

    static void sweep(Context c) {
        ReaderDownload.deleteTree(staging(c));
    }
}

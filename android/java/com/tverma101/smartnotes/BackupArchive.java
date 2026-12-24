package com.tverma101.smartnotes;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.file.StandardOpenOption;
import java.util.Enumeration;
import java.util.HashSet;
import java.util.regex.Pattern;
import java.util.zip.CRC32;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;

/** Checks a backup in private staging, independently of Android's picker. */
final class BackupArchive {
    private static final long MAX_BYTES = 512L * 1024 * 1024;
    private static final int MAX_ENTRIES = 10_000;
    // Compressed input is bounded too, including ZIP headers and directory.
    private static final long MAX_ARCHIVE = MAX_BYTES + 32L * 1024 * 1024;
    private static final Pattern KEPT = Pattern.compile("library\\.json|note-\\d+\\.bin|asset-\\d+\\.png|clip-\\d+\\.m4a");

    static boolean kept(String name) {
        return KEPT.matcher(name).matches();
    }

    /** The caller owns an empty private directory and removes it on any failure. */
    static void unpack(InputStream from, File into) throws IOException {
        unpack(from, into, MAX_ARCHIVE, MAX_BYTES, MAX_ENTRIES);
    }

    static void unpack(InputStream from, File into, long archiveLimit, long bytesLimit, int entriesLimit)
            throws IOException {
        File archive = new File(into, "archive.zip.part");
        byte[] buf = new byte[1 << 16];
        try {
            // ZipInputStream alone accepts a truncated/missing central directory.
            // Stage a bounded input before using ZipFile to validate it.
            try (OutputStream out = java.nio.file.Files.newOutputStream(archive.toPath(),
                    StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
                long total = 0;
                for (int n; (n = from.read(buf)) != -1; ) {
                    if (n == 0) throw new IOException("stalled backup stream");
                    if (n > archiveLimit - total) throw new IOException("backup file too large");
                    total += n;
                    out.write(buf, 0, n);
                }
            }
            try (ZipFile zip = new ZipFile(archive)) {
                if (zip.size() > entriesLimit) throw new IOException("too many backup entries");
                long total = 0;
                HashSet<String> seen = new HashSet<>();
                Enumeration<? extends ZipEntry> entries = zip.entries();
                while (entries.hasMoreElements()) {
                    ZipEntry entry = entries.nextElement();
                    if (!seen.add(entry.getName())) throw new IOException("duplicate backup entry");
                    // Count even entries we don't restore. Otherwise a skipped
                    // entry can inflate without using the restore byte budget.
                    if (entry.getSize() < 0 || entry.getSize() > bytesLimit - total) {
                        throw new IOException("backup too large");
                    }
                    boolean keep = !entry.isDirectory() && kept(entry.getName());
                    CRC32 crc = new CRC32();
                    long size = 0;
                    try (InputStream in = zip.getInputStream(entry);
                            OutputStream out = keep ? java.nio.file.Files.newOutputStream(new File(into, entry.getName()).toPath(),
                                    StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE) : null) {
                        for (int n; (n = in.read(buf)) != -1; ) {
                            if (n == 0) throw new IOException("stalled backup entry");
                            if (n > bytesLimit - total) throw new IOException("backup too large");
                            total += n;
                            size += n;
                            crc.update(buf, 0, n);
                            if (out != null) out.write(buf, 0, n);
                        }
                    }
                    if (size != entry.getSize() || crc.getValue() != entry.getCrc()) {
                        throw new IOException("damaged backup entry");
                    }
                }
                if (!new File(into, "library.json").isFile()) throw new IOException("no backup library");
            }
        } finally {
            java.nio.file.Files.deleteIfExists(archive.toPath());
        }
    }
}

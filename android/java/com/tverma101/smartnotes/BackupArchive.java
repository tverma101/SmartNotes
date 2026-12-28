package com.tverma101.smartnotes;

import java.io.File;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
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
    // ZipFile may allocate the central directory during open, before size()
    // is available. Our own ZIPs have at most 10k short entry names.
    private static final long MAX_DIRECTORY = 8L * 1024 * 1024;
    private static final Pattern KEPT = Pattern.compile("library\\.json|progress\\.json|note-\\d+\\.bin|asset-\\d+\\.png|clip-\\d+\\.m4a");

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
            checkDirectory(archive, entriesLimit);
            try (ZipFile zip = new ZipFile(archive)) {
                if (zip.size() > entriesLimit) throw new IOException("too many backup entries");
                long total = 0;
                int count = 0;
                HashSet<String> seen = new HashSet<>();
                boolean hasCommittedNote = false;
                Enumeration<? extends ZipEntry> entries = zip.entries();
                while (entries.hasMoreElements()) {
                    if (++count > entriesLimit) throw new IOException("too many backup entries");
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
                    if (keep && entry.getName().startsWith("note-")) hasCommittedNote = true;
                }
                // Older/recovery backups may have committed notes but no
                // library. Core checks their contents and screen PIN, if any.
                if (!hasCommittedNote && !new File(into, "library.json").isFile()) {
                    throw new IOException("no backup library or notes");
                }
            }
        } finally {
            java.nio.file.Files.deleteIfExists(archive.toPath());
        }
    }

    /** Bound the standard end-of-central-directory record before ZipFile opens.
     * The app's size/entry caps never require ZIP64 or a split archive. */
    private static void checkDirectory(File archive, int entriesLimit) throws IOException {
        try (RandomAccessFile in = new RandomAccessFile(archive, "r")) {
            long length = in.length();
            // EOCD is 22 bytes followed by at most a 65535-byte ZIP comment.
            byte[] tail = new byte[(int) Math.min(length, 22 + 65535)];
            in.seek(length - tail.length);
            in.readFully(tail);
            ByteBuffer b = ByteBuffer.wrap(tail).order(ByteOrder.LITTLE_ENDIAN);
            for (int at = tail.length - 22; at >= 0; at--) {
                if (b.getInt(at) != 0x06054b50
                        || Short.toUnsignedInt(b.getShort(at + 20)) != tail.length - at - 22) continue;
                int disk = Short.toUnsignedInt(b.getShort(at + 4));
                int startDisk = Short.toUnsignedInt(b.getShort(at + 6));
                int diskEntries = Short.toUnsignedInt(b.getShort(at + 8));
                int entries = Short.toUnsignedInt(b.getShort(at + 10));
                long size = Integer.toUnsignedLong(b.getInt(at + 12));
                long offset = Integer.toUnsignedLong(b.getInt(at + 16));
                long end = length - tail.length + at;
                if (disk != 0 || startDisk != 0 || diskEntries != entries
                        || entries > entriesLimit || size > MAX_DIRECTORY
                        || size < 46L * entries || offset + size != end) {
                    throw new IOException("unsupported or oversized backup directory");
                }
                return;
            }
            throw new IOException("missing backup directory");
        }
    }
}

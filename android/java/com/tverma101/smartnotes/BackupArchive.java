package com.tverma101.smartnotes;

import java.io.BufferedInputStream;
import java.io.DataInputStream;
import java.io.EOFException;
import java.io.File;
import java.io.FileInputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.nio.file.StandardOpenOption;
import java.util.Arrays;
import java.util.function.LongSupplier;
import java.util.regex.Pattern;
import java.util.zip.CRC32;
import java.util.zip.DataFormatException;
import java.util.zip.Inflater;

/** Checks a backup in private staging, independently of Android's picker.
 * It reads the ZIP directory itself: ZipFile holds all of it in memory and on
 * older Androids can't open the ZIP64 form a big backup needs, and
 * ZipInputStream never looks at it. */
final class BackupArchive {
    /** Free space a restore never eats into, so notes can still be saved. */
    private static final long KEEP_FREE = 32L * 1024 * 1024;
    /** Core reads a file whole. Those that aren't ours are only checked, and
     * share this much between them. */
    private static final long MAX_FILE = 512L * 1024 * 1024;
    private static final int MAX_ENTRIES = 1_000_000;
    // Only a crafted archive spends more than this on its list of files.
    private static final long MAX_DIRECTORY = 8L * 1024 * 1024;
    private static final int MAX_LISTING = 512;
    /** The room one file takes at least, however small. */
    private static final int BLOCK = 4096;
    /** Stands for a number that is in a ZIP64 record. */
    private static final long SENTINEL = 0xffffffffL;
    private static final Pattern KEPT = Pattern.compile("library\\.json|progress\\.json|note-\\d+\\.bin|asset-\\d+\\.png|clip-\\d+\\.m4a");

    static boolean kept(String name) {
        return KEPT.matcher(name).matches();
    }

    /** The backup may be sound, but there is no space to unpack it. */
    static final class NoRoom extends IOException {}

    /** The caller owns an empty private directory and removes it on any failure.
     * A backup has no size limit of its own, only the space there is. */
    static void unpack(InputStream from, File into) throws IOException {
        LongSupplier free = () -> into.getUsableSpace() - KEEP_FREE;
        long room = free.getAsLong();
        unpack(from, into, room, room, MAX_ENTRIES, free);
    }

    static void unpack(InputStream from, File into, long archiveLimit, long bytesLimit, int entriesLimit,
            LongSupplier free) throws IOException {
        File archive = new File(into, "archive.zip.part");
        Room room = new Room(free);
        try {
            // The directory is at the end, so the whole file comes first.
            try (OutputStream out = create(archive)) {
                byte[] buf = new byte[1 << 16];
                long total = 0;
                for (int n; (n = from.read(buf)) != -1; ) {
                    if (n == 0) throw new IOException("stalled backup stream");
                    if (n > archiveLimit - total) throw new NoRoom();
                    total += n;
                    room.take(n);
                    out.write(buf, 0, n);
                }
            }
            try (RandomAccessFile in = new RandomAccessFile(archive, "r")) {
                unpack(in, checkDirectory(in, entriesLimit), archive, into, bytesLimit, room);
            }
        } finally {
            java.nio.file.Files.deleteIfExists(archive.toPath());
        }
    }

    private static void unpack(RandomAccessFile in, Directory dir, File archive, File into, long bytesLimit, Room room)
            throws IOException {
        boolean hasCommittedNote = false;
        long total = 0, skipped = 0, packed = 0, read = 0;
        byte[] from = new byte[1 << 16], to = new byte[1 << 16];
        try (FileInputStream raw = new FileInputStream(archive);
                DataInputStream list = new DataInputStream(new BufferedInputStream(raw, 1 << 16))) {
            raw.getChannel().position(dir.offset);
            for (long i = 0; i < dir.entries; i++) {
                Entry e = new Entry(list);
                read += e.listed;
                // Entries that share data could inflate one archive forever.
                packed += e.packed;
                if (read > dir.size || e.packed > dir.offset || packed > dir.offset) throw new IOException("damaged backup directory");
                boolean keep = kept(e.name);
                if (!keep) skipped += Math.min(e.size, MAX_FILE);
                if (e.size > MAX_FILE || skipped > MAX_FILE) throw new IOException("backup entry too large");
                // Count even entries we don't restore. Otherwise a skipped
                // entry can inflate without using the restore byte budget.
                if (e.size > bytesLimit - total) throw new NoRoom();
                total += e.size;
                if (keep) {
                    room.take(BLOCK);
                    // This also refuses a second file of the same name.
                    try (OutputStream out = create(new File(into, e.name))) {
                        e.copy(in, dir.offset, out, room, from, to);
                    }
                    hasCommittedNote |= e.name.startsWith("note-");
                } else {
                    e.copy(in, dir.offset, null, room, from, to);
                }
            }
        }
        if (read != dir.size) throw new IOException("damaged backup directory");
        // Older/recovery backups may have committed notes but no
        // library. Core checks their contents and screen PIN, if any.
        if (!hasCommittedNote && !new File(into, "library.json").isFile()) {
            throw new IOException("no backup library or notes");
        }
    }

    private static OutputStream create(File f) throws IOException {
        return java.nio.file.Files.newOutputStream(f.toPath(), StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE);
    }

    /** What may still be written. Asks for the free space now and then, not for
     * every buffer. */
    private static final class Room {
        private static final long STEP = 4L * 1024 * 1024;
        private final LongSupplier free;
        private long left;

        Room(LongSupplier free) {
            this.free = free;
        }

        void take(int n) throws NoRoom {
            if (n > left) left = Math.min(free.getAsLong(), STEP);
            if (n > left) throw new NoRoom();
            left -= n;
        }
    }

    /** One file as the directory lists it. */
    private static final class Entry {
        final String name;
        final byte[] rawName;
        final int flags, method, crc;
        /** Bytes this takes in the directory. */
        final int listed;
        long packed, size, at;

        Entry(DataInputStream list) throws IOException {
            ByteBuffer b = little(list, 46);
            if (b.getInt(0) != 0x02014b50) throw new IOException("damaged backup directory");
            flags = b.getShort(8);
            method = b.getShort(10);
            crc = b.getInt(16);
            packed = Integer.toUnsignedLong(b.getInt(20));
            size = Integer.toUnsignedLong(b.getInt(24));
            at = Integer.toUnsignedLong(b.getInt(42));
            int extra = Short.toUnsignedInt(b.getShort(30)), comment = Short.toUnsignedInt(b.getShort(32));
            rawName = little(list, Short.toUnsignedInt(b.getShort(28))).array();
            // Our names are plain ASCII, the same in every encoding.
            name = new String(rawName, StandardCharsets.ISO_8859_1);
            ByteBuffer more = little(list, extra);
            little(list, comment);
            listed = 46 + rawName.length + extra + comment;
            if (size == SENTINEL || packed == SENTINEL || at == SENTINEL) zip64(more);
            if (size < 0 || packed < 0 || at < 0) throw new IOException("damaged backup directory");
        }

        /** Numbers past 4 GB are in the extra field, only those and in this order. */
        private void zip64(ByteBuffer more) throws IOException {
            while (more.remaining() >= 4) {
                int tag = more.getShort(), length = Short.toUnsignedInt(more.getShort());
                if (length > more.remaining()) break;
                if (tag != 1) {
                    more.position(more.position() + length);
                    continue;
                }
                more.limit(more.position() + length);
                if (size == SENTINEL && more.remaining() >= 8) size = more.getLong();
                if (packed == SENTINEL && more.remaining() >= 8) packed = more.getLong();
                if (at == SENTINEL && more.remaining() >= 8) at = more.getLong();
                break;
            }
        }

        /** Unpacks this file and checks it is just what the directory says. */
        void copy(RandomAccessFile in, long end, OutputStream out, Room room, byte[] from, byte[] to)
                throws IOException {
            if ((flags & 1) != 0 || (method != 0 && method != 8)) throw new IOException("unsupported backup entry");
            ByteBuffer local = read(in, at, 30);
            if (local.getInt(0) != 0x04034b50 || Short.toUnsignedInt(local.getShort(26)) != rawName.length
                    || !Arrays.equals(read(in, at + 30, rawName.length).array(), rawName)) {
                throw new IOException("damaged backup entry");
            }
            long data = at + 30 + rawName.length + Short.toUnsignedInt(local.getShort(28));
            if (packed > end - data) throw new IOException("damaged backup entry");
            in.seek(data);
            if (method == 0) to = from;
            CRC32 sum = new CRC32();
            long left = packed, made = 0;
            Inflater inflater = new Inflater(true);
            try {
                while (method == 0 ? left > 0 : !inflater.finished()) {
                    // What the last input still gives comes before more of it.
                    int n = method == 0 ? 0 : inflater.inflate(to);
                    if (n == 0 && !inflater.finished()) {
                        if (method == 8 && !inflater.needsInput()) throw new IOException("damaged backup entry");
                        n = in.read(from, 0, (int) Math.min(from.length, left));
                        if (n <= 0) throw new EOFException("damaged backup entry");
                        left -= n;
                        if (method == 8) {
                            inflater.setInput(from, 0, n);
                            continue;
                        }
                    }
                    if (n > size - made) throw new IOException("damaged backup entry");
                    made += n;
                    sum.update(to, 0, n);
                    if (out == null) continue;
                    room.take(n);
                    out.write(to, 0, n);
                }
                if (made != size || (int) sum.getValue() != crc || left != 0 || inflater.getRemaining() != 0) {
                    throw new IOException("damaged backup entry");
                }
            } catch (DataFormatException e) {
                throw new IOException("damaged backup entry", e);
            } finally {
                inflater.end();
            }
        }
    }

    private static final class Directory {
        final long entries, size, offset;

        Directory(long entries, long size, long offset) {
            this.entries = entries;
            this.size = size;
            this.offset = offset;
        }
    }

    /** Finds the archive's directory by its end record, which shows that the
     * whole file is here. Past 65,534 entries or 4 GB that is a ZIP64 one. */
    private static Directory checkDirectory(RandomAccessFile in, int entriesLimit) throws IOException {
        long length = in.length();
        // EOCD is 22 bytes followed by at most a 65535-byte ZIP comment.
        ByteBuffer b = read(in, length - Math.min(length, 22 + 65535), (int) Math.min(length, 22 + 65535));
        for (int at = b.capacity() - 22; at >= 0; at--) {
            if (b.getInt(at) != 0x06054b50
                    || Short.toUnsignedInt(b.getShort(at + 20)) != b.capacity() - at - 22) continue;
            int disk = Short.toUnsignedInt(b.getShort(at + 4));
            int startDisk = Short.toUnsignedInt(b.getShort(at + 6));
            int diskEntries = Short.toUnsignedInt(b.getShort(at + 8));
            long entries = Short.toUnsignedInt(b.getShort(at + 10));
            long size = Integer.toUnsignedLong(b.getInt(at + 12));
            long offset = Integer.toUnsignedLong(b.getInt(at + 16));
            long end = length - b.capacity() + at;
            if (disk != 0 || startDisk != 0 || diskEntries != entries) {
                throw new IOException("unsupported backup directory");
            }
            ByteBuffer locator = end < 20 ? null : read(in, end - 20, 20);
            boolean zip64 = locator != null && locator.getInt(0) == 0x07064b50;
            if (!zip64 && (entries == 0xffff || size == SENTINEL || offset == SENTINEL)) {
                throw new IOException("unsupported backup directory");
            }
            if (zip64) {
                // The real numbers are in a ZIP64 record, which this points to.
                long record = locator.getLong(8);
                ByteBuffer big = read(in, record, 56);
                if (locator.getInt(4) != 0 || locator.getInt(16) != 1
                        || big.getInt(0) != 0x06064b50 || big.getLong(4) != 44 || record + 56 != end - 20
                        || big.getInt(16) != 0 || big.getInt(20) != 0 || big.getLong(24) != big.getLong(32)) {
                    throw new IOException("unsupported backup directory");
                }
                entries = big.getLong(32);
                size = big.getLong(40);
                offset = big.getLong(48);
                end = record;
            }
            if (entries < 0 || entries > entriesLimit || size < 46L * entries
                    || size > Math.max(MAX_DIRECTORY, MAX_LISTING * entries)
                    || offset < 0 || offset != end - size) {
                throw new IOException("unsupported or oversized backup directory");
            }
            return new Directory(entries, size, offset);
        }
        throw new IOException("missing backup directory");
    }

    private static ByteBuffer read(RandomAccessFile in, long at, int count) throws IOException {
        if (at < 0 || at > in.length() - count) throw new IOException("backup directory out of range");
        byte[] b = new byte[count];
        in.seek(at);
        in.readFully(b);
        return ByteBuffer.wrap(b).order(ByteOrder.LITTLE_ENDIAN);
    }

    private static ByteBuffer little(DataInputStream in, int count) throws IOException {
        byte[] b = new byte[count];
        in.readFully(b);
        return ByteBuffer.wrap(b).order(ByteOrder.LITTLE_ENDIAN);
    }
}

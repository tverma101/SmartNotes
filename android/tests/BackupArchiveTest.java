package com.tverma101.smartnotes;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Comparator;
import java.util.zip.CRC32;
import java.util.zip.ZipEntry;
import java.util.zip.ZipOutputStream;

/** Actual production ZIP parser, no Android device or real notes. */
public final class BackupArchiveTest {
    private static byte[] bytes(String s) {
        return s.getBytes(StandardCharsets.UTF_8);
    }

    private static void require(boolean ok, String what) {
        if (!ok) throw new AssertionError(what);
    }

    private static byte[] zip(String... entries) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        try (ZipOutputStream zip = new ZipOutputStream(out)) {
            for (int i = 0; i < entries.length; i += 2) {
                ZipEntry e = new ZipEntry(entries[i]);
                byte[] data = bytes(entries[i + 1]);
                CRC32 crc = new CRC32();
                crc.update(data);
                // Stored here so the corruption fixture can change the data
                // without also changing its claimed size or valid directory.
                e.setMethod(ZipEntry.STORED);
                e.setSize(data.length);
                e.setCrc(crc.getValue());
                zip.putNextEntry(e);
                zip.write(data);
                zip.closeEntry();
            }
        }
        return out.toByteArray();
    }

    private static void replace(byte[] b, String target, String replacement) {
        byte[] a = bytes(target), r = bytes(replacement);
        require(a.length == r.length, "equal length fixture replacement");
        int count = 0;
        for (int i = 0; i <= b.length - a.length; i++) {
            int j = 0;
            while (j < a.length && b[i + j] == a[j]) j++;
            if (j == a.length) {
                System.arraycopy(r, 0, b, i, r.length);
                count++;
            }
        }
        require(count > 0, "fixture must change");
    }

    private static void remove(Path root) throws IOException {
        try (var paths = Files.walk(root)) {
            for (Path p : paths.sorted(Comparator.reverseOrder()).toArray(Path[]::new)) {
                Files.delete(p);
            }
        }
    }

    private static void unpack(InputStream from, Path stage, long raw, long bytes, int entries) throws IOException {
        BackupArchive.unpack(from, stage.toFile(), raw, bytes, entries, () -> Long.MAX_VALUE);
    }

    /** A backup as Files.backup writes it: deflated, sizes after the data. */
    private static byte[] written(int ignored, long size, String... names) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        try (ZipOutputStream z = new ZipOutputStream(out)) {
            z.putNextEntry(new ZipEntry("library.json"));
            z.write(bytes("{}"));
            z.closeEntry();
            for (int i = 0; i < ignored; i++) {
                z.putNextEntry(new ZipEntry("ignored-" + i));
                z.closeEntry();
            }
            byte[] some = new byte[1 << 16];
            for (String name : names) {
                z.putNextEntry(new ZipEntry(name));
                for (long left = size; left > 0; left -= some.length) z.write(some, 0, (int) Math.min(left, some.length));
                z.closeEntry();
            }
        }
        return out.toByteArray();
    }

    /** "library.json" listed with every number in a ZIP64 field. */
    private static byte[] zip64(long size) throws IOException {
        byte[] plain = zip("library.json", "{}");
        int list = 30 + 12 + 2, end = plain.length - 22, extra = 28;
        ByteBuffer b = ByteBuffer.allocate(plain.length + extra).order(ByteOrder.LITTLE_ENDIAN);
        b.put(plain, 0, end).putShort((short) 1).putShort((short) 24).putLong(size).putLong(2).putLong(0).put(plain, end, 22);
        b.putInt(list + 20, -1).putInt(list + 24, -1).putInt(list + 42, -1).putShort(list + 30, (short) extra);
        b.putInt(end + extra + 12, end - list + extra);
        return b.array();
    }

    private static void rejects(Path root, String label, InputStream from, long raw, long bytes, int entries)
            throws IOException {
        Path stage = Files.createDirectory(root.resolve("restore"));
        boolean failed = false;
        try {
            unpack(from, stage, raw, bytes, entries);
        } catch (IOException expected) {
            failed = true;
        } finally {
            require(!Files.exists(stage.resolve("archive.zip.part")), label + ": no raw staging copy");
            remove(stage);
        }
        require(failed, label + ": reject before handing to core");
        require(Files.readString(root.resolve("note-1.bin")).equals("keeper"), label + ": original untouched");
    }

    public static void main(String[] args) throws IOException {
        Path root = Files.createTempDirectory("synthetic-backup");
        try {
            Files.writeString(root.resolve("note-1.bin"), "keeper");
            byte[] normal = zip("library.json", "{}", "note-1.bin", "synthetic ink",
                    "../note-1.bin", "ignored", "clip-7.m4a", "sound", "progress.json", "{\"events\":[]}");
            Path stage = Files.createDirectory(root.resolve("restore"));
            unpack(new ByteArrayInputStream(normal), stage, 4096, 64, 10);
            require(Files.readString(stage.resolve("note-1.bin")).equals("synthetic ink"), "legacy note");
            require(Files.readString(stage.resolve("clip-7.m4a")).equals("sound"), "legacy recording");
            require(Files.readString(stage.resolve("progress.json")).equals("{\"events\":[]}"), "progress history kept");
            require(!Files.exists(stage.resolve("archive.zip.part")), "no raw archive left");
            require(Files.readString(root.resolve("note-1.bin")).equals("keeper"), "no path traversal");
            remove(stage);

            // The old zip writer uses DEFLATED and a data descriptor by
            // default. Check that format as well, including compressible junk.
            ByteArrayOutputStream compressed = new ByteArrayOutputStream();
            try (ZipOutputStream z = new ZipOutputStream(compressed)) {
                z.putNextEntry(new ZipEntry("library.json"));
                z.write(bytes("{}"));
                z.closeEntry();
                z.putNextEntry(new ZipEntry("ignored"));
                z.write(new byte[1024]);
                z.closeEntry();
            }
            stage = Files.createDirectory(root.resolve("restore"));
            unpack(new ByteArrayInputStream(compressed.toByteArray()), stage, 4096, 2048, 10);
            require(Files.readString(stage.resolve("library.json")).equals("{}"), "legacy deflated library");
            require(!Files.exists(stage.resolve("ignored")), "unknown entry not extracted");
            remove(stage);
            rejects(root, "skipped inflation", new ByteArrayInputStream(compressed.toByteArray()), 4096, 64, 10);
            rejects(root, "raw size", new ByteArrayInputStream(normal), normal.length - 1, 64, 10);
            rejects(root, "entry count", new ByteArrayInputStream(normal), 4096, 64, 3);
            // Huge central metadata fits the raw input limit but must be
            // rejected before ZipFile can allocate/read that directory.
            ByteArrayOutputStream metadata = new ByteArrayOutputStream();
            try (ZipOutputStream z = new ZipOutputStream(metadata)) {
                z.putNextEntry(new ZipEntry("library.json"));
                z.write(bytes("{}"));
                z.closeEntry();
                // Some JDKs limit the entire CEN record, including its
                // name and header, to 65535 bytes. Use legal comments
                // and enough entries to exceed the aggregate 8 MiB cap.
                for (int i = 0; i < 270; i++) {
                    ZipEntry e = new ZipEntry("ignored-" + i);
                    e.setComment("x".repeat(32768));
                    z.putNextEntry(e);
                    z.closeEntry();
                }
            }
            rejects(root, "large central directory", new ByteArrayInputStream(metadata.toByteArray()),
                    10L * 1024 * 1024, 64, 1000);

            rejects(root, "missing directory", new ByteArrayInputStream(Arrays.copyOf(normal, normal.length - 22)), 4096, 64, 10);
            byte[] badComment = normal.clone();
            badComment[badComment.length - 2] = 1; // declares a byte past EOF
            rejects(root, "truncated directory comment", new ByteArrayInputStream(badComment), 4096, 64, 10);
            byte[] badOffset = normal.clone();
            badOffset[badOffset.length - 6] ^= 1;
            rejects(root, "bad directory offset", new ByteArrayInputStream(badOffset), 4096, 64, 10);
            byte[] zip64 = normal.clone();
            Arrays.fill(zip64, zip64.length - 14, zip64.length - 10, (byte) 0xff);
            rejects(root, "ZIP64 entry sentinel", new ByteArrayInputStream(zip64), 4096, 64, 10);
            ByteArrayOutputStream commented = new ByteArrayOutputStream();
            try (ZipOutputStream z = new ZipOutputStream(commented)) {
                z.setComment("x".repeat(65535));
                z.putNextEntry(new ZipEntry("library.json"));
                z.write(bytes("{}"));
                z.closeEntry();
            }
            stage = Files.createDirectory(root.resolve("restore"));
            unpack(new ByteArrayInputStream(commented.toByteArray()), stage, 128 * 1024, 64, 10);
            require(Files.readString(stage.resolve("library.json")).equals("{}"), "valid maximum ZIP comment");
            remove(stage);

            byte[] damaged = normal.clone();
            replace(damaged, "synthetic ink", "different pen");
            rejects(root, "bad CRC", new ByteArrayInputStream(damaged), 4096, 64, 10);
            byte[] skipped = normal.clone();
            replace(skipped, "ignored", "changed");
            rejects(root, "skipped bad CRC", new ByteArrayInputStream(skipped), 4096, 64, 10);
            byte[] duplicate = zip("library.json", "{}", "note-1.bin", "a", "note-2.bin", "b");
            replace(duplicate, "note-2.bin", "note-1.bin");
            rejects(root, "duplicate entry", new ByteArrayInputStream(duplicate), 4096, 64, 10);
            // Note-only legacy recovery is allowed, but assets alone or a
            // filename that only resembles a note cannot trigger core.
            byte[] noteOnly = zip("note-1.bin", "synthetic note", "clip-2.m4a", "sound");
            stage = Files.createDirectory(root.resolve("restore"));
            unpack(new ByteArrayInputStream(noteOnly), stage, 4096, 64, 10);
            require(Files.readString(stage.resolve("note-1.bin")).equals("synthetic note"), "note-only recovery");
            require(Files.readString(stage.resolve("clip-2.m4a")).equals("sound"), "recovery clip");
            require(!Files.exists(stage.resolve("library.json")), "no fabricated library");
            remove(stage);
            rejects(root, "asset-only", new ByteArrayInputStream(zip("asset-1.png", "a", "clip-2.m4a", "b")), 4096, 64, 10);
            rejects(root, "not a committed note", new ByteArrayInputStream(zip("note-1.bin.new", "a", "note-2.bin/", "")), 4096, 64, 10);
            replace(noteOnly, "synthetic note", "synthetic nope");
            rejects(root, "damaged note-only", new ByteArrayInputStream(noteOnly), 4096, 64, 10);
            rejects(root, "interrupted input", new InputStream() {
                private boolean first = true;
                @Override public int read() throws IOException { throw new IOException("interrupted"); }
                @Override public int read(byte[] b, int offset, int len) throws IOException {
                    if (!first) throw new IOException("interrupted");
                    first = false;
                    System.arraycopy(normal, 0, b, offset, 8);
                    return 8;
                }
            }, 4096, 64, 10);

            // A big library's backup comes back: over 512 MB in one, and more
            // files than fit a plain ZIP directory in the other.
            long big = 300L * 1024 * 1024;
            stage = Files.createDirectory(root.resolve("restore"));
            BackupArchive.unpack(new ByteArrayInputStream(written(0, big, "clip-1.m4a", "clip-2.m4a")), stage.toFile());
            require(Files.size(stage.resolve("clip-1.m4a")) == big, "backup over 512 MB");
            require(Files.size(stage.resolve("clip-2.m4a")) == big, "all of a backup over 512 MB");
            remove(stage);
            byte[] many = written(70_000, 5, "note-9.bin");
            stage = Files.createDirectory(root.resolve("restore"));
            BackupArchive.unpack(new ByteArrayInputStream(many), stage.toFile());
            require(Files.size(stage.resolve("note-9.bin")) == 5, "backup of over 65,535 files");
            remove(stage);
            rejects(root, "ZIP64 entry count", new ByteArrayInputStream(many), many.length, 64, 70_001);
            rejects(root, "cut ZIP64 backup", new ByteArrayInputStream(Arrays.copyOf(many, many.length - 22)), many.length, 64, 80_000);
            // The locator ends 22 bytes before the end, the record 42.
            for (int back : new int[] {22 + 20, 22 + 12, 22 + 20 + 56, 22 + 20 + 24, 22 + 20 + 8}) {
                byte[] off = many.clone();
                off[off.length - back] ^= 1;
                rejects(root, "damaged ZIP64 record at -" + back, new ByteArrayInputStream(off), many.length, 64, 80_000);
            }

            // The directory must list just what the archive holds.
            for (int listed : new int[] {4, 6}) {
                byte[] wrong = normal.clone();
                wrong[wrong.length - 14] = wrong[wrong.length - 12] = (byte) listed;
                rejects(root, listed + " of 5 entries listed", new ByteArrayInputStream(wrong), 4096, 64, 10);
            }

            // Core reads each file whole, so one of them can't be that big.
            byte[] huge = written(0, 2 * big, "note-1.bin");
            rejects(root, "a 600 MB note", new ByteArrayInputStream(huge), huge.length, Long.MAX_VALUE, 10);
            byte[] junk = written(0, big, "ignored-a", "ignored-b");
            rejects(root, "600 MB of other files", new ByteArrayInputStream(junk), junk.length, Long.MAX_VALUE, 10);

            // The directory and the files must agree, name and size too.
            byte[] renamed = normal.clone();
            renamed[30 + "library.json".length() + 2 + 30 + 5] = '8';
            rejects(root, "note-1 listed, note-8 held", new ByteArrayInputStream(renamed), 4096, 64, 10);
            byte[] shorter = normal.clone();
            int first = shorter.length - 22 - Byte.toUnsignedInt(shorter[shorter.length - 10])
                    - (Byte.toUnsignedInt(shorter[shorter.length - 9]) << 8);
            shorter[first + 20] = shorter[first + 24] = 1;
            rejects(root, "library listed as 1 byte", new ByteArrayInputStream(shorter), 4096, 64, 10);
            byte[] locked = normal.clone();
            locked[first + 8] |= 1;
            rejects(root, "encrypted", new ByteArrayInputStream(locked), 4096, 64, 10);

            // Files that unpack to just about a buffer's worth.
            for (int size = 65530; size < 65600; size++) {
                stage = Files.createDirectory(root.resolve("restore"));
                unpack(new ByteArrayInputStream(written(0, size, "note-1.bin")), stage, 1 << 20, 1 << 20, 10);
                require(Files.size(stage.resolve("note-1.bin")) == size, "a note of " + size + " bytes");
                remove(stage);
            }

            // An entry whose numbers are in its ZIP64 field, as past 4 GB.
            for (long size : new long[] {2, 3, 1L << 33}) {
                stage = Files.createDirectory(root.resolve("restore"));
                boolean ok = true;
                try {
                    unpack(new ByteArrayInputStream(zip64(size)), stage, 4096, 64, 10);
                    require(Files.readString(stage.resolve("library.json")).equals("{}"), "ZIP64 entry");
                } catch (IOException e) {
                    ok = false;
                }
                require(ok == (size == 2), "ZIP64 entry of " + size + " bytes");
                remove(stage);
            }

            // Zips streamed by other tools, with stored data and the sizes
            // after it, are fine: the directory has the sizes.
            byte[] streamed = normal.clone();
            for (int i = 0; i < streamed.length - 30; i++) {
                if (streamed[i] == 'P' && streamed[i + 1] == 'K' && streamed[i + 2] == 3 && streamed[i + 3] == 4) {
                    streamed[i + 6] |= 8;
                    Arrays.fill(streamed, i + 14, i + 26, (byte) 0);
                }
            }
            stage = Files.createDirectory(root.resolve("restore"));
            unpack(new ByteArrayInputStream(streamed), stage, 4096, 64, 10);
            require(Files.readString(stage.resolve("clip-7.m4a")).equals("sound"), "streamed stored entry");
            remove(stage);

            // Running out of space is its own failure, on either copy.
            for (long room : new long[] {normal.length - 1, normal.length + 8}) {
                stage = Files.createDirectory(root.resolve("restore"));
                Path in = stage;
                boolean full = false;
                try {
                    BackupArchive.unpack(new ByteArrayInputStream(normal), in.toFile(), 4096, 64, 10, () -> {
                        try (var files = Files.list(in)) {
                            return room - files.mapToLong(f -> f.toFile().length()).sum();
                        } catch (IOException e) {
                            throw new AssertionError(e);
                        }
                    });
                } catch (BackupArchive.NoRoom expected) {
                    full = true;
                }
                require(full, "no room for " + room);
                require(!Files.exists(in.resolve("archive.zip.part")), "no raw copy left when full");
                remove(stage);
            }
            System.out.println("Backup archive validation: all synthetic cases passed");
        } finally {
            remove(root);
        }
    }
}

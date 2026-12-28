package com.tverma101.smartnotes;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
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

    private static void rejects(Path root, String label, InputStream from, long raw, long bytes, int entries)
            throws IOException {
        Path stage = Files.createDirectory(root.resolve("restore"));
        boolean failed = false;
        try {
            BackupArchive.unpack(from, stage.toFile(), raw, bytes, entries);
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
            BackupArchive.unpack(new ByteArrayInputStream(normal), stage.toFile(), 4096, 64, 10);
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
            BackupArchive.unpack(new ByteArrayInputStream(compressed.toByteArray()), stage.toFile(), 4096, 2048, 10);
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
            BackupArchive.unpack(new ByteArrayInputStream(commented.toByteArray()), stage.toFile(), 128 * 1024, 64, 10);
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
            BackupArchive.unpack(new ByteArrayInputStream(noteOnly), stage.toFile(), 4096, 64, 10);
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
            System.out.println("Backup archive validation: all synthetic cases passed");
        } finally {
            remove(root);
        }
    }
}

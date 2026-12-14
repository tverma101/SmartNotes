package com.tverma101.smartnotes;

import android.app.Activity;
import android.app.KeyguardManager;
import android.content.ActivityNotFoundException;
import android.content.ClipData;
import android.content.Intent;
import android.content.pm.ApplicationInfo;
import android.content.pm.PackageManager;
import android.content.res.Configuration;
import android.graphics.Insets;
import android.hardware.biometrics.BiometricManager.Authenticators;
import android.hardware.biometrics.BiometricPrompt;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.CancellationSignal;
import android.os.ParcelFileDescriptor;
import android.print.PageRange;
import android.print.PrintAttributes;
import android.print.PrintDocumentAdapter;
import android.print.PrintDocumentInfo;
import android.print.PrintManager;
import android.provider.MediaStore;
import android.system.ErrnoException;
import android.system.Os;
import android.view.WindowInsets;
import android.view.WindowInsetsController;
import android.view.WindowManager.LayoutParams;
import android.window.OnBackInvokedDispatcher;
import android.widget.FrameLayout;
import android.widget.Toast;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.time.LocalDate;
import java.util.TimeZone;
import java.util.concurrent.atomic.AtomicBoolean;

public final class Main extends Activity {
    /** The window on screen. Replies from Rust outlive any one of them. */
    private static volatile Main top;
    private static boolean listening;
    /** BASE in theme.rs, light and dimmed. */
    private static final int BASE = 0xfff6f6f5, DARK_BASE = 0xff171717;

    private Pad pad;
    private FrameLayout frame;

    @Override
    protected void onCreate(Bundle saved) {
        super.onCreate(saved);
        LayoutParams p = getWindow().getAttributes();
        p.layoutInDisplayCutoutMode = LayoutParams.LAYOUT_IN_DISPLAY_CUTOUT_MODE_ALWAYS;
        getWindow().setAttributes(p);
        getWindow().setDecorFitsSystemWindows(false);
        try {
            // Older builds handed the explainer key over as a plaintext
            // file, and a call killed mid-flight leaves its step and reply
            // files; sweep exactly those handoff names at startup.
            sweepExplainerHandoffs();
            Os.setenv("SMARTNOTES_DIR", getFilesDir().getPath(), true);
            // Only a test build may log what the reader read: one that is
            // debuggable, or that sits beside the app under its own id.
            boolean test = (getApplicationInfo().flags & ApplicationInfo.FLAG_DEBUGGABLE) != 0
                    || !getPackageName().equals("com.tverma101.smartnotes");
            Os.setenv("SMARTNOTES_CHATTY", test ? "1" : "0", true);
            int minutes = TimeZone.getDefault().getOffset(System.currentTimeMillis()) / 60000;
            Os.setenv("SMARTNOTES_TZ", Integer.toString(minutes), true);
            boolean camera = getPackageManager().hasSystemFeature(PackageManager.FEATURE_CAMERA_ANY)
                    && new Intent(MediaStore.ACTION_IMAGE_CAPTURE).resolveActivity(getPackageManager()) != null;
            Os.setenv("SMARTNOTES_CAMERA", camera ? "1" : "0", true);
            boolean secure = getSystemService(KeyguardManager.class).isDeviceSecure();
            Os.setenv("SMARTNOTES_SECURE", secure ? "1" : "0", true);
            // The explainer's plain settings for Rust; the key itself never
            // leaves the Keystore store in this process.
            Os.setenv("SMARTNOTES_EXPLAIN_URL", ExplainerKeys.setting(this, "base_url"), true);
            Os.setenv("SMARTNOTES_EXPLAIN_MODEL", ExplainerKeys.setting(this, "model"), true);
            Os.setenv("SMARTNOTES_EXPLAIN_KEY_SAVED", ExplainerKeys.hasKey(this) ? "1" : "0", true);
            // Whether this build carries a reader download address at all
            // (baked in by build.sh, never committed). Rust offers the
            // Settings download only when one is set.
            Os.setenv("SMARTNOTES_READER_URL_SET", ReaderUrl.BASE_URL.isEmpty() ? "0" : "1", true);
        } catch (ErrnoException e) {
            throw new IllegalStateException(e);
        }
        top = this;
        pad = new Pad(this);
        Pad.setContext(this);
        frame = new FrameLayout(this);
        frame.addView(pad);
        // The clock stays in view; the page runs under the gesture bar.
        frame.setOnApplyWindowInsetsListener((v, in) -> {
            Insets top = in.getInsets(WindowInsets.Type.statusBars() | WindowInsets.Type.displayCutout());
            Insets low = in.getInsets(WindowInsets.Type.tappableElement());
            v.setPadding(Math.max(top.left, low.left), top.top, Math.max(top.right, low.right), Math.max(top.bottom, low.bottom));
            return in;
        });
        setContentView(frame);
        // Predictive back: apps targeting Android 16 run on Android 16+
        // devices get system back animations and no onBackPressed call, so
        // back goes through this callback (the manifest opts in via
        // enableOnBackInvokedCallback). Same rule as onBackPressed below:
        // Rust takes the back, or the task steps aside. The callback API
        // needs Android 13; older devices keep using onBackPressed.
        if (Build.VERSION.SDK_INT >= 33) {
            getOnBackInvokedDispatcher().registerOnBackInvokedCallback(
                    OnBackInvokedDispatcher.PRIORITY_DEFAULT,
                    () -> {
                        if (!Pad.back()) moveTaskToBack(true);
                    });
        }
        getWindow().setStatusBarColor(0);
        getWindow().setNavigationBarColor(0);
        getWindow().setNavigationBarContrastEnforced(false);
        bars(false);
        Pad.night(night(getResources().getConfiguration()));
        pad.requestFocus();
        if (!listening) {
            listening = true;
            new Thread(Main::listen, "asks").start();
        }
        provisionReader();
        if (saved == null) handOver(getIntent());
    }

    /**
     * If this build carries libonnxruntime.so, hand Rust the bundle in
     * the app-specific external files dir (files/reader/), or else the
     * one packed in this APK (PackedReader), and the internal install
     * dir, off the UI thread. Core stages the import,
     * verifies it against the pinned manifest digests, and only then
     * swaps it in, so a partial or corrupt import keeps the last working
     * bundle; Java only passes the paths and the library. An absent
     * bundle simply leaves every line grey.
     */
    // Static and atomic: recreating this Activity must not start a
    // second import while the first still runs. Core serializes the
    // transaction again on its own lock; this guard also keeps the
    // process-wide SMARTNOTES_READER_* settings from interleaving.
    private static final AtomicBoolean provisioning = new AtomicBoolean(false);

    private void provisionReader() {
        File lib = new File(getApplicationInfo().nativeLibraryDir, "libonnxruntime.so");
        if (!lib.isFile() || !provisioning.compareAndSet(false, true)) return;
        new Thread(() -> {
            try {
                File ext = getExternalFilesDir(null);
                File src = ext == null ? null : new File(ext, "reader");
                File dst = new File(getFilesDir(), "reader");
                try {
                    Os.setenv("SMARTNOTES_READER_DIR", dst.getPath(), true);
                    Os.setenv("SMARTNOTES_READER_LIB", lib.getPath(), true);
                    Os.setenv("SMARTNOTES_READER_SRC_DIR", src == null ? "" : src.getPath(), true);
                } catch (ErrnoException e) {
                    throw new IllegalStateException(e);
                }
                // 0 installed, 1 no import offered, 2 refused (the
                // installed bundle stays), 3 failed, -1 no reader here.
                int provisioned = Pad.provisionReader();
                if (provisioned > 0 && PackedReader.unpack(this, dst)) {
                    provisioned = Pad.provisionReader();
                    PackedReader.sweep(this);
                }
                if (provisioned == 2) {
                    android.util.Log.w("SmartNotes", "reader bundle import refused; keeping the installed bundle");
                } else if (provisioned < 0 || provisioned > 1) {
                    android.util.Log.w("SmartNotes", "reader provisioning failed");
                }
                boolean ready = new File(dst, "encoder_int8.onnx").isFile()
                        && new File(dst, "decoder_step_int8.onnx").isFile();
                // loadReader reports the outcome on the AI page, including
                // the not-found note when nothing was provisioned.
                Pad.loadReader();
                if (!ready) android.util.Log.i("SmartNotes", "no reader bundle provisioned; lines stay grey");
            } catch (Exception e) {
                android.util.Log.w("SmartNotes", "reader provisioning failed", e);
            } finally {
                provisioning.set(false);
            }
        }, "reader-provision").start();
    }

    /** Deletes leftover explainer handoff files: `explain-save.json` from
     * older builds, plus `explain-{id}.json` and `explain-{id}-result.json`
     * from a call the process did not live to finish. Exact names only, so
     * no note file can ever be swept. */
    private void sweepExplainerHandoffs() {
        File[] files = getFilesDir().listFiles();
        if (files == null) return;
        for (File f : files) {
            if (isExplainerHandoff(f.getName())) f.delete();
        }
    }

    private static boolean isExplainerHandoff(String name) {
        if (name.equals("explain-save.json")) return true;
        if (!name.startsWith("explain-")) return false;
        String rest = name.substring("explain-".length());
        String digits;
        if (rest.endsWith("-result.json")) {
            digits = rest.substring(0, rest.length() - "-result.json".length());
        } else if (rest.endsWith(".json")) {
            digits = rest.substring(0, rest.length() - ".json".length());
        } else {
            return false;
        }
        if (digits.isEmpty()) return false;
        for (int i = 0; i < digits.length(); i++) {
            char c = digits.charAt(i);
            if (c < '0' || c > '9') return false;
        }
        return true;
    }

    /** A PDF handed over by another app, waiting for Rust to ask for it. */
    private static Uri incoming;

    @Override
    protected void onNewIntent(Intent i) {
        super.onNewIntent(i);
        handOver(i);
    }

    private void handOver(Intent i) {
        if (i == null) return;
        boolean send = Intent.ACTION_SEND.equals(i.getAction());
        if (!send && !Intent.ACTION_VIEW.equals(i.getAction())) return;
        Uri u = send ? i.getParcelableExtra(Intent.EXTRA_STREAM, Uri.class) : i.getData();
        if (u == null) return;
        String type = i.getType() != null ? i.getType() : getContentResolver().getType(u);
        if (!"application/pdf".equals(type)) return;
        incoming = u;
        Pad.worksheet();
    }

    private static void listen() {
        while (true) {
            long ask = Pad.next();
            Main m = top;
            m.runOnUiThread(() -> m.answer((int) (ask & 255), ask >> 8));
        }
    }

    private void answer(int what, long id) {
        switch (what) {
            case Pad.KEYBOARD:
                pad.type((int) id);
                break;
            case Pad.PICTURE:
                pick(what, id, new Intent(Intent.ACTION_OPEN_DOCUMENT).setType("image/*"));
                break;
            case Pad.PDF:
                if (incoming != null) {
                    Uri u = incoming;
                    incoming = null;
                    new Thread(() -> Files.pdf(this, u, id), "files").start();
                    break;
                }
                pick(what, id, new Intent(Intent.ACTION_OPEN_DOCUMENT).setType("application/pdf"));
                break;
            case Pad.EXPORT:
                pick(what, id, new Intent(Intent.ACTION_CREATE_DOCUMENT).setType("application/pdf")
                        .putExtra(Intent.EXTRA_TITLE, Files.name(this, id) + ".pdf"));
                break;
            case Pad.RECORD:
                if (checkSelfPermission("android.permission.RECORD_AUDIO") == PackageManager.PERMISSION_GRANTED) {
                    Sound.record(this, id);
                } else {
                    pendingRecord = id;
                    requestPermissions(new String[] {"android.permission.RECORD_AUDIO"}, what);
                }
                break;
            case Pad.STOP_RECORDING:
                pendingRecord = -1;
                Sound.stopRecording();
                break;
            case Pad.PLAY:
                Sound.play(this, id);
                break;
            case Pad.STOP_PLAYING:
                Sound.stopPlaying();
                break;
            case Pad.SHARE:
                share(id);
                break;
            case Pad.PRINT:
                print(id);
                break;
            case Pad.SHOT:
                new Thread(() -> Files.shot(this, id), "files").start();
                break;
            case Pad.CAMERA:
                camera(id);
                break;
            case Pad.BACKUP:
                pick(what, 0, new Intent(Intent.ACTION_CREATE_DOCUMENT).setType("application/zip")
                        .putExtra(Intent.EXTRA_TITLE, "SmartNotes backup " + LocalDate.now() + ".zip"));
                break;
            case Pad.RESTORE:
                pick(what, 0, new Intent(Intent.ACTION_OPEN_DOCUMENT).setType("application/zip"));
                break;
            case Pad.OWNER:
                owner();
                break;
            case Pad.AWAKE:
                if (id != 0) getWindow().addFlags(LayoutParams.FLAG_KEEP_SCREEN_ON);
                else getWindow().clearFlags(LayoutParams.FLAG_KEEP_SCREEN_ON);
                break;
            case Pad.DARK:
                bars(id != 0);
                break;
            case Pad.EXPLAIN:
                new Thread(() -> ExplainerHttp.post(this, id), "explainer").start();
                break;
            case Pad.READER_DOWNLOAD:
                ReaderDownload.start(this);
                break;
            case Pad.READER_CANCEL:
                ReaderDownload.cancel();
                break;
            case Pad.READER_ENABLED:
                Pad.setReaderEnabled(id != 0);
                break;
            case Pad.READER_DELETE:
                ReaderDownload.deleteReader(this);
                break;
            // Explainer saves no longer come this way: Rust hands them to
            // ExplainerKeys over JNI in memory (see Pad.setContext).
        }
    }

    // ---- the tablet's own things ----

    private static boolean night(Configuration c) {
        return (c.uiMode & Configuration.UI_MODE_NIGHT_MASK) == Configuration.UI_MODE_NIGHT_YES;
    }

    @Override
    public void onConfigurationChanged(Configuration c) {
        super.onConfigurationChanged(c);
        Pad.night(night(c));
    }

    /** Light icons on the clock and gesture bars over a dark app, dark ones over a light one. */
    private void bars(boolean on) {
        frame.setBackgroundColor(on ? DARK_BASE : BASE);
        int light = WindowInsetsController.APPEARANCE_LIGHT_STATUS_BARS | WindowInsetsController.APPEARANCE_LIGHT_NAVIGATION_BARS;
        getWindow().getInsetsController().setSystemBarsAppearance(on ? 0 : light, light);
    }

    private void share(long id) {
        new Thread(() -> {
            String name = Files.lend(this, id);
            runOnUiThread(() -> {
                if (name == null) {
                    toast("Couldn't share the PDF");
                    return;
                }
                Uri u = Out.uri(this, name);
                Intent send = new Intent(Intent.ACTION_SEND).setType("application/pdf").putExtra(Intent.EXTRA_STREAM, u)
                        .addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
                send.setClipData(ClipData.newRawUri(name, u));
                startActivity(Intent.createChooser(send, null));
            });
        }, "files").start();
    }

    private void print(long id) {
        String name = Files.name(this, id);
        File pdf = new File(Out.dir(this), "print-" + id + ".pdf");
        try {
            java.nio.file.Files.copy(Files.source(this, id).toPath(), pdf.toPath(), java.nio.file.StandardCopyOption.REPLACE_EXISTING);
        } catch (IOException e) {
            toast("Couldn't print");
            return;
        }
        getSystemService(PrintManager.class).print(name, new PrintDocumentAdapter() {
            @Override
            public void onLayout(PrintAttributes old, PrintAttributes now, CancellationSignal stop, LayoutResultCallback done, Bundle extras) {
                if (stop.isCanceled()) {
                    done.onLayoutCancelled();
                    return;
                }
                done.onLayoutFinished(new PrintDocumentInfo.Builder(name + ".pdf")
                        .setContentType(PrintDocumentInfo.CONTENT_TYPE_DOCUMENT).build(), !now.equals(old));
            }

            @Override
            public void onWrite(PageRange[] pages, ParcelFileDescriptor to, CancellationSignal stop, WriteResultCallback done) {
                try (InputStream in = java.nio.file.Files.newInputStream(pdf.toPath());
                        OutputStream out = new FileOutputStream(to.getFileDescriptor())) {
                    Files.copy(in, out);
                    done.onWriteFinished(new PageRange[] {PageRange.ALL_PAGES});
                } catch (IOException e) {
                    done.onWriteFailed(e.getMessage());
                }
            }
        }, null);
    }

    private void camera(long id) {
        File f = new File(Out.dir(this), "camera.jpg");
        f.delete();
        Uri u = Out.uri(this, f.getName());
        Intent i = new Intent(MediaStore.ACTION_IMAGE_CAPTURE).putExtra(MediaStore.EXTRA_OUTPUT, u)
                .addFlags(Intent.FLAG_GRANT_WRITE_URI_PERMISSION | Intent.FLAG_GRANT_READ_URI_PERMISSION);
        i.setClipData(ClipData.newRawUri("", u));
        picking = id;
        try {
            startActivityForResult(i, Pad.CAMERA);
        } catch (ActivityNotFoundException e) {
            toast("There's no camera app");
        }
    }

    /** Checks it's really them with the tablet's own lock, for a forgotten PIN. */
    private void owner() {
        if (!getSystemService(KeyguardManager.class).isDeviceSecure()) {
            toast("Set a screen lock on your tablet first");
            return;
        }
        new BiometricPrompt.Builder(this)
                .setTitle("Forgot your PIN?")
                .setSubtitle("Unlock with your tablet's own lock to choose a new one")
                .setAllowedAuthenticators(Authenticators.BIOMETRIC_WEAK | Authenticators.DEVICE_CREDENTIAL)
                .build()
                .authenticate(new CancellationSignal(), getMainExecutor(), new BiometricPrompt.AuthenticationCallback() {
                    @Override
                    public void onAuthenticationSucceeded(BiometricPrompt.AuthenticationResult r) {
                        Pad.done(Pad.OWNER, 0, 0);
                    }
                });
    }

    private void toast(String s) {
        Toast.makeText(this, s, Toast.LENGTH_SHORT).show();
    }

    // ---- choosing files ----

    private long picking;
    /** The recording waiting for a yes to the microphone. Static, so a new
     * window still has it; gone with the process, as Rust's side of it is. */
    private static long pendingRecord = -1;

    private void pick(int what, long id, Intent i) {
        picking = id;
        try {
            startActivityForResult(i.addCategory(Intent.CATEGORY_OPENABLE), what);
        } catch (ActivityNotFoundException e) {
            toast("There's no app to choose files with");
            if (what == Pad.PDF) Pad.cancelled(what, id);
        }
    }

    @Override
    protected void onSaveInstanceState(Bundle b) {
        super.onSaveInstanceState(b);
        b.putLong("picking", picking);
    }

    @Override
    protected void onRestoreInstanceState(Bundle b) {
        super.onRestoreInstanceState(b);
        picking = b.getLong("picking");
    }

    @Override
    public void onRequestPermissionsResult(int what, String[] permissions, int[] grants) {
        super.onRequestPermissionsResult(what, permissions, grants);
        if (what != Pad.RECORD) return;
        long id = pendingRecord;
        pendingRecord = -1;
        if (id < 0) return;
        if (grants.length > 0 && grants[0] == PackageManager.PERMISSION_GRANTED) {
            Sound.record(this, id);
        } else {
            Pad.done(Pad.RECORD, id, 0);
        }
    }

    @Override
    protected void onActivityResult(int what, int result, Intent data) {
        long id = picking;
        if (what == Pad.CAMERA) {
            // The photo is where we said to put it, so there's no Uri back.
            if (result == RESULT_OK) new Thread(() -> Files.photo(this, id), "files").start();
            return;
        }
        Uri from = data == null ? null : data.getData();
        if (result != RESULT_OK || from == null) {
            if (what == Pad.PDF || what == Pad.EXPORT) Pad.cancelled(what, id);
            return;
        }
        new Thread(() -> {
            if (what == Pad.PICTURE) Files.picture(this, from, id);
            if (what == Pad.PDF) Files.pdf(this, from, id);
            if (what == Pad.EXPORT) Files.export(this, from, id);
            if (what == Pad.BACKUP) Files.backup(this, from);
            if (what == Pad.RESTORE) Files.restore(this, from);
        }, "files").start();
    }

    // ---- the window ----

    @Override
    protected void onPause() {
        Pad.save();
        super.onPause();
    }

    @Override
    protected void onResume() {
        super.onResume();
        Pad.show();
    }

    @Override
    protected void onStop() {
        Sound.stopPlaying();
        Pad.done(Pad.PLAY, 0, 0);
        super.onStop();
    }

    // Pre-Android 13 path (and key events there): on Android 13+ with the
    // manifest opt-in the OnBackInvokedCallback registered in onCreate
    // takes the back instead, and this is not called.
    @Override
    public void onBackPressed() {
        if (!Pad.back()) moveTaskToBack(true);
    }
}

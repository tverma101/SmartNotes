package com.tverma101.smartnotes;

import android.content.Context;
import android.os.SystemClock;
import android.text.InputType;
import android.text.TextUtils;
import android.view.InputDevice;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.Surface;
import android.view.SurfaceHolder;
import android.view.SurfaceView;
import android.view.WindowInsets;
import android.view.inputmethod.BaseInputConnection;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputConnection;
import android.view.inputmethod.InputMethodManager;

/** The whole window. Hands the screen and every pen sample to Rust. */
final class Pad extends SurfaceView implements SurfaceHolder.Callback {
    static {
        System.loadLibrary("smartnotes");
    }

    private static final int FINGER = 0, PEN = 1, ERASER = 2, MOUSE = 3, BUTTON = 4;
    private static final int DOWN = 0, MOVE = 1, UP = 2, CANCEL = 3;

    static native void configure(String dir, boolean chatty, int tzMinutes, boolean camera,
                                 boolean secure, String explainUrl, String explainModel,
                                 boolean explainKeySaved, boolean readerUrlSet,
                                 String readerDir, String readerLib);
    static native void setTimezone(int tzMinutes);
    static native void surface(Surface s, int w, int h, float density);
    static native void gone();
    static native void touch(int id, int kind, int phase, float x, float y, float pressure, float age);
    static native void hover();
    /** Opens the provisioned line reader bundle using paths configured in Rust. */
    static native void loadReader();
    /** Stages, verifies and installs the offered reader bundle into dstDir. Returns 0 installed, 1 no import, 2 refused, 3 failed, -1 no reader in this build. */
    static native int provisionReader(String srcDir, String dstDir);
    /** Synchronously disables the reader and waits for it to drop its ONNX session. */
    static native void dropReader();
    /** Download progress for the opt-in reader, whole percent. */
    static native void readerProgress(int percent);
    /** How the reader download ended: 0 installed, 1 failed, 2 cancelled. */
    static native void readerDownloadDone(int code, String message);
    /** Turns the reader worker on or off, releasing its session when off. */
    static native void setReaderEnabled(boolean on);
    static native boolean back();
    static native boolean escape();
    /** Going out of view. Waits until everything is on disk. */
    static native void save();
    static native void show();
    /** A PDF came from another app; Rust will ask for it as a PDF. */
    static native void worksheet();
    static native void night(boolean on);
    static native void key(int c);
    static native void done(int what, long id, int count);
    /** Consumes validated restore staging before releasing the file worker. */
    static native boolean restored();
    /** A worksheet import's rendered pages and its source's total page count. */
    static native void donePages(int what, long id, int count, int total);
    /** A picker was dismissed without a file. */
    static native void cancelled(int what, long id);
    /** An online explainer reply is ready in its result file. */
    static native void explained(long id);
    /** Rust keeps the application context to hand explainer saves over JNI in memory. */
    static native void setContext(Context c);
    /** Waits for the next ask, writing [what, full 64-bit id] into out[0..1]. */
    static native boolean nextAsk(long[] out);

    // Both directions. lib.rs has the same numbers.
    static final int KEYBOARD = 1, PICTURE = 2, PDF = 3, EXPORT = 4;
    static final int RECORD = 5, STOP_RECORDING = 6, PLAY = 7, STOP_PLAYING = 8;
    static final int SHARE = 9, PRINT = 10, SHOT = 11, CAMERA = 12, BACKUP = 13, RESTORE = 14;
    static final int OWNER = 15, AWAKE = 16, DARK = 17;
    static final int EXPLAIN = 18, EXPLAIN_SAVE = 19;
    static final int READER_DOWNLOAD = 20, READER_CANCEL = 21, READER_ENABLED = 22, READER_DELETE = 23, FULL = 24;

    private static final int BACKSPACE = 8;

    private float density;
    private boolean typing, keyboard, literal, address;
    /** What has been typed since the keyboard opened, so it can guess the next word. */
    private final StringBuilder typed = new StringBuilder();

    Pad(Context c) {
        super(c);
        density = getResources().getDisplayMetrics().density;
        getHolder().addCallback(this);
        setFocusable(true);
        setFocusableInTouchMode(true);
        setOnApplyWindowInsetsListener((v, in) -> {
            boolean up = in.isVisible(WindowInsets.Type.ime());
            if (keyboard && !up && typing) done(KEYBOARD, 0, 0);
            keyboard = up;
            return in;
        });
    }

    // ---- typing ----

    /** 0 off, 1 words, 2 taken literally (an equation), 3 an address or a key. lib.rs has the same numbers. */
    void type(int keys) {
        InputMethodManager m = getContext().getSystemService(InputMethodManager.class);
        boolean on = keys != 0;
        typing = on;
        literal = keys == 2;
        address = keys == 3;
        typed.setLength(0);
        if (on) {
            requestFocus();
            m.restartInput(this);
            m.showSoftInput(this, 0);
        } else {
            m.hideSoftInputFromWindow(getWindowToken(), 0);
            m.restartInput(this);
        }
    }

    @Override
    public boolean onCheckIsTextEditor() {
        return typing;
    }

    private void press(int c) {
        key(c);
        if (c == BACKSPACE) {
            int n = typed.length();
            if (n > 0) typed.setLength(typed.offsetByCodePoints(n, -1));
        } else {
            typed.appendCodePoint(c);
        }
    }

    @Override
    public InputConnection onCreateInputConnection(EditorInfo e) {
        if (!typing) return null;
        if (literal) {
            // Keyboards honour the visible-password variation where they
            // ignore NO_SUGGESTIONS alone: no suggestion strip, no corrections.
            e.inputType = InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_VISIBLE_PASSWORD
                    | InputType.TYPE_TEXT_FLAG_NO_SUGGESTIONS;
            e.initialCapsMode = 0;
        } else if (address) {
            // Not a password variation: keyboards may put their clipboard
            // away for those, and it is the only way to paste a key here.
            e.inputType = InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_VARIATION_URI
                    | InputType.TYPE_TEXT_FLAG_NO_SUGGESTIONS;
            e.initialCapsMode = 0;
        } else {
            e.inputType = InputType.TYPE_CLASS_TEXT | InputType.TYPE_TEXT_FLAG_CAP_SENTENCES
                    | InputType.TYPE_TEXT_FLAG_MULTI_LINE | InputType.TYPE_TEXT_FLAG_AUTO_CORRECT;
            e.initialCapsMode = TextUtils.CAP_MODE_SENTENCES;
        }
        e.imeOptions = EditorInfo.IME_FLAG_NO_EXTRACT_UI | EditorInfo.IME_FLAG_NO_FULLSCREEN;
        if (address) e.imeOptions |= EditorInfo.IME_FLAG_NO_PERSONALIZED_LEARNING;
        return new BaseInputConnection(this, false) {
            /** The word still being guessed at. */
            private String word = "";

            private void put(String s) {
                int same = 0;
                while (same < s.length() && same < word.length() && s.charAt(same) == word.charAt(same)) same++;
                if (same > 0 && Character.isHighSurrogate(s.charAt(same - 1))) same--;
                String old = word.substring(same);
                for (int i = old.codePointCount(0, old.length()); i > 0; i--) press(BACKSPACE);
                s.substring(same).codePoints().forEach(Pad.this::press);
                word = s;
            }

            @Override
            public boolean setComposingText(CharSequence s, int at) {
                put(s.toString());
                return true;
            }

            @Override
            public boolean commitText(CharSequence s, int at) {
                put(s.toString());
                word = "";
                return true;
            }

            @Override
            public boolean finishComposingText() {
                word = "";
                return true;
            }

            /** Going back into a finished word to change it. */
            @Override
            public boolean setComposingRegion(int from, int to) {
                if (from < 0 || from > to || to != typed.length()) return false;
                word = typed.substring(from);
                return true;
            }

            @Override
            public boolean deleteSurroundingText(int before, int after) {
                finishComposingText();
                if (before <= 0) return true;
                int len = typed.length();
                int count;
                if (len > 0) {
                    int start = Math.max(0, len - before);
                    // Avoid splitting a UTF-16 surrogate pair at the boundary.
                    if (start > 0 && start < len && Character.isLowSurrogate(typed.charAt(start))) {
                        start--;
                    }
                    count = typed.codePointCount(start, len);
                } else {
                    count = before;
                }
                for (int i = 0; i < count; i++) press(BACKSPACE);
                return true;
            }

            @Override
            public boolean deleteSurroundingTextInCodePoints(int before, int after) {
                finishComposingText();
                for (int i = 0; i < before; i++) press(BACKSPACE);
                return true;
            }

            @Override
            public CharSequence getTextBeforeCursor(int n, int flags) {
                return typed.substring(Math.max(0, typed.length() - n));
            }

            @Override
            public CharSequence getTextAfterCursor(int n, int flags) {
                return "";
            }

            @Override
            public CharSequence getSelectedText(int flags) {
                return null;
            }

            @Override
            public int getCursorCapsMode(int modes) {
                return TextUtils.getCapsMode(typed, typed.length(), modes);
            }

            @Override
            public boolean performEditorAction(int action) {
                press('\n');
                return true;
            }
        };
    }

    @Override
    public boolean onKeyDown(int code, KeyEvent e) {
        if (code == KeyEvent.KEYCODE_ESCAPE) {
            if (e.getRepeatCount() == 0 && escape()) return true;
            return super.onKeyDown(code, e);
        }
        if (!typing) return super.onKeyDown(code, e);
        switch (code) {
            case KeyEvent.KEYCODE_DEL:
                press(BACKSPACE);
                return true;
            case KeyEvent.KEYCODE_ENTER:
            case KeyEvent.KEYCODE_NUMPAD_ENTER:
                press('\n');
                return true;
            default:
                int c = e.getUnicodeChar();
                if (c <= 0) return super.onKeyDown(code, e);
                press(c);
                return true;
        }
    }

    // ---- the screen and the pen ----

    void refreshDensity() {
        float next = getResources().getDisplayMetrics().density;
        if (next > 0f && next != density) {
            density = next;
            Surface s = getHolder().getSurface();
            if (s != null && s.isValid() && getWidth() > 0 && getHeight() > 0) {
                surface(s, getWidth(), getHeight(), density);
            }
        }
    }

    @Override
    public void surfaceCreated(SurfaceHolder h) {}

    @Override
    public void surfaceChanged(SurfaceHolder h, int format, int w, int hh) {
        density = getResources().getDisplayMetrics().density;
        h.getSurface().setFrameRate(120f, Surface.FRAME_RATE_COMPATIBILITY_DEFAULT);
        surface(h.getSurface(), w, hh, density);
    }

    @Override
    public void surfaceDestroyed(SurfaceHolder h) {
        gone();
    }

    private static int kind(MotionEvent e, int i) {
        switch (e.getToolType(i)) {
            case MotionEvent.TOOL_TYPE_STYLUS:
                // What the button does is a setting, so Rust decides.
                return (e.getButtonState() & MotionEvent.BUTTON_STYLUS_PRIMARY) != 0 ? BUTTON : PEN;
            case MotionEvent.TOOL_TYPE_ERASER:
                return ERASER;
            case MotionEvent.TOOL_TYPE_MOUSE:
                return MOUSE;
            default:
                return FINGER;
        }
    }

    @Override
    public boolean onTouchEvent(MotionEvent e) {
        int action = e.getActionMasked();
        // Samsung renumbers these while the S Pen button is held.
        if (action >= 211 && action <= 214) action -= 211;
        int at = e.getActionIndex();
        switch (action) {
            case MotionEvent.ACTION_DOWN:
                // Every sample as it happens, not one batch per screen refresh.
                requestUnbufferedDispatch(e);
                // fall through
            case MotionEvent.ACTION_POINTER_DOWN:
                send(e, at, DOWN);
                break;
            case MotionEvent.ACTION_MOVE:
                for (int h = 0; h < e.getHistorySize(); h++) {
                    float age = (SystemClock.uptimeMillis() - e.getHistoricalEventTime(h)) / 1000f;
                    for (int i = 0; i < e.getPointerCount(); i++) {
                        touch(e.getPointerId(i), kind(e, i), MOVE, e.getHistoricalX(i, h) / density,
                                e.getHistoricalY(i, h) / density, e.getHistoricalPressure(i, h), age);
                    }
                }
                for (int i = 0; i < e.getPointerCount(); i++) send(e, i, MOVE);
                break;
            case MotionEvent.ACTION_UP:
            case MotionEvent.ACTION_POINTER_UP:
                send(e, at, (e.getFlags() & MotionEvent.FLAG_CANCELED) != 0 ? CANCEL : UP);
                break;
            case MotionEvent.ACTION_CANCEL:
                for (int i = 0; i < e.getPointerCount(); i++) send(e, i, CANCEL);
                break;
            default:
                return super.onTouchEvent(e);
        }
        return true;
    }

    private void send(MotionEvent e, int i, int phase) {
        float age = (SystemClock.uptimeMillis() - e.getEventTime()) / 1000f;
        touch(e.getPointerId(i), kind(e, i), phase, e.getX(i) / density, e.getY(i) / density, e.getPressure(i), age);
    }

    @Override
    public boolean onHoverEvent(MotionEvent e) {
        if (e.isFromSource(InputDevice.SOURCE_STYLUS)) hover();
        return true;
    }
}

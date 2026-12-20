package com.tverma101.smartnotes;

import android.content.Context;
import android.os.SystemClock;
import android.util.Log;

import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.HttpURLConnection;
import java.net.SocketTimeoutException;
import java.net.URL;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.ScheduledFuture;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * One bounded call to the configured explainer provider, on its own thread.
 * Rust wrote the request (address and body, no key) to a file; this reads
 * the key from the Keystore store, calls the provider without following
 * redirects, caps the reply, and writes the result back for Rust to parse.
 * A single retry inside the time budget covers 408, 429 and 5xx replies.
 * Every failure is a small result file, never a crash.
 */
final class ExplainerHttp {
    private static final String TAG = "ExplainerHttp";
    private static final int MAX_BYTES = 256 * 1024;
    /** Enforces whole-call deadlines even when an already-connected socket blocks in read(). */
    private static final ScheduledExecutorService WATCHDOG = Executors.newSingleThreadScheduledExecutor(r -> {
        Thread t = new Thread(r, "explainer-watchdog");
        t.setDaemon(true);
        return t;
    });

    private ExplainerHttp() {
    }

    static void post(Context c, long id) {
        File dir = c.getFilesDir();
        File requestFile = new File(dir, "explain-" + id + ".json");
        File resultFile = new File(dir, "explain-" + id + "-result.json");
        JSONObject result = new JSONObject();
        try {
            JSONObject request = new JSONObject(new String(
                    Files.readAllBytes(requestFile.toPath()), StandardCharsets.UTF_8));
            String url = request.optString("url");
            String body = request.optString("body");
            String method = request.optString("method", "POST");
            if (!"GET".equals(method)) method = "POST";
            boolean keyOptional = request.optBoolean("key_optional", false);
            int maxBytes = Math.max(1024, Math.min(2 * 1024 * 1024, request.optInt("max_bytes", MAX_BYTES)));
            long timeoutMs = Math.max(250, request.optLong("timeout_ms", 8000));
            // Core says whether this call may carry the key at all: a model
            // list for an address that is not the saved one never does.
            boolean withKey = request.optBoolean("with_key", true);
            String key = withKey ? ExplainerKeys.keyForUrl(c, url) : "";
            if (url.isEmpty() || (key.isEmpty() && !keyOptional)) {
                result.put("kind", "nokey");
            } else {
                call(url, method, body, key, maxBytes, timeoutMs, result);
            }
        } catch (Exception e) {
            Log.w(TAG, "the explainer call could not be made");
            try {
                result.put("kind", "offline");
            } catch (Exception ignored) {
            }
        }
        try {
            Files.write(resultFile.toPath(), result.toString().getBytes(StandardCharsets.UTF_8));
        } catch (Exception e) {
            Log.w(TAG, "the explainer result could not be written");
        }
        requestFile.delete();
        Pad.explained(id);
    }

    private static void call(String url, String method, String body, String key, int maxBytes, long timeoutMs, JSONObject result)
            throws Exception {
        long deadline = SystemClock.elapsedRealtime() + timeoutMs;
        boolean isGet = "GET".equals(method);
        for (int attempt = 0; attempt < 2; attempt++) {
            long remaining = deadline - SystemClock.elapsedRealtime();
            if (remaining <= 0) {
                result.put("kind", "timeout");
                return;
            }
            int timeout = (int) Math.min(Integer.MAX_VALUE, Math.max(1, remaining));
            HttpURLConnection conn = (HttpURLConnection) new URL(url).openConnection();
            conn.setInstanceFollowRedirects(false);
            conn.setRequestMethod(method);
            conn.setConnectTimeout(timeout);
            conn.setReadTimeout(timeout);
            if (!key.isEmpty()) {
                conn.setRequestProperty("Authorization", "Bearer " + key);
            }
            conn.setRequestProperty("Accept", "application/json");
            if (!isGet) {
                conn.setRequestProperty("Content-Type", "application/json");
                conn.setDoOutput(true);
            }
            AtomicBoolean timedOut = new AtomicBoolean(false);
            ScheduledFuture<?> cut = WATCHDOG.schedule(() -> {
                timedOut.set(true);
                conn.disconnect();
            }, remaining, TimeUnit.MILLISECONDS);
            try {
                if (!isGet) {
                    try (OutputStream out = conn.getOutputStream()) {
                        out.write(body.getBytes(StandardCharsets.UTF_8));
                    }
                }
                int status = conn.getResponseCode();
                InputStream in = status >= 400 ? conn.getErrorStream() : conn.getInputStream();
                byte[] data = readCapped(in, deadline, timedOut, maxBytes);
                long retryAfter = retryAfter(conn.getHeaderField("Retry-After"));
                result.put("status", status);
                result.put("body", new String(data, StandardCharsets.UTF_8));
                if (retryAfter >= 0) result.put("retry_after", retryAfter);
                boolean retryable = status == 408 || status == 429 || (status >= 500 && status <= 599);
                if (!retryable || attempt == 1) return;
                long delay = retryAfter >= 0 ? retryAfter * 1000 : 500;
                if (SystemClock.elapsedRealtime() + delay >= deadline) return;
                Thread.sleep(delay);
            } catch (SocketTimeoutException e) {
                result.put("kind", "timeout");
                return;
            } catch (Exception e) {
                if (timedOut.get() || SystemClock.elapsedRealtime() >= deadline) {
                    result.put("kind", "timeout");
                    return;
                }
                if (attempt == 1 || SystemClock.elapsedRealtime() + 500 >= deadline) {
                    result.put("kind", "offline");
                    return;
                }
                Thread.sleep(500);
            } finally {
                cut.cancel(false);
                conn.disconnect();
            }
        }
    }

    /**
     * Reads at most the cap, never past the monotonic whole-call deadline.
     * The watchdog disconnects `conn` at `deadline` so even a stalled read()
     * on an already-connected socket cannot outlive the budget.
     */
    private static byte[] readCapped(InputStream in, long deadline, AtomicBoolean timedOut, int maxBytes)
            throws Exception {
        if (in == null) return new byte[0];
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        byte[] buf = new byte[8192];
        try (InputStream stream = in) {
            while (out.size() <= maxBytes) {
                if (timedOut.get() || SystemClock.elapsedRealtime() >= deadline) {
                    throw new SocketTimeoutException("deadline");
                }
                int n = stream.read(buf);
                if (n < 0) break;
                if (timedOut.get() || SystemClock.elapsedRealtime() >= deadline) {
                    throw new SocketTimeoutException("deadline");
                }
                out.write(buf, 0, n);
            }
        }
        byte[] data = out.toByteArray();
        return data.length > maxBytes + 1 ? java.util.Arrays.copyOf(data, maxBytes + 1) : data;
    }

    /** Retry-After in seconds, bounded; -1 when absent or not a number. */
    private static long retryAfter(String value) {
        if (value == null) return -1;
        try {
            long seconds = Long.parseLong(value.trim());
            return seconds < 0 ? -1 : Math.min(2, seconds);
        } catch (NumberFormatException e) {
            return -1;
        }
    }
}

package com.tverma101.smartnotes;

import android.content.Context;
import android.content.SharedPreferences;
import android.security.keystore.KeyGenParameterSpec;
import android.security.keystore.KeyProperties;
import android.util.Base64;
import android.util.Log;

import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.security.KeyStore;
import java.util.Locale;

import javax.crypto.Cipher;
import javax.crypto.KeyGenerator;
import javax.crypto.SecretKey;
import javax.crypto.spec.GCMParameterSpec;

/**
 * The online explainer's saved key, encrypted with an AES-GCM key held in
 * the Android Keystore. The ciphertext lives in app-private preferences
 * with backups turned off; it never appears in notes, exports or logs. The
 * provider address and model are plain preferences beside it. Any failure
 * reads back as "no key", which turns online explanations off quietly.
 */
final class ExplainerKeys {
    private static final String TAG = "ExplainerKeys";
    private static final String PREFS = "explainer";
    private static final String ALIAS = "SmartNotesExplainerKey";
    private static final String CIPHERTEXT = "key_ciphertext";
    private static final String IV = "key_iv";
    private static final String KEY_ORIGIN = "key_origin";
    private static final int TAG_BITS = 128;

    private ExplainerKeys() {
    }

    private static SharedPreferences prefs(Context c) {
        return c.getApplicationContext().getSharedPreferences(PREFS, Context.MODE_PRIVATE);
    }

    private static SecretKey key() throws Exception {
        KeyStore store = KeyStore.getInstance("AndroidKeyStore");
        store.load(null);
        if (!store.containsAlias(ALIAS)) {
            KeyGenerator generator = KeyGenerator.getInstance(
                    KeyProperties.KEY_ALGORITHM_AES, "AndroidKeyStore");
            generator.init(new KeyGenParameterSpec.Builder(ALIAS,
                    KeyProperties.PURPOSE_ENCRYPT | KeyProperties.PURPOSE_DECRYPT)
                    .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
                    .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
                    .setKeySize(256)
                    .build());
            generator.generateKey();
        }
        return (SecretKey) store.getKey(ALIAS, null);
    }

    /** Normalized `scheme://host[:port]` origin used to bind a saved key to its endpoint. */
    static String originOf(String raw) {
        if (raw == null || raw.trim().isEmpty()) return "";
        try {
            URI u = new URI(raw.trim());
            String scheme = u.getScheme();
            String host = u.getHost();
            if (scheme == null || host == null) return "";
            scheme = scheme.toLowerCase(Locale.ROOT);
            host = host.toLowerCase(Locale.ROOT);
            int port = u.getPort();
            boolean defaultPort = port == -1
                    || ("https".equals(scheme) && port == 443)
                    || ("http".equals(scheme) && port == 80);
            return defaultPort ? (scheme + "://" + host) : (scheme + "://" + host + ":" + port);
        } catch (Exception e) {
            return "";
        }
    }

    /** The saved key for the configured endpoint, or "" when absent, unreadable, or bound to another origin. */
    static synchronized String key(Context c) {
        return keyForUrl(c, setting(c, "base_url"));
    }

    /** The saved key only if it is bound to `url`'s origin (or legacy unbound), else "". */
    static synchronized String keyForUrl(Context c, String url) {
        if (c == null) return "";
        SharedPreferences p = prefs(c);
        String encoded = p.getString(CIPHERTEXT, "");
        String iv = p.getString(IV, "");
        if (encoded.isEmpty() || iv.isEmpty()) return "";
        String bound = p.getString(KEY_ORIGIN, "");
        if (!bound.isEmpty()) {
            String target = originOf(url);
            if (target.isEmpty() || !bound.equals(target)) return "";
        }
        try {
            Cipher cipher = Cipher.getInstance("AES/GCM/NoPadding");
            cipher.init(Cipher.DECRYPT_MODE, key(),
                    new GCMParameterSpec(TAG_BITS, Base64.decode(iv, Base64.NO_WRAP)));
            byte[] plain = cipher.doFinal(Base64.decode(encoded, Base64.NO_WRAP));
            return new String(plain, StandardCharsets.UTF_8).trim();
        } catch (Exception e) {
            // Unreadable means unpaired: clear it rather than guess.
            Log.w(TAG, "could not read the saved explainer key");
            clearKey(c);
            return "";
        }
    }

    static synchronized boolean hasKey(Context c) {
        return !key(c).isEmpty();
    }

    static synchronized boolean clearKey(Context c) {
        if (c == null) return false;
        return prefs(c).edit().remove(CIPHERTEXT).remove(IV).remove(KEY_ORIGIN).commit();
    }

    static synchronized String setting(Context c, String name) {
        if (c == null) return "";
        String value = prefs(c).getString(name, "");
        return value == null ? "" : value;
    }

    /**
     * Applies one settings save Rust handed over in memory over JNI in a
     * single atomic SharedPreferences commit, binding any stored key to the
     * saved endpoint's origin. Process death can never leave a new address
     * paired with an old key.
     */
    static synchronized boolean applySave(Context c, String baseUrl, String model,
                                            String key, boolean removeKey) {
        if (c == null) return false;
        SharedPreferences p = prefs(c);
        String oldUrl = setting(c, "base_url");
        String oldModel = setting(c, "model");
        String oldCipher = p.getString(CIPHERTEXT, "");
        String oldIv = p.getString(IV, "");
        String oldOrigin = p.getString(KEY_ORIGIN, "");

        String cleanUrl = baseUrl == null ? "" : baseUrl;
        String cleanModel = model == null ? "" : model;
        String newOrigin = originOf(cleanUrl);
        String cleanKey = key == null ? null : key.trim();

        String newCipher = null;
        String newIv = null;
        if (cleanKey != null && !cleanKey.isEmpty()) {
            try {
                Cipher cipher = Cipher.getInstance("AES/GCM/NoPadding");
                cipher.init(Cipher.ENCRYPT_MODE, key());
                byte[] ciphertext = cipher.doFinal(cleanKey.getBytes(StandardCharsets.UTF_8));
                newCipher = Base64.encodeToString(ciphertext, Base64.NO_WRAP);
                newIv = Base64.encodeToString(cipher.getIV(), Base64.NO_WRAP);
            } catch (Exception e) {
                Log.w(TAG, "could not encrypt the explainer key");
                return false;
            }
        }

        boolean originChanged = !oldOrigin.isEmpty() && !oldOrigin.equals(newOrigin);
        SharedPreferences.Editor ed = p.edit()
                .putString("base_url", cleanUrl)
                .putString("model", cleanModel);
        if (newCipher != null) {
            ed.putString(CIPHERTEXT, newCipher)
              .putString(IV, newIv)
              .putString(KEY_ORIGIN, newOrigin);
        } else if (removeKey || (cleanKey != null && cleanKey.isEmpty()) || originChanged) {
            ed.remove(CIPHERTEXT).remove(IV).remove(KEY_ORIGIN);
        }
        if (!ed.commit()) return false;

        if (newCipher != null && !cleanKey.equals(keyForUrl(c, cleanUrl))) {
            // Decryption verification failed: roll back atomically to the old pairing.
            SharedPreferences.Editor rb = p.edit()
                    .putString("base_url", oldUrl)
                    .putString("model", oldModel);
            if (!oldCipher.isEmpty() && !oldIv.isEmpty()) {
                rb.putString(CIPHERTEXT, oldCipher).putString(IV, oldIv).putString(KEY_ORIGIN, oldOrigin);
            } else {
                rb.remove(CIPHERTEXT).remove(IV).remove(KEY_ORIGIN);
            }
            rb.commit();
            return false;
        }
        return true;
    }
}

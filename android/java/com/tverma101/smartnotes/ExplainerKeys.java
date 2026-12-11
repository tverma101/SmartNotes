package com.tverma101.smartnotes;

import android.content.Context;
import android.content.SharedPreferences;
import android.security.keystore.KeyGenParameterSpec;
import android.security.keystore.KeyProperties;
import android.util.Base64;
import android.util.Log;

import java.nio.charset.StandardCharsets;
import java.security.KeyStore;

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

    /** The saved key, or "" when there is none or it cannot be read. */
    static synchronized String key(Context c) {
        if (c == null) return "";
        SharedPreferences p = prefs(c);
        String encoded = p.getString(CIPHERTEXT, "");
        String iv = p.getString(IV, "");
        if (encoded.isEmpty() || iv.isEmpty()) return "";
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

    static synchronized boolean saveKey(Context c, String value) {
        String clean = value == null ? "" : value.trim();
        if (clean.isEmpty()) return clearKey(c);
        try {
            Cipher cipher = Cipher.getInstance("AES/GCM/NoPadding");
            cipher.init(Cipher.ENCRYPT_MODE, key());
            byte[] ciphertext = cipher.doFinal(clean.getBytes(StandardCharsets.UTF_8));
            boolean saved = prefs(c).edit()
                    .putString(CIPHERTEXT, Base64.encodeToString(ciphertext, Base64.NO_WRAP))
                    .putString(IV, Base64.encodeToString(cipher.getIV(), Base64.NO_WRAP))
                    .commit();
            return saved && clean.equals(key(c));
        } catch (Exception e) {
            Log.w(TAG, "could not save the explainer key");
            clearKey(c);
            return false;
        }
    }

    static synchronized boolean clearKey(Context c) {
        if (c == null) return false;
        return prefs(c).edit().remove(CIPHERTEXT).remove(IV).commit();
    }

    /** True only once the editor commit has persisted. */
    static synchronized boolean saveSettings(Context c, String baseUrl, String model) {
        if (c == null) return false;
        return prefs(c).edit()
                .putString("base_url", baseUrl == null ? "" : baseUrl)
                .putString("model", model == null ? "" : model)
                .commit();
    }

    static synchronized String setting(Context c, String name) {
        if (c == null) return "";
        String value = prefs(c).getString(name, "");
        return value == null ? "" : value;
    }

    /**
     * Applies one settings save Rust handed over in memory over JNI: the
     * address and model become the saved settings, and a key is encrypted
     * (or removed). The plain key arrives as a String argument and never
     * touches disk, so process death cannot leave it behind.
     */
    static synchronized boolean applySave(Context c, String baseUrl, String model,
                                            String key, boolean removeKey) {
        // Persist the address and model first: only a committed settings
        // write may be followed by a key change, so a failed commit
        // reports failure and leaves the old pairing standing. Success
        // is reported only after every write has persisted.
        String oldUrl = setting(c, "base_url");
        String oldModel = setting(c, "model");
        if (!saveSettings(c, baseUrl, model)) return false;
        // A failed removal stops here, so a new key is never stored when
        // the address is about to be put back.
        boolean ok = !removeKey || clearKey(c);
        if (ok && key != null) ok = saveKey(c, key);
        if (!ok) {
            // The store holds the old key, or none: put the old address
            // back so that key is never sent to the new one. If even that
            // commit fails, drop the key rather than leave the two paired.
            if (!saveSettings(c, oldUrl, oldModel)) clearKey(c);
        }
        return ok;
    }
}

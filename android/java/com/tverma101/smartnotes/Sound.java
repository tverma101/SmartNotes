package com.tverma101.smartnotes;

import android.content.Context;
import android.media.MediaPlayer;
import android.media.MediaRecorder;
import java.io.File;
import java.io.IOException;

/** Recording and playing. One of each at a time, on the main thread. */
final class Sound {
    private static MediaRecorder recorder;
    private static long recordingId = -1;
    private static MediaPlayer player;

    private static String file(Context c, long id) {
        return new File(c.getFilesDir(), "clip-" + id + ".m4a").getPath();
    }

    static boolean isRecording() {
        return recorder != null;
    }

    @SuppressWarnings("deprecation") // The other constructor needs a newer Android.
    static void record(Context c, long id) {
        stopRecording();
        MediaRecorder r = new MediaRecorder();
        try {
            r.setAudioSource(MediaRecorder.AudioSource.MIC);
            r.setOutputFormat(MediaRecorder.OutputFormat.MPEG_4);
            r.setAudioEncoder(MediaRecorder.AudioEncoder.AAC);
            r.setAudioEncodingBitRate(96000);
            r.setAudioSamplingRate(44100);
            r.setOutputFile(file(c, id));
            r.prepare();
            r.start();
            recorder = r;
            recordingId = id;
            Pad.done(Pad.RECORD, id, 1);
        } catch (IOException | RuntimeException e) {
            r.release();
            Pad.done(Pad.RECORD, id, 0);
        }
    }

    static long stopRecording() {
        if (recorder == null) return -1;
        long id = recordingId;
        recordingId = -1;
        try {
            recorder.stop();
        } catch (RuntimeException e) {
            // Stopped before any sound arrived. The clip is empty.
        }
        recorder.release();
        recorder = null;
        return id;
    }

    static void play(Context c, long id) {
        stopPlaying();
        MediaPlayer p = new MediaPlayer();
        try {
            p.setDataSource(file(c, id));
            p.setOnCompletionListener(x -> {
                if (player == p) player = null;
                x.release();
                Pad.done(Pad.PLAY, id, 0);
            });
            p.prepare();
            p.start();
            player = p;
        } catch (IOException | RuntimeException e) {
            p.release();
            Pad.done(Pad.PLAY, id, 0);
        }
    }

    static void stopPlaying() {
        if (player == null) return;
        player.release();
        player = null;
    }
}

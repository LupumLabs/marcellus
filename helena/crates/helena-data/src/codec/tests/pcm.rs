use super::*;

#[test]
fn reports_clock_and_row_width() {
    let c = codec(1, 4);
    assert_eq!(c.time_base().sample_rate().get(), 16_000);
    assert_eq!(c.layout(), ChannelLayout::Mono);
    assert_eq!(c.frame_size().get(), 4);
    // Mono row width == frame_size; the latent clock strides one row per
    // frame_size audio frames.
    assert_eq!(c.row_width(), 4);
    assert_eq!(c.time_base().stride().get(), 4);
}

#[test]
fn latent_clock_keeps_duration_coherent() {
    let c = codec(1, 4);
    assert_eq!(c.time_base().frames_per_second(), 4_000.0);

    // A latent's duration on the codec clock equals the PCM it decodes to.
    // 4000 rows/sec × 0.1 s = 400 rows.
    let rows = 400;
    let latent = Latent::new(
        FrameSeq::new(rows, c.row_width(), vec![0.0; rows * c.row_width()]).unwrap(),
        c.time_base(),
    );
    let wave = c.decode(&latent).unwrap();
    assert!((latent.duration_seconds() - wave.duration_seconds()).abs() < 1e-9);
    assert!((wave.duration_seconds() - 0.1).abs() < 1e-6);
}

#[test]
fn stereo_row_width_folds_channels() {
    let c = codec(2, 4);
    // Two channels × 4 frames per row = 8 interleaved samples per row, but the
    // clock still strides 4 audio frames per row (duration is channel-agnostic).
    assert_eq!(c.row_width(), 8);
    assert_eq!(c.time_base().stride().get(), 4);
    assert_eq!(c.time_base().frames_per_second(), 4_000.0);
}

#[test]
fn mono_round_trips() {
    let c = codec(1, 1);
    let wave = pcm(1, vec![0.0, 0.5, -0.5, 0.25, -1.0, 1.0]);
    let latent = c.encode(&wave).unwrap();
    assert_eq!(latent.repr().frames(), 6);
    assert_eq!(latent.repr().dim(), 1);
    assert_eq!(latent.repr().values(), &[0.0, 0.5, -0.5, 0.25, -1.0, 1.0]);
    assert_eq!(c.decode(&latent).unwrap(), wave);
}

#[test]
fn stereo_framed_round_trips() {
    let c = codec(2, 2);
    let wave = pcm(2, (0..16).map(|i| i as f32).collect());
    let latent = c.encode(&wave).unwrap();
    assert_eq!(latent.repr().frames(), 4);
    assert_eq!(latent.repr().dim(), 4);
    assert_eq!(c.decode(&latent).unwrap(), wave);
}

#[test]
fn decode_then_encode_recovers_latent() {
    let c = codec(2, 3);
    let seq = FrameSeq::new(3, 6, (0..18).map(|i| i as f32 * 0.1).collect()).unwrap();
    let latent = Latent::new(seq, c.time_base());
    let wave = c.decode(&latent).unwrap();
    assert_eq!(c.encode(&wave).unwrap(), latent);
}

#[test]
fn encode_rejects_rate_channel_and_length_mismatch() {
    let c = codec(1, 4);
    let wrong_rate = Pcm::new(rate(8_000), ChannelLayout::Mono, vec![0.0; 4]).unwrap();
    assert!(matches!(c.encode(&wrong_rate), Err(Error::Validation(_))));

    let wrong_layout = pcm(2, vec![0.0; 4]);
    assert!(matches!(c.encode(&wrong_layout), Err(Error::Validation(_))));

    let ragged = pcm(1, vec![0.0; 5]);
    assert!(matches!(c.encode(&ragged), Err(Error::Validation(_))));
}

#[test]
fn decode_rejects_wrong_row_width() {
    let c = codec(1, 4);
    // A latent whose row width is not the codec stride fails closed with a
    // shape error carrying both shapes — not a silent truncate or pad.
    let wrong = Latent::new(FrameSeq::new(2, 3, vec![0.0; 6]).unwrap(), c.time_base());
    let err = c.decode(&wrong).unwrap_err();
    assert!(matches!(
        err,
        Error::Shape { ref expected, ref actual }
            if expected == &[2, 4] && actual == &[2, 3]
    ));
}

use super::*;

#[test]
fn rejects_mismatched_sample_rate() {
    let a = mono(vec![0.1; 256]);
    let b = Pcm::new(
        SampleRate::try_from(22_050).unwrap(),
        ChannelLayout::Mono,
        vec![0.1; 256],
    )
    .unwrap();
    assert!(matches!(
        SpectralDistance::measure(&a, &b, &small_set()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_mismatched_channels() {
    let a = mono(vec![0.1; 256]);
    let b = Pcm::new(rate(), ChannelLayout::Stereo, vec![0.1; 256]).unwrap();
    assert!(matches!(
        SpectralDistance::measure(&a, &b, &small_set()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_mismatched_length() {
    let a = mono(vec![0.1; 256]);
    let b = mono(vec![0.1; 128]);
    assert!(matches!(
        SpectralDistance::measure(&a, &b, &small_set()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_window_larger_than_clip() {
    let w = sine(64, 440.0);
    assert!(matches!(
        SpectralDistance::measure(&w, &w, &one(128)),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_empty_clip() {
    // An empty clip is a valid `Pcm` (zero frames) but has no spectrum to
    // compare; the metric rejects it explicitly.
    let empty = mono(Vec::new());
    assert!(matches!(
        SpectralDistance::measure(&empty, &empty, &one(16)),
        Err(Error::Validation(_))
    ));
}

#[test]
fn non_finite_and_ragged_are_unrepresentable() {
    // The old metric re-scanned for these; `Pcm` now rejects them at
    // construction, so they cannot reach the spectral pipeline at all.
    let mut samples = sine(256, 440.0).samples().to_vec();
    samples[3] = f32::NAN;
    assert!(matches!(
        Pcm::new(rate(), ChannelLayout::Mono, samples),
        Err(Error::NonFinite { .. })
    ));
    // A partial trailing stereo frame (odd sample count) is rejected too.
    assert!(matches!(
        Pcm::new(rate(), ChannelLayout::Stereo, vec![0.1; 15]),
        Err(Error::Validation(_))
    ));
    assert!(Pcm::new(rate(), ChannelLayout::Stereo, vec![0.1; 16]).is_ok());
}

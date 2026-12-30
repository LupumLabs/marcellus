use super::*;

/// Golden values pinning the migration's numeric parity with the pre-migration
/// (`Waveform` + local f32-Hann) metric.
///
/// Parity was verified off-tree by running the old and new reductions on the
/// same signals. The **spectral-convergence term is bit-identical** (the framing
/// `helena-dsp` defines reproduces the old boundary frames exactly): for this
/// case the old and new SC both read `0.641287327`. The **log-magnitude term
/// differs by ~7e-4** here — old `0.940477192`, new `0.939796746` — because
/// `helena-dsp`'s Hann window is evaluated in `f64` and rounded once to `f32`,
/// where the old metric evaluated the same formula directly in `f32`; the
/// per-tap window difference is sub-`1e-6` and moves only the log term's
/// quiet-bin sum. The gap stays within `helena-dsp`'s documented `5e-3`
/// train/eval cross-validation tolerance (the largest observed across the probed
/// cases was `~5e-3` on a stereo standard-ladder case). Pinning the new values
/// catches any future drift in the shared vocabulary.
#[test]
fn golden_values_pin_dsp_parity() {
    let a = sine(1024, 440.0);
    let b = sine(1024, 880.0);
    let d = SpectralDistance::measure(&a, &b, &small_set()).unwrap();
    // New (f64-Hann via helena-dsp) reference values, to f32 precision.
    assert!(
        (d.spectral_convergence() - 0.641_287_3).abs() < 1e-6,
        "sc {}",
        d.spectral_convergence()
    );
    assert!(
        (d.log_magnitude() - 0.939_796_75).abs() < 1e-6,
        "log {}",
        d.log_magnitude()
    );
    // The spectral-convergence term is the framing-sensitive one and matches the
    // pre-migration metric bit-for-bit; the log term sits well within the 5e-3
    // f64-vs-f32 window tolerance of the old value (~0.940_477).
    assert!((d.log_magnitude() - 0.940_477_2).abs() < 5e-3);
}

#[test]
fn identical_signals_score_zero() {
    let w = sine(1024, 440.0);
    let d = SpectralDistance::measure(&w, &w, &small_set()).unwrap();
    assert_eq!(d.spectral_convergence(), 0.0);
    assert_eq!(d.log_magnitude(), 0.0);
    assert_eq!(d.total(), 0.0);
}

#[test]
fn different_frequencies_score_positive() {
    let a = sine(1024, 440.0);
    let b = sine(1024, 880.0);
    let d = SpectralDistance::measure(&a, &b, &small_set()).unwrap();
    assert!(d.total() > 0.0, "distinct tones must differ: {d:?}");
}

#[test]
fn added_noise_increases_distance() {
    let reference = sine(1024, 440.0);
    let mut s = reference.samples().to_vec();
    for (i, sample) in s.iter_mut().enumerate() {
        *sample += if i % 2 == 0 { 0.05 } else { -0.05 };
    }
    let noisy = mono(s);
    let clean = SpectralDistance::measure(&reference, &reference, &small_set()).unwrap();
    let perturbed = SpectralDistance::measure(&reference, &noisy, &small_set()).unwrap();
    assert_eq!(clean.total(), 0.0);
    assert!(
        perturbed.total() > clean.total(),
        "noise must raise distance"
    );
}

#[test]
fn first_sample_difference_is_observable() {
    let reference = mono(vec![0.0; 64]);
    let mut samples = reference.samples().to_vec();
    samples[0] = 1.0;
    let candidate = mono(samples);
    let d = SpectralDistance::measure(&reference, &candidate, &one(16)).unwrap();
    assert!(
        d.total() > 0.0,
        "boundary-padded framing must observe the first sample"
    );
}

#[test]
fn tail_only_difference_is_observable() {
    let reference = mono(vec![0.0; 70]);
    let mut samples = reference.samples().to_vec();
    *samples.last_mut().unwrap() = 1.0;
    let candidate = mono(samples);
    let d = SpectralDistance::measure(&reference, &candidate, &one(16)).unwrap();
    assert!(
        d.total() > 0.0,
        "final padded frame must observe samples after the last full hop"
    );
}

#[test]
fn silent_reference_uses_log_term() {
    let silent = Pcm::silence(rate(), ChannelLayout::Mono, 1024).unwrap();
    let loud = sine(1024, 440.0);
    let d = SpectralDistance::measure(&silent, &loud, &small_set()).unwrap();
    assert_eq!(d.spectral_convergence(), 0.0);
    assert!(
        d.log_magnitude() > 0.0,
        "log term must catch a loud candidate"
    );
    assert!(d.total() > 0.0);
}

#[test]
fn asymmetric_in_reference() {
    let a = sine(1024, 440.0);
    let b = sine(1024, 880.0);
    let ab = SpectralDistance::measure(&a, &b, &small_set()).unwrap();
    let ba = SpectralDistance::measure(&b, &a, &small_set()).unwrap();
    assert_ne!(ab.spectral_convergence(), ba.spectral_convergence());
}

#[test]
fn stereo_identical_scores_zero() {
    let frames = 256;
    let mut samples = Vec::with_capacity(frames * 2);
    for i in 0..frames {
        samples.push((i as f32 * 0.01).sin());
        samples.push((i as f32 * 0.02).sin());
    }
    let w = Pcm::new(rate(), ChannelLayout::Stereo, samples).unwrap();
    let d = SpectralDistance::measure(&w, &w, &small_set()).unwrap();
    assert_eq!(d.total(), 0.0);
}

#[test]
fn stereo_detects_per_channel_difference() {
    let frames = 256;
    let mut left = Vec::with_capacity(frames * 2);
    let mut right = Vec::with_capacity(frames * 2);
    for i in 0..frames {
        let l = (i as f32 * 0.01).sin();
        left.push(l);
        left.push((i as f32 * 0.02).sin());
        right.push(l);
        right.push((i as f32 * 0.05).sin());
    }
    let a = Pcm::new(rate(), ChannelLayout::Stereo, left).unwrap();
    let b = Pcm::new(rate(), ChannelLayout::Stereo, right).unwrap();
    let d = SpectralDistance::measure(&a, &b, &small_set()).unwrap();
    assert!(d.total() > 0.0, "a per-channel difference must register");
}

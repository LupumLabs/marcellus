use helena::{ChannelLayout, Pcm, SampleRate};

use super::reconstruction_metrics;

fn pcm(samples: Vec<f32>) -> Pcm {
    Pcm::new(
        SampleRate::try_from(48_000).unwrap(),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap()
}

#[test]
fn reconstruction_metrics_omit_spectral_for_short_pairs() {
    let original = pcm(vec![0.0, 0.1, 0.2, 0.3]);
    let reconstruction = pcm(vec![0.0, 0.0, 0.0, 0.0]);

    let metrics = reconstruction_metrics(&original, &reconstruction).unwrap();

    assert!(metrics.rms_error.is_finite());
    assert_eq!(metrics.signal.max_abs_correlation(), 0.0);
    assert_eq!(metrics.signal.scale_invariant_snr_db(), Some(-120.0));
    assert!(metrics.spectral.is_none());
}

#[test]
fn reconstruction_metrics_omit_ratios_for_silent_originals() {
    let original = pcm(vec![0.0, 0.0, 0.0, 0.0]);
    let reconstruction = pcm(vec![0.1, -0.1, 0.1, -0.1]);

    let metrics = reconstruction_metrics(&original, &reconstruction).unwrap();

    assert_eq!(metrics.rms_original, 0.0);
    assert_eq!(metrics.rms_error_to_original_ratio, None);
    assert_eq!(metrics.rms_reconstruction_to_original_ratio, None);
}

#[test]
fn reconstruction_metrics_score_standard_spectral_windows_that_fit() {
    let frames = 2_048;
    let original = pcm((0..frames)
        .map(|i| ((i as f32) * 0.037).sin() * 0.1)
        .collect());
    let reconstruction = pcm((0..frames)
        .map(|i| ((i as f32) * 0.041).sin() * 0.1)
        .collect());

    let metrics = reconstruction_metrics(&original, &reconstruction).unwrap();
    let spectral = metrics.spectral.expect("standard windows fit");

    assert!(metrics.signal.zero_lag_correlation().is_finite());
    assert!(metrics.signal.max_abs_correlation().is_finite());
    assert_eq!(spectral.windows, vec![512, 1024, 2048]);
    assert!(spectral.spectral_convergence.is_finite());
    assert!(spectral.log_magnitude.is_finite());
    assert!(spectral.total.is_finite());
    assert!(spectral.total >= 0.0);
}

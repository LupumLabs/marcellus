use super::*;

use helena_model::{
    DecoderConfig, DecoderFineDetailConfig, DecoderFineDetailHead, DecoderLatentSkipGain,
    DecoderStageConfig, EncoderConfig, EncoderLatentLayout, EncoderStageConfig,
    NoiseBandSynthConfig, VaeConfig,
};

mod encoding;
mod progress;
mod properties;
mod spectrum;
mod stats;

pub(super) fn tiny_config() -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

pub(super) fn residual_split_tiny_config() -> VaeConfig {
    let mut config = tiny_config();
    config.encoder.latent_dim = 4;
    config.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 2 };
    config.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    config.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![4],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    config
}

pub(super) fn assert_slice_close(actual: &[f64], expected: &[f64], tolerance: f64) {
    assert_eq!(actual.len(), expected.len());
    for (idx, (actual, expected)) in actual.iter().zip(expected).enumerate() {
        assert!(
            (actual - expected).abs() <= tolerance,
            "value {idx} mismatch: got {actual}, expected {expected}"
        );
    }
}

pub(super) fn assert_report_stats_close(
    actual: &ActiveRankReport,
    expected: &ActiveRankReport,
    tolerance: f64,
) {
    assert_eq!(actual.observation_count(), expected.observation_count());
    assert_eq!(actual.latent_dim(), expected.latent_dim());
    assert_eq!(actual.energy_fraction(), expected.energy_fraction());
    assert_slice_close(actual.mean(), expected.mean(), tolerance);
    assert_slice_close(
        actual.singular_values(),
        expected.singular_values(),
        tolerance,
    );
    assert_slice_close(
        actual.explained_variance(),
        expected.explained_variance(),
        tolerance,
    );
    assert_slice_close(
        actual.cumulative_explained_variance(),
        expected.cumulative_explained_variance(),
        tolerance,
    );
    assert_slice_close(actual.mean_kl(), expected.mean_kl(), tolerance);
    assert_slice_close(
        actual.posterior_mean_variance(),
        expected.posterior_mean_variance(),
        tolerance,
    );
    assert_slice_close(
        actual.mean_posterior_variance(),
        expected.mean_posterior_variance(),
        tolerance,
    );
    assert_layout_close(actual.latent_layout(), expected.latent_layout(), tolerance);
}

fn assert_layout_close(
    actual: &ActiveRankLatentLayout,
    expected: &ActiveRankLatentLayout,
    tolerance: f64,
) {
    match (actual, expected) {
        (
            ActiveRankLatentLayout::Shared { latent: actual },
            ActiveRankLatentLayout::Shared { latent: expected },
        ) => assert_subspace_close(actual, expected, tolerance),
        (
            ActiveRankLatentLayout::ResidualSplit {
                body: actual_body,
                residual: actual_residual,
            },
            ActiveRankLatentLayout::ResidualSplit {
                body: expected_body,
                residual: expected_residual,
            },
        ) => {
            assert_subspace_close(actual_body, expected_body, tolerance);
            assert_subspace_close(actual_residual, expected_residual, tolerance);
        }
        _ => panic!("active-rank latent layouts differ"),
    }
}

fn assert_subspace_close(
    actual: &ActiveRankSubspaceReport,
    expected: &ActiveRankSubspaceReport,
    tolerance: f64,
) {
    assert_eq!(actual.start_dim(), expected.start_dim());
    assert_eq!(actual.latent_dim(), expected.latent_dim());
    assert_eq!(actual.active_rank(), expected.active_rank());
    for (actual, expected) in [
        (
            actual.posterior_mean_variance(),
            expected.posterior_mean_variance(),
        ),
        (
            actual.mean_posterior_variance(),
            expected.mean_posterior_variance(),
        ),
        (actual.mean_kl(), expected.mean_kl()),
    ] {
        assert!((actual - expected).abs() <= tolerance);
    }
    for (actual, expected) in [
        (
            actual.signal_to_noise_ratio(),
            expected.signal_to_noise_ratio(),
        ),
        (actual.variance_fraction(), expected.variance_fraction()),
        (
            actual.dominant_component_mass(),
            expected.dominant_component_mass(),
        ),
    ] {
        match (actual, expected) {
            (Some(actual), Some(expected)) => {
                assert!((actual - expected).abs() <= tolerance)
            }
            (None, None) => {}
            _ => panic!("active-rank optional subspace metrics differ"),
        }
    }
}

use super::*;

use crate::vae::WaveformBatch;
use std::num::NonZeroUsize;

#[test]
fn analyzes_a_vae_over_waveform_batches() {
    let device = helena_model::cpu_device();
    let vae = tiny_config().try_init(&device).unwrap();
    let data =
        vec![WaveformBatch::mono((0..32).map(|i| (i as f32 * 0.17).sin()).collect()).unwrap()];

    let report =
        analyze_vae_active_rank(&vae, &data, ActiveRankConfig::default(), &device).unwrap();

    assert_eq!(report.latent_dim(), 2);
    assert_eq!(report.observation_count(), 4);
    assert!(report.active_rank() <= 2);
    assert_eq!(report.components().len(), 2);
    assert_eq!(report.mean_kl().len(), 2);
}

#[test]
fn analysis_preserves_residual_split_partition_semantics() {
    let device = helena_model::cpu_device();
    let vae = residual_split_tiny_config().try_init(&device).unwrap();
    let data =
        vec![WaveformBatch::mono((0..32).map(|i| (i as f32 * 0.17).sin()).collect()).unwrap()];

    let report =
        analyze_vae_active_rank(&vae, &data, ActiveRankConfig::default(), &device).unwrap();

    assert_eq!(report.posterior_mean_variance().len(), 4);
    assert_eq!(report.mean_posterior_variance().len(), 4);
    let ActiveRankLatentLayout::ResidualSplit { body, residual } = report.latent_layout() else {
        panic!("expected residual-split diagnostics");
    };
    assert_eq!((body.start_dim(), body.latent_dim()), (0, 2));
    assert_eq!((residual.start_dim(), residual.latent_dim()), (2, 2));
    assert!(body.signal_to_noise_ratio().is_some());
    assert!(residual.signal_to_noise_ratio().is_some());
    report
        .latent_layout()
        .validate(report.latent_dim())
        .unwrap();
}

#[test]
fn batched_encoding_accepts_a_saturating_batch_size() {
    let device = helena_model::cpu_device();
    let vae = tiny_config().try_init(&device).unwrap();
    let data = vec![
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.17).sin()).collect()).unwrap(),
        WaveformBatch::mono((0..24).map(|i| (i as f32 * 0.23).cos()).collect()).unwrap(),
    ];

    let report = analyze_vae_active_rank_batched_with_progress(
        &vae,
        &data,
        ActiveRankConfig::default(),
        NonZeroUsize::new(usize::MAX).unwrap(),
        &device,
        &NoActiveRankProgress,
    )
    .unwrap();

    assert_eq!(report.observation_count(), 5);
    assert_eq!(report.mean_kl().len(), report.latent_dim());
}

#[test]
fn batched_backend_stats_match_serial_observation_report() {
    let device = helena_model::cpu_device();
    let vae = tiny_config().try_init(&device).unwrap();
    let data = vec![
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.11).sin()).collect()).unwrap(),
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.19).cos()).collect()).unwrap(),
        WaveformBatch::mono((0..16).map(|i| (i as f32 * 0.07).sin()).collect()).unwrap(),
    ];
    let latent_dim = vae.encoder().latent_dim();
    let config = ActiveRankConfig::new(0.9).unwrap();

    let stats = encode_active_rank_stats_batched(
        &vae,
        &data,
        latent_dim,
        NonZeroUsize::new(2).unwrap(),
        &device,
        &NoActiveRankProgress,
    )
    .unwrap();
    let layout = vae.encoder().latent_layout();
    let stats_report = report_from_sufficient_stats(stats, latent_dim, layout, config).unwrap();
    let serial = encode_active_rank_batches_serial(&vae, &data, latent_dim, &device).unwrap();
    let serial_report =
        finish_active_rank_report(serial, latent_dim, layout, config, &NoActiveRankProgress)
            .unwrap();

    assert_eq!(stats_report.active_rank(), serial_report.active_rank());
    assert_report_stats_close(&stats_report, &serial_report, 1e-4);
}

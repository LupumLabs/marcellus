use super::*;

fn residual(phase: f32) -> HaarDetailResidualBatch {
    residual_with_samples(phase, 64)
}

fn residual_with_samples(phase: f32, samples: usize) -> HaarDetailResidualBatch {
    HaarDetailResidualBatch::new(
        1,
        (0..samples)
            .map(|index| {
                let time = index as f32;
                (time * 0.17 + phase).sin() * 0.2 + (time * 0.43 + phase * 0.7).cos() * 0.05
            })
            .collect(),
    )
    .unwrap()
}

fn corpus() -> HaarDetailTrainingCorpus {
    HaarDetailTrainingCorpus::fit(vec![residual(0.0), residual(0.6)]).unwrap()
}

fn weights(trainer: &HaarDetailProbeTrainer) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("probe.helw");
    helena_model::save_weights(trainer.probe(), &path).unwrap();
    std::fs::read(path).unwrap()
}

#[test]
fn residual_batch_rejects_invalid_shape_alignment_and_values() {
    assert!(HaarDetailResidualBatch::new(0, vec![0.0; 16]).is_err());
    assert!(HaarDetailResidualBatch::new(2, vec![0.0; 31]).is_err());
    assert!(HaarDetailResidualBatch::new(1, vec![0.0; 15]).is_err());
    let mut non_finite = vec![0.0; 16];
    non_finite[7] = f32::NAN;
    assert!(HaarDetailResidualBatch::new(1, non_finite).is_err());
}

#[test]
fn corpus_consumes_training_residuals_and_freezes_normalized_batches() {
    let corpus = corpus();
    assert_eq!(corpus.batches().len(), 2);
    assert_eq!(corpus.normalization().observations(), 32);
    for batch in corpus.batches() {
        assert_eq!(batch.channels(), 1);
        assert_eq!(batch.original_len(), 64);
        assert_eq!(batch.frames(), 16);
        assert_eq!(batch.normalization(), corpus.normalization().fingerprint());
    }
}

#[test]
fn perfect_band_reconstruction_has_zero_objective() {
    let corpus = corpus();
    let device = helena_model::cpu_device().autodiff();
    let target = corpus.batches()[0].tensors(&device).unwrap();
    let loss = HaarDetailProbeObjective::new(
        corpus.normalization().clone(),
        HaarDetailProbeObjectiveProfile::NormalizedL1,
        &device,
    )
    .unwrap()
    .forward(&target, &target)
    .unwrap();
    assert_eq!(loss.total.into_scalar::<f32>(), 0.0);
    assert_eq!(loss.band_l1.into_scalar::<f32>(), 0.0);
    assert_eq!(loss.waveform_l1.into_scalar::<f32>(), 0.0);
}

#[test]
fn synthesized_target_matches_host_haar_round_trip() {
    let raw = residual(0.2);
    let expected = raw.interleaved().to_vec();
    let corpus = HaarDetailTrainingCorpus::fit(vec![raw, residual(0.8)]).unwrap();
    let device = helena_model::cpu_device().autodiff();
    let target = corpus.batches()[0].tensors(&device).unwrap();
    let actual = synthesize(&target, corpus.normalization())
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    for (actual, expected) in actual.into_iter().zip(expected) {
        assert!((actual - expected).abs() <= 2.0e-6);
    }
}

#[test]
fn trainer_updates_only_its_probe_and_reports_fixed_components() {
    let corpus = corpus();
    let device = helena_model::cpu_device().autodiff();
    device.seed(23);
    let mut trainer = HaarDetailProbeTrainerConfig::new(1e-3, HaarDetailProbeConfig::default())
        .init(corpus.normalization().clone(), &device)
        .unwrap();
    let before = weights(&trainer);
    let metrics = trainer.train_step(&corpus.batches()[0]).unwrap();
    let after = weights(&trainer);

    assert_ne!(before, after);
    assert!(metrics.loss().is_finite());
    assert_eq!(metrics.scalars().len(), 6);
    assert!(metrics.scalars().contains_key(HAAR_DETAIL_BAND_L1_LOSS));
    assert!(metrics.scalars().contains_key(HAAR_DETAIL_WAVEFORM_L1_LOSS));
}

#[test]
fn trainer_constructs_the_requested_probe_topology() {
    let corpus = corpus();
    let device = helena_model::cpu_device().autodiff();
    let topology = HaarDetailProbeConfig::four_channel_v1();
    let mut trainer = HaarDetailProbeTrainerConfig::new(1e-3, topology)
        .init(corpus.normalization().clone(), &device)
        .unwrap();

    assert_eq!(trainer.probe().config(), topology);
    assert!(
        trainer
            .train_step(&corpus.batches()[0])
            .unwrap()
            .loss()
            .is_finite()
    );
}

#[test]
fn transient_profile_reports_its_spectral_term_and_provenance() {
    let corpus = HaarDetailTrainingCorpus::fit(vec![
        residual_with_samples(0.0, 1024),
        residual_with_samples(0.6, 1024),
    ])
    .unwrap();
    let device = helena_model::cpu_device().autodiff();
    device.seed(23);
    let mut trainer = HaarDetailProbeTrainerConfig::new(1e-3, HaarDetailProbeConfig::default())
        .with_objective(HaarDetailProbeObjectiveProfile::TransientSpectralV1)
        .init(corpus.normalization().clone(), &device)
        .unwrap();
    let metrics = trainer.train_step(&corpus.batches()[0]).unwrap();

    assert_eq!(
        trainer.objective_profile(),
        HaarDetailProbeObjectiveProfile::TransientSpectralV1
    );
    assert_eq!(metrics.scalars().len(), 7);
    assert!(
        metrics
            .scalars()
            .contains_key(HAAR_DETAIL_SPECTRAL_MAGNITUDE_LOSS)
    );
}

#[test]
fn transient_profile_rejects_short_aligned_batches_without_panicking() {
    let corpus = HaarDetailTrainingCorpus::fit(vec![
        residual_with_samples(0.0, 496),
        residual_with_samples(0.6, 496),
    ])
    .unwrap();
    let device = helena_model::cpu_device().autodiff();
    let mut trainer = HaarDetailProbeTrainerConfig::new(1e-3, HaarDetailProbeConfig::default())
        .with_objective(HaarDetailProbeObjectiveProfile::TransientSpectralV1)
        .init(corpus.normalization().clone(), &device)
        .unwrap();

    let error = trainer.train_step(&corpus.batches()[0]).unwrap_err();
    assert!(error.to_string().contains("at least 512 waveform samples"));
}

#[test]
fn trainer_rejects_a_batch_from_another_normalization() {
    let first = corpus();
    let second = HaarDetailTrainingCorpus::fit(vec![residual(1.1), residual(1.7)]).unwrap();
    let device = helena_model::cpu_device().autodiff();
    let mut trainer = HaarDetailProbeTrainerConfig::new(1e-3, HaarDetailProbeConfig::default())
        .init(first.normalization().clone(), &device)
        .unwrap();
    assert!(trainer.train_step(&second.batches()[0]).is_err());
}

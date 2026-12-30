use super::*;

#[test]
fn waveform_batch_rejects_empty() {
    assert!(WaveformBatch::mono(vec![]).is_err());
    assert!(WaveformBatch::new(0, vec![0.0; 8]).is_err());
    assert!(WaveformBatch::new(2, vec![0.0; 3]).is_err());
    assert!(WaveformBatch::mono(vec![0.0; 8]).is_ok());
    assert!(WaveformBatch::new(2, vec![0.0; 8]).is_ok());
}

#[test]
fn training_rejects_incompatible_reconstruction_and_smoothness_bases() {
    let plain = helena_model::cpu_device();
    let training = plain.clone().autodiff();
    let features = || MultiResolutionStftLoss::new(&[(16, 4)], &plain).unwrap();
    let init = |reconstruction, smoothness| {
        VaeTrainerConfig::new().init(
            &tiny_config(),
            reconstruction,
            VaeBetaSchedule::Constant,
            smoothness,
            VaeStepDiagnostics::none(),
            &training,
        )
    };
    let incompatible =
        VaeObjective::new(VaeReconstructionObjective::spectral_only(features()), 0.1).unwrap();
    let smoothness = InterpolationConsistency::new(features(), 1.0, 0.5).unwrap();
    for result in [
        init(incompatible, None),
        init(objective(0.1), Some(smoothness)),
    ] {
        assert!(
            matches!(result, Err(helena::Error::Validation(message)) if message.contains("STFT bases"))
        );
    }
}

#[test]
fn rejects_non_stride_aligned_clip() {
    let mut t = trainer(0.1, 1e-3);
    assert!(
        t.train_step(&WaveformBatch::mono(vec![0.1; 20]).unwrap())
            .is_err()
    );
}

#[test]
fn rejects_clip_shorter_than_stft_window() {
    let mut t = trainer(0.1, 1e-3);
    assert!(
        t.train_step(&WaveformBatch::mono(vec![0.1; 8]).unwrap())
            .is_err()
    );
}

#[test]
fn rejects_channel_mismatch() {
    let mut t = trainer(0.1, 1e-3);
    let stereo = WaveformBatch::new(2, vec![0.1; 32]).unwrap();
    assert!(t.train_step(&stereo).is_err());
}

#[test]
fn rejects_non_finite_sample() {
    let mut t = trainer(0.1, 1e-3);
    let mut samples = vec![0.1f32; 16];
    samples[3] = f32::NAN;
    assert!(
        t.train_step(&WaveformBatch::mono(samples).unwrap())
            .is_err()
    );
}

#[test]
fn trains_one_step_with_frame_energy_conditioning() {
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy(1);
    config.decoder.latent_dim = 3;
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &config,
            objective(0.1),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();

    let loss = t
        .train_step(&WaveformBatch::mono(vec![0.1; 16]).unwrap())
        .unwrap()
        .loss();

    assert!(loss.is_finite());
}

#[test]
fn trains_one_step_with_frame_energy_film_conditioning() {
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy_film(1);
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut trainer = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &config,
            objective(0.1),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();

    let loss = trainer
        .train_step(&WaveformBatch::mono(vec![0.1; 16]).unwrap())
        .unwrap()
        .loss();

    assert!(loss.is_finite());
}

#[test]
fn trains_one_step_with_frame_energy_body_film_conditioning() {
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut trainer = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &config,
            objective(0.1),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();

    let loss = trainer
        .train_step(&WaveformBatch::mono(vec![0.1; 16]).unwrap())
        .unwrap()
        .loss();

    assert!(loss.is_finite());
}

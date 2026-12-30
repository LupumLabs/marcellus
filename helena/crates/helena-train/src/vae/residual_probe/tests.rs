use std::num::NonZeroU64;

use burn::prelude::*;
use helena::Error;
use helena_model::vae::{Vae, VaeConditioningConfig};

use super::super::metrics::{
    RESIDUAL_PROBE_COMPLEX_STFT_LOSS, RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS,
    RESIDUAL_PROBE_RESIDUAL_L1_LOSS, RESIDUAL_PROBE_SPECTRAL_LOSS, RESIDUAL_PROBE_WAVEFORM_L1_LOSS,
};
use super::*;
use crate::Trainer;
use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::TrainStep;
use crate::vae::{
    ComplexStftLoss, FineDetailWaveformLoss, FrameEnergyVariationLoss, VaeReconstructionObjective,
    WaveformBatch, WaveformL1Loss,
};
use helena_model::NoiseBandSynthConfig;
use helena_model::vae::{
    CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, DecoderConfig,
    DecoderStageConfig, EncoderConfig, EncoderStageConfig, ResidualMaximumAmplitude, VaeConfig,
};

fn config() -> CausalResidualDecoderConfig {
    CausalResidualDecoderConfig::new(
        2,
        vec![CausalResidualDecoderStageConfig::new(4, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.5).unwrap(),
    )
    .with_base_channels(4)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1])
}

fn objective() -> ResidualProbeObjective {
    let device = helena_model::cpu_device().autodiff();
    ResidualProbeObjective::new(VaeReconstructionObjective::new(
        MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
        WaveformL1Loss::new(1.0).unwrap(),
        ComplexStftLoss::DISABLED,
        FineDetailWaveformLoss::new(1.0).unwrap(),
    ))
    .unwrap()
}

fn objective_with_frame_energy() -> ResidualProbeObjective {
    let device = helena_model::cpu_device().autodiff();
    ResidualProbeObjective::new(
        VaeReconstructionObjective::new(
            MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
            WaveformL1Loss::new(1.0).unwrap(),
            ComplexStftLoss::DISABLED,
            FineDetailWaveformLoss::new(1.0).unwrap(),
        )
        .with_frame_energy_variation(FrameEnergyVariationLoss::new(0.5, 4, 1e-4).unwrap()),
    )
    .unwrap()
}

fn batch() -> ResidualProbeBatch {
    let latent_frames = 4;
    let samples = config().samples_out(latent_frames);
    ResidualProbeBatch::new(
        2,
        latent_frames,
        vec![0.2, -0.1, 0.4, 0.3, -0.3, 0.5, 0.1, -0.2],
        1,
        vec![0.0; samples],
        (0..samples)
            .map(|index| (index as f32 * 0.4).sin() * 0.25)
            .collect(),
    )
    .unwrap()
}

fn frozen_vae() -> Vae {
    frozen_vae_with_conditioning(VaeConditioningConfig::Disabled)
}

fn frozen_vae_with_conditioning(conditioning: VaeConditioningConfig) -> Vae {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1]);
    let decoder_latent_dim = match conditioning {
        VaeConditioningConfig::FrameEnergy { channels } => 2 + channels,
        VaeConditioningConfig::Disabled
        | VaeConditioningConfig::FrameEnergyFilm { .. }
        | VaeConditioningConfig::FrameEnergyBodyFilm { .. } => 2,
    };
    let decoder = DecoderConfig::new(
        decoder_latent_dim,
        vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1]);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    let device = helena_model::cpu_device().autodiff();
    device.seed(11);
    let mut config = VaeConfig::new(encoder, decoder, synth);
    config.conditioning = conditioning;
    config.try_init(&device).unwrap()
}

fn weights(trainer: &ResidualProbeTrainer) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("probe.helw");
    helena_model::save_weights(trainer.decoder(), &path).unwrap();
    std::fs::read(path).unwrap()
}

#[test]
fn batch_rejects_invalid_shapes_and_non_finite_values() {
    assert!(ResidualProbeBatch::new(2, 2, vec![0.0; 3], 1, vec![0.0; 8], vec![0.0; 8]).is_err());
    assert!(ResidualProbeBatch::new(2, 2, vec![0.0; 4], 2, vec![0.0; 7], vec![0.0; 7]).is_err());
    assert!(
        ResidualProbeBatch::new(
            2,
            2,
            vec![0.0, f32::NAN, 0.0, 0.0],
            1,
            vec![0.0; 8],
            vec![0.0; 8]
        )
        .is_err()
    );
}

#[test]
fn objective_rejects_latent_skip_specific_loss() {
    let device = helena_model::cpu_device().autodiff();
    let fine_detail = FineDetailWaveformLoss::new(0.0)
        .unwrap()
        .with_latent_skip_correction_l1(1.0)
        .unwrap();
    let reconstruction: VaeReconstructionObjective = VaeReconstructionObjective::new(
        MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
        WaveformL1Loss::DISABLED,
        ComplexStftLoss::DISABLED,
        fine_detail,
    );
    assert!(ResidualProbeObjective::new(reconstruction).is_err());
}

#[test]
fn probe_rejects_mixed_placement_before_residual_arithmetic() {
    let device = helena_model::cpu_device();
    let plain = Tensor::<3>::zeros([1, 1, 8], &device);
    let train = Tensor::<3>::zeros([1, 1, 8], &device.autodiff());
    let score = objective();
    for (residual, carrier, name) in [
        (plain.clone(), train.clone(), "probe residual"),
        (train.clone(), plain, "probe carrier"),
    ] {
        let result = score.forward(residual, carrier, train.clone());
        assert!(matches!(result, Err(Error::Validation(message)) if message.contains(name)));
    }
}

#[test]
fn objective_rejects_incompatible_shapes_before_tensor_arithmetic() {
    let device = helena_model::cpu_device().autodiff();
    let residual = Tensor::<3>::zeros([1, 1, 7], &device);
    let carrier = Tensor::<3>::zeros([1, 1, 8], &device);
    let target = Tensor::<3>::zeros([1, 1, 8], &device);

    assert!(objective().forward(residual, carrier, target).is_err());
}

#[test]
fn objective_rejects_broadcastable_shapes() {
    let device = helena_model::cpu_device().autodiff();
    let residual = Tensor::<3>::zeros([1, 1, 8], &device);
    let carrier = Tensor::<3>::zeros([1, 1, 1], &device);
    let target = Tensor::<3>::zeros([1, 1, 8], &device);

    assert!(objective().forward(residual, carrier, target).is_err());
}

#[test]
fn freeze_uses_deterministic_mean_and_carrier_only_render() {
    let device = helena_model::cpu_device().autodiff();
    let waveform = WaveformBatch::mono(
        (0..32)
            .map(|index| (index as f32 * 0.2).sin() * 0.1)
            .collect(),
    )
    .unwrap();
    let vae = frozen_vae();
    let first = freeze_residual_probe_batch(&vae, &waveform, &device).unwrap();
    let second = freeze_residual_probe_batch(&vae, &waveform, &device).unwrap();

    assert_eq!(first.latent_dim(), 2);
    assert_eq!(first.latent_frames(), 4);
    assert_eq!(first.samples_per_channel(), 32);
    assert_eq!(first.latent(), second.latent());
    assert_eq!(first.carrier(), second.carrier());
    assert_eq!(first.target(), waveform.samples());
}

#[test]
fn grouped_freeze_matches_independent_windows() {
    let device = helena_model::cpu_device().autodiff();
    let waveforms = [
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.2).sin() * 0.1)
                .collect(),
        )
        .unwrap(),
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.3).cos() * 0.05)
                .collect(),
        )
        .unwrap(),
    ];
    let vae = frozen_vae();
    let independent = waveforms
        .iter()
        .map(|batch| freeze_residual_probe_batch(&vae, batch, &device).unwrap())
        .collect::<Vec<_>>();
    let grouped = freeze_residual_probe_batches(&vae, &waveforms, &device).unwrap();

    for (independent, grouped) in independent.iter().zip(&grouped) {
        assert_eq!(independent.latent(), grouped.latent());
        assert_eq!(independent.carrier(), grouped.carrier());
        assert_eq!(independent.target(), grouped.target());
    }
}

#[test]
fn grouped_freeze_matches_independent_frame_energy_windows() {
    let device = helena_model::cpu_device().autodiff();
    let waveforms = [
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.2).sin() * 0.1)
                .collect(),
        )
        .unwrap(),
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.3).cos() * 0.05)
                .collect(),
        )
        .unwrap(),
    ];
    let vae = frozen_vae_with_conditioning(VaeConditioningConfig::FrameEnergy { channels: 1 });
    let independent = waveforms
        .iter()
        .map(|batch| freeze_residual_probe_batch(&vae, batch, &device).unwrap())
        .collect::<Vec<_>>();
    let grouped = freeze_residual_probe_batches(&vae, &waveforms, &device).unwrap();

    for (independent, grouped) in independent.iter().zip(&grouped) {
        assert_eq!(independent.latent(), grouped.latent());
        assert_eq!(independent.carrier(), grouped.carrier());
        assert_eq!(independent.target(), grouped.target());
    }
}

#[test]
fn grouped_freeze_rejects_mismatched_autodiff_modes() {
    let batch = WaveformBatch::mono(vec![0.0; 32]).unwrap();
    let err = freeze_residual_probe_batch(&frozen_vae(), &batch, &helena_model::cpu_device())
        .unwrap_err();
    assert!(matches!(err, Error::Validation(message) if message.contains("autodiff")));
}

#[test]
fn grouped_freeze_rejects_mixed_shapes() {
    let device = helena_model::cpu_device().autodiff();
    let vae = frozen_vae();
    let batches = [
        WaveformBatch::mono(vec![0.0; 32]).unwrap(),
        WaveformBatch::mono(vec![0.0; 64]).unwrap(),
    ];

    let error = freeze_residual_probe_batches(&vae, &batches, &device).unwrap_err();

    assert!(matches!(error, Error::Validation(_)), "got {error:?}");
}

#[test]
#[cfg(target_pointer_width = "64")]
fn residual_probe_rejects_helw_headers_beyond_raw_capacity() {
    // Seven raw kernels fill 4 GiB. HELW v2 adds 224 bytes. Keep every weight lazy.
    let device = helena_model::cpu_device().autodiff();
    let mut cfg = CausalResidualDecoderConfig::new(
        50,
        vec![CausalResidualDecoderStageConfig::new(5_888, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.5).unwrap(),
    )
    .with_base_channels(14_464)
    .with_kernel_size(2)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1])
    .with_bias(false)
    .with_weight_normalization(helena_model::CausalWeightNormalization::None);
    assert_eq!(cfg.try_init(&device).unwrap().num_params(), 1 << 30);
    let trainer = ResidualProbeTrainerConfig::new(1e-3);
    assert!(matches!(
        trainer.init(&cfg, objective(), &device),
        Err(Error::Validation(msg)) if msg.contains("checkpoint weight capacity")
    ));
    cfg.latent_dim -= 1;
    assert!(trainer.init(&cfg, objective(), &device).is_ok());
}

#[test]
#[cfg(target_pointer_width = "64")]
fn normalized_probe_rejects_checkpoint_overflow_before_initialization() {
    let device = helena_model::cpu_device().autodiff();
    let normalized = helena_model::CausalWeightNormalization::PerOutputChannel;
    // Seven kernels and six gains fill 4 GiB before the 311 bytes of HELW v2 headers.
    let cfg = CausalResidualDecoderConfig::new(
        115,
        vec![CausalResidualDecoderStageConfig::new(8_162, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.5).unwrap(),
    )
    .with_base_channels(12_445)
    .with_kernel_size(2)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1])
    .with_bias(false)
    .with_weight_normalization(normalized);
    let trainer = ResidualProbeTrainerConfig::new(1e-3);
    let result = trainer.init_with_decoder(&cfg, objective(), &device, |_, _| {
        panic!("normalized decoder initialized before checkpoint admission")
    });
    assert!(matches!(
        result,
        Err(Error::Validation(msg)) if msg.contains("checkpoint weight capacity")
    ));
    let small = config().with_weight_normalization(normalized);
    trainer.init(&small, objective(), &device).unwrap();
}

#[test]
fn trainer_updates_only_probe_parameters_and_records_components() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(3);
    let mut trainer = ResidualProbeTrainerConfig::new(3e-3)
        .init(&config(), objective_with_frame_energy(), &device)
        .unwrap();
    let before = weights(&trainer);
    let data = vec![batch()];
    let metrics = Trainer::new(NonZeroU64::new(8).unwrap(), NonZeroU64::new(1).unwrap())
        .run(&mut trainer, &data, "residual-probe")
        .unwrap();

    assert_ne!(before, weights(&trainer));
    assert_eq!(metrics.steps, 8);
    assert!(metrics.loss_curve.iter().all(|(_, loss)| loss.is_finite()));
    let samples = &metrics.loss_samples;
    assert!(samples.iter().all(|sample| {
        sample
            .scalars
            .contains_key(RESIDUAL_PROBE_SPECTRAL_LOSS.as_str())
            && sample
                .scalars
                .contains_key(RESIDUAL_PROBE_WAVEFORM_L1_LOSS.as_str())
            && sample
                .scalars
                .contains_key(RESIDUAL_PROBE_COMPLEX_STFT_LOSS.as_str())
            && sample
                .scalars
                .contains_key(RESIDUAL_PROBE_RESIDUAL_L1_LOSS.as_str())
            && sample
                .scalars
                .contains_key(RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS.as_str())
    }));
}

#[test]
fn trainer_rejects_batch_that_does_not_match_probe_clock() {
    let device = helena_model::cpu_device().autodiff();
    let mut trainer = ResidualProbeTrainerConfig::new(1e-3)
        .init(&config(), objective(), &device)
        .unwrap();
    let mismatched =
        ResidualProbeBatch::new(2, 4, vec![0.0; 8], 1, vec![0.0; 15], vec![0.0; 15]).unwrap();
    assert!(trainer.train_step(&mismatched).is_err());
}

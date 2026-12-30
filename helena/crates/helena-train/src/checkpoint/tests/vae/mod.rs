use std::num::NonZeroU32;

use burn::tensor::{Tensor, TensorData};

use helena::{RecipeFingerprint, SampleRate, TimeBase};
use helena_model::{
    CausalWeightNormalization, DecoderConfig, DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig,
    DecoderStageConfig, EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig, Vae,
    VaeBetaSchedule, VaeConfig, VaeLatentSpread,
};

use crate::checkpoint::{VaeCheckpointMeta, VaeCheckpointSaveSpec, load_vae, save_vae_params};
use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::{SaveCheckpoint, TrainStep};
use crate::vae::{
    VaeObjective, VaeParams, VaeReconstructionObjective, VaeStepDiagnostics, VaeTrainer,
    VaeTrainerConfig, WaveformBatch,
};

/// A test recipe fingerprint minted through serde (transparent `sha256:` form).
fn recipe(tag: &str) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(helena::provenance::sha256_hex(
        tag.as_bytes()
    )))
    .expect("valid sha256 fingerprint")
}

fn tiny_time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(16_000).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

/// The composite-test regime: encoder stride `4*2 = 8` = decoder upsample `2*2 = 4`
/// times synth hop `2`, latent width 2, band count 4.
fn tiny_config() -> VaeConfig {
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

fn objective(beta: f64) -> VaeObjective {
    VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(16, 4)], &helena_model::cpu_device().autodiff())
                .unwrap(),
        ),
        beta,
    )
    .unwrap()
}

/// A trainer that has taken a few steps, so its weights are specific, not fresh init.
fn trained_with_config(config: VaeConfig, beta: f64) -> (VaeTrainer, usize) {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut trainer = VaeTrainerConfig::new()
        .with_learning_rate(1e-2)
        .init(
            &config,
            objective(beta),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let stride = trainer.params().encoder().total_stride();
    let samples: Vec<f32> = (0..4 * stride)
        .map(|i| (i as f32 * 0.3).sin() * 0.5)
        .collect();
    let batch = WaveformBatch::mono(samples).unwrap();
    for _ in 0..20 {
        trainer.train_step(&batch).unwrap();
    }
    (trainer, stride)
}

fn trained(beta: f64) -> (VaeTrainer, usize) {
    trained_with_config(tiny_config(), beta)
}

fn mono(time: usize) -> Tensor<3> {
    let data: Vec<f32> = (0..time).map(|i| (i as f32 * 0.37).sin()).collect();
    Tensor::from_data(
        TensorData::new(data, [1, 1, time]),
        &helena_model::cpu_device(),
    )
}

/// The RNG-free inference reconstruction: decode the posterior mean.
fn reconstruct(vae: &Vae, x: Tensor<3>) -> Tensor<3> {
    vae.decode(vae.encode(x).unwrap().mean).unwrap()
}

fn max_abs_diff(a: Tensor<3>, b: Tensor<3>) -> f32 {
    (a - b).abs().max().into_scalar::<f32>()
}

mod roundtrip;
mod validation;

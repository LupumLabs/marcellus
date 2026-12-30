use super::super::reconstruction::VaeReconstructionObjective;
use super::*;

use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::TrainStep;
use crate::vae::batch::WaveformBatch;
use crate::vae::metrics::*;
use burn::optim::GradientsParams;
use helena_model::{
    DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig,
    VaeConditioningConfig, VaeConfig, VaeLatentSpread, save_weights,
};

mod diagnostics;
mod inference;
mod latent_spread;
mod schedule;
mod smoothness;
mod training;
mod validation;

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

pub(super) fn tiny_stereo_config() -> VaeConfig {
    let mut config = tiny_config();
    config.encoder.in_channels = 2;
    config.decoder.bands = 8;
    config.synth.channels = 2;
    config
}

pub(super) fn objective(beta: f64) -> VaeObjective {
    VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(16, 4)], &helena_model::cpu_device().autodiff())
                .unwrap(),
        ),
        beta,
    )
    .unwrap()
}

pub(super) fn objective_with_latent_spread(beta: f64, window: usize) -> VaeObjective {
    VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(window, 4)], &helena_model::cpu_device().autodiff())
                .unwrap(),
        ),
        beta,
    )
    .unwrap()
    .with_latent_spread(VaeLatentSpread::new(0.05, 0.1).unwrap())
}

pub(super) fn trainer(beta: f64, lr: f64) -> VaeTrainer {
    trainer_with_schedule(beta, lr, VaeBetaSchedule::Constant)
}

pub(super) fn trainer_with_schedule(
    beta: f64,
    lr: f64,
    beta_schedule: VaeBetaSchedule,
) -> VaeTrainer {
    trainer_with_schedule_and_diagnostics(beta, lr, beta_schedule, VaeStepDiagnostics::none())
}

pub(super) fn trainer_with_schedule_and_diagnostics(
    beta: f64,
    lr: f64,
    beta_schedule: VaeBetaSchedule,
    diagnostics: VaeStepDiagnostics,
) -> VaeTrainer {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    VaeTrainerConfig::new()
        .with_learning_rate(lr)
        .init(
            &tiny_config(),
            objective(beta),
            beta_schedule,
            None,
            diagnostics,
            &device,
        )
        .unwrap()
}

pub(super) fn params_blob(trainer: &VaeTrainer) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("vae-params.helmlp");
    save_weights(trainer.params(), &path).unwrap();
    std::fs::read(path).unwrap()
}

pub(super) fn mean_latent_loss(trainer: &VaeTrainer, batch: &WaveformBatch) -> f32 {
    let channels = batch.channels() as usize;
    let frames = batch.frames();
    let samples = batch.channel_major_samples();
    let input = Tensor::<3>::from_data(
        TensorData::new(samples.clone(), [1, channels, frames]),
        &trainer.device,
    );
    let target = Tensor::<3>::from_data(
        TensorData::new(samples, [1, channels, frames]),
        &trainer.device,
    );
    let params = trainer.params();
    let posterior = params.encoder().forward(input).unwrap();
    let reconstruction = params
        .decoder()
        .forward(posterior.mean.clone())
        .unwrap()
        .into_waveform(&trainer.synth)
        .unwrap();
    trainer
        .objective
        .forward(reconstruction, target, &posterior)
        .unwrap()
        .total
        .into_scalar::<f32>()
}

pub(super) fn mean_latent_step(trainer: &mut VaeTrainer, batch: &WaveformBatch) -> f32 {
    let channels = batch.channels() as usize;
    let frames = batch.frames();
    let samples = batch.channel_major_samples();
    let input = Tensor::<3>::from_data(
        TensorData::new(samples.clone(), [1, channels, frames]),
        &trainer.device,
    );
    let target = Tensor::<3>::from_data(
        TensorData::new(samples, [1, channels, frames]),
        &trainer.device,
    );
    let posterior = trainer.params.get().encoder().forward(input).unwrap();
    let reconstruction = trainer
        .params
        .get()
        .decoder()
        .forward(posterior.mean.clone())
        .unwrap()
        .into_waveform(&trainer.synth)
        .unwrap();
    let total = trainer
        .objective
        .forward(reconstruction, target, &posterior)
        .unwrap()
        .total;
    let loss_value = total.clone().into_scalar::<f32>();
    assert!(
        loss_value.is_finite(),
        "mean-latent reconstruction loss is non-finite: {loss_value}"
    );
    let grads = GradientsParams::from_grads(total.backward(), trainer.params.get());
    let learning_rate = trainer.learning_rate;
    let optimizer = &mut trainer.optimizer;
    trainer
        .params
        .step(|params| optimizer.step(learning_rate, params, grads));
    loss_value
}

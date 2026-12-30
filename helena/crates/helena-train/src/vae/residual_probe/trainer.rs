use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use helena::{Error, Result};
use helena_model::vae::{CausalResidualDecoder, CausalResidualDecoderConfig};

use crate::trainer::{
    LearningRate, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    synchronize_backend,
};

use super::super::metrics::{
    RESIDUAL_PROBE_COMPLEX_STFT_LOSS, RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS,
    RESIDUAL_PROBE_RESIDUAL_L1_LOSS, RESIDUAL_PROBE_SPECTRAL_LOSS, RESIDUAL_PROBE_WAVEFORM_L1_LOSS,
};
use super::{ResidualProbeBatch, ResidualProbeObjective};

/// Optimizer policy for a residual probe.
#[derive(Clone, Copy, Debug)]
pub struct ResidualProbeTrainerConfig {
    learning_rate: f64,
}

impl ResidualProbeTrainerConfig {
    /// Adam with a conservative probe learning rate.
    pub const fn new(learning_rate: f64) -> Self {
        Self { learning_rate }
    }

    /// Initialize a fresh probe. The optimizer module contains only the residual decoder.
    pub fn init(
        self,
        config: &CausalResidualDecoderConfig,
        objective: ResidualProbeObjective,
        device: &Device,
    ) -> Result<ResidualProbeTrainer> {
        self.init_with_decoder(
            config,
            objective,
            device,
            CausalResidualDecoderConfig::try_init,
        )
    }

    pub(super) fn init_with_decoder(
        self,
        config: &CausalResidualDecoderConfig,
        objective: ResidualProbeObjective,
        device: &Device,
        initialize: fn(&CausalResidualDecoderConfig, &Device) -> Result<CausalResidualDecoder>,
    ) -> Result<ResidualProbeTrainer> {
        // Normalized kernels materialize when initializing their gains.
        config.validate_checkpoint_capacity()?;
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        objective.validate_training_device(device)?;
        let samples_per_latent_frame = config
            .total_upsample()
            .checked_mul(config.samples_per_frame)
            .ok_or_else(|| Error::validation("residual probe output framing overflows usize"))?;
        let objective_min_signal_len = objective.min_signal_len();
        let decoder = initialize(config, device)?;
        helena_model::weights::validate_weight_capacity(&decoder)?;
        Ok(ResidualProbeTrainer {
            decoder: SteppableModule::new(decoder),
            optimizer: AdamConfig::new().init(),
            objective,
            learning_rate: learning_rate.get(),
            latent_dim: config.latent_dim,
            channels: config.channels,
            samples_per_latent_frame,
            objective_min_signal_len,
            device: device.clone(),
        })
    }
}

/// Trainer whose only optimizable module is an independently owned residual decoder.
pub struct ResidualProbeTrainer {
    decoder: SteppableModule<CausalResidualDecoder>,
    optimizer: burn::optim::ModuleOptimizer,
    objective: ResidualProbeObjective,
    learning_rate: f64,
    latent_dim: usize,
    channels: usize,
    samples_per_latent_frame: usize,
    objective_min_signal_len: usize,
    device: Device,
}

impl ResidualProbeTrainer {
    /// Trainable residual decoder. No encoder or carrier is reachable here.
    pub fn decoder(&self) -> &CausalResidualDecoder {
        self.decoder.get()
    }

    fn validate_batch(&self, batch: &ResidualProbeBatch) -> Result<()> {
        if batch.latent_dim() != self.latent_dim || batch.channels() as usize != self.channels {
            return Err(Error::shape(
                vec![self.latent_dim, self.channels],
                vec![batch.latent_dim(), batch.channels() as usize],
            ));
        }
        let expected_samples = batch
            .latent_frames()
            .checked_mul(self.samples_per_latent_frame)
            .ok_or_else(|| Error::validation("residual probe batch framing overflows usize"))?;
        if batch.samples_per_channel() != expected_samples {
            return Err(Error::shape(
                vec![expected_samples],
                vec![batch.samples_per_channel()],
            ));
        }
        if expected_samples < self.objective_min_signal_len {
            return Err(Error::validation(format!(
                "residual probe waveform length {expected_samples} is shorter than the objective minimum {}",
                self.objective_min_signal_len
            )));
        }
        Ok(())
    }
}

impl TrainStep for ResidualProbeTrainer {
    type Batch = ResidualProbeBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.validate_batch(batch)?;
        let channels = batch.channels() as usize;
        let samples = batch.samples_per_channel();
        let latent = Tensor::<3>::from_data(
            TensorData::new(
                batch.latent().to_vec(),
                [1, batch.latent_dim(), batch.latent_frames()],
            ),
            &self.device,
        );
        let carrier = Tensor::<3>::from_data(
            TensorData::new(
                ResidualProbeBatch::channel_major(batch.carrier(), channels),
                [1, channels, samples],
            ),
            &self.device,
        );
        let target = Tensor::<3>::from_data(
            TensorData::new(
                ResidualProbeBatch::channel_major(batch.target(), channels),
                [1, channels, samples],
            ),
            &self.device,
        );
        let residual = self.decoder.get().forward(latent)?;
        let loss = self.objective.forward(residual, carrier, target)?;
        let metric_values = Tensor::cat(
            vec![
                loss.total.clone(),
                loss.reconstruction.spectral.clone(),
                loss.reconstruction.waveform_l1.clone(),
                loss.reconstruction.complex_stft.clone(),
                loss.reconstruction.fine_detail_waveform_l1.clone(),
                loss.reconstruction.frame_energy_variation.clone(),
            ],
            0,
        )
        .into_data()
        .try_to_vec::<f32>()
        .map_err(|error| {
            Error::validation(format!("residual probe metrics are not f32: {error}"))
        })?;
        let [
            loss_value,
            spectral,
            waveform_l1,
            complex_stft,
            residual_l1,
            frame_energy,
        ] = metric_values.as_slice()
        else {
            return Err(Error::validation(
                "residual probe metric transfer returned an invalid component count",
            ));
        };
        let mut metrics = TrainStepMetrics::new(*loss_value)?;
        metrics.insert_scalar(RESIDUAL_PROBE_SPECTRAL_LOSS.as_str(), *spectral)?;
        metrics.insert_scalar(RESIDUAL_PROBE_WAVEFORM_L1_LOSS.as_str(), *waveform_l1)?;
        metrics.insert_scalar(RESIDUAL_PROBE_COMPLEX_STFT_LOSS.as_str(), *complex_stft)?;
        metrics.insert_scalar(RESIDUAL_PROBE_RESIDUAL_L1_LOSS.as_str(), *residual_l1)?;
        metrics.insert_scalar(
            RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS.as_str(),
            *frame_energy,
        )?;

        let mut raw_grads = loss.total.backward();
        let grads = GradientsParams::from_module(&mut raw_grads, self.decoder.get());
        let optimizer = &mut self.optimizer;
        let learning_rate = self.learning_rate;
        self.decoder
            .step(|decoder| optimizer.step(learning_rate, decoder, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for ResidualProbeTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

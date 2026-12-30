use burn::config::Config;
use burn::optim::{AdamConfig, GradientsParams};
use burn::tensor::{Device, Tensor};
use helena::{Error, Result};
use helena_model::{WaveformMlp, WaveformMlpConfig};
use rand::SeedableRng;
use rand::rngs::StdRng;

use crate::objective::TermName;
use crate::trainer::{
    LearningRate, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    synchronize_backend,
};

use super::latent::{validate_latent_init_scale, validate_latent_table_shape};
use super::sampling::sampled_frame_indices_for_policy;
use super::{
    WaveformAutoDecoder, WaveformAutoDecoderFrameContext, WaveformAutoDecoderTarget,
    WaveformLatentTable, WaveformMlpSampling, WaveformMlpTrainingPolicy,
};

const WAVEFORM_AUTO_DECODER_MSE_LOSS: TermName = TermName("waveform_auto_decoder.mse_loss");
const WAVEFORM_LATENT_FIT_MSE_LOSS: TermName =
    TermName("waveform_auto_decoder.latent_fit_mse_loss");

/// Configuration for a direct waveform auto-decoder.
#[derive(Config, Debug)]
pub struct WaveformAutoDecoderTrainerConfig {
    /// Output waveform channels.
    pub channels: usize,
    /// Width of every hidden layer.
    pub hidden_dim: usize,
    /// Number of hidden ReLU layers.
    pub hidden_layers: usize,
    /// Sin/cos coordinate frequency bands.
    pub fourier_bands: usize,
    /// Slower global sin/cos bands appended after local window features.
    #[config(default = 0)]
    pub global_fourier_bands: usize,
    /// Learned latent rows available during joint decoder training.
    pub latent_count: usize,
    /// Width of each learned latent row.
    pub latent_dim: usize,
    /// Standard deviation for deterministic host-side latent initialization.
    #[config(default = 0.01)]
    pub latent_init_scale: f32,
    /// Adam learning rate.
    #[config(default = 1e-3)]
    pub learning_rate: f64,
}

impl WaveformAutoDecoderTrainerConfig {
    /// Initialize a direct waveform auto-decoder trainer with an explicit policy.
    pub fn init_with_policy(
        &self,
        device: &Device,
        policy: WaveformMlpTrainingPolicy,
    ) -> Result<WaveformAutoDecoderTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        validate_latent_table_shape(self.latent_count, self.latent_dim)?;
        validate_latent_init_scale(self.latent_init_scale)?;
        let decoder = WaveformMlpConfig::new(
            self.channels,
            self.hidden_dim,
            self.hidden_layers,
            self.fourier_bands,
        )
        .with_global_fourier_bands(self.global_fourier_bands)
        .with_latent_dim(self.latent_dim)
        .try_init(device)?;
        helena_model::weights::validate_weight_capacity(&decoder)?;
        let latents = WaveformLatentTable::new(
            self.latent_count,
            self.latent_dim,
            self.latent_init_scale,
            policy.seed() ^ 0xdec0_de00_dec0_de00,
            device,
        )?;
        Ok(WaveformAutoDecoderTrainer {
            model: SteppableModule::new(WaveformAutoDecoder::new(decoder, latents)),
            optimizer: AdamConfig::new().init(),
            learning_rate: learning_rate.get(),
            channels: self.channels,
            sampling: policy.sampling(),
            rng: StdRng::seed_from_u64(policy.seed()),
            device: device.clone(),
        })
    }
}

/// A direct coordinate+latent waveform trainer.
pub struct WaveformAutoDecoderTrainer {
    model: SteppableModule<WaveformAutoDecoder>,
    optimizer: burn::optim::ModuleOptimizer,
    learning_rate: f64,
    channels: usize,
    sampling: WaveformMlpSampling,
    rng: StdRng,
    device: Device,
}

impl WaveformAutoDecoderTrainer {
    /// The model under training.
    pub fn model(&self) -> &WaveformAutoDecoder {
        self.model.get()
    }

    fn sampled_frame_indices(&mut self, target_frames: usize) -> Result<Option<Vec<usize>>> {
        sampled_frame_indices_for_policy(self.sampling, &mut self.rng, target_frames)
    }
}

impl TrainStep for WaveformAutoDecoderTrainer {
    type Batch = WaveformAutoDecoderTarget;

    fn train_step(&mut self, batch: &WaveformAutoDecoderTarget) -> Result<TrainStepMetrics> {
        let channels = usize::from(batch.channels());
        if channels != self.channels {
            return Err(Error::validation(format!(
                "waveform_auto_decoder training clip has {channels} channel(s), but the model expects {}",
                self.channels
            )));
        }

        let (pred, target) = match self.sampled_frame_indices(batch.frames())? {
            Some(indices) => {
                let (coordinates, latent_indices) = batch.frame_context().sampled(&indices)?;
                (
                    self.model()
                        .forward_context(&coordinates, &latent_indices)?,
                    batch.sampled_tensor(&indices, &self.device)?,
                )
            }
            None => (
                self.model().forward_context(
                    batch.frame_context().coordinates(),
                    batch.frame_context().latent_indices(),
                )?,
                batch.full_tensor(&self.device),
            ),
        };
        let diff = pred - target;
        let loss = diff.clone().mul(diff).mean();
        let loss_value = loss.clone().into_scalar::<f32>();
        let mut metrics = TrainStepMetrics::new(loss_value)?;
        metrics.insert_scalar(WAVEFORM_AUTO_DECODER_MSE_LOSS, f64::from(loss_value))?;

        let grads = loss.backward();
        let grads = GradientsParams::from_grads(grads, self.model.get());

        let learning_rate = self.learning_rate;
        let optimizer = &mut self.optimizer;
        self.model
            .step(|model| optimizer.step(learning_rate, model, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for WaveformAutoDecoderTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

/// Latent-only trainer for probing a frozen auto-decoder on held-out windows.
pub struct WaveformLatentFitTrainer<'a> {
    decoder: &'a WaveformMlp,
    latents: SteppableModule<WaveformLatentTable>,
    optimizer: burn::optim::ModuleOptimizer,
    learning_rate: f64,
    channels: usize,
    sampling: WaveformMlpSampling,
    rng: StdRng,
    device: Device,
}

pub(crate) fn init_waveform_latent_fit_trainer<'a>(
    decoder: &'a WaveformMlp,
    latent_count: usize,
    init_scale: f32,
    learning_rate: f64,
    sampling: WaveformMlpSampling,
    seed: u64,
    device: &Device,
) -> Result<WaveformLatentFitTrainer<'a>> {
    if decoder.latent_dim() == 0 {
        return Err(Error::validation(
            "waveform_auto_decoder latent fitting requires a decoder with latent_dim > 0",
        ));
    }
    let learning_rate = LearningRate::new(learning_rate)?;
    crate::runtime::require_training_device(device)?;
    let latents = WaveformLatentTable::new(
        latent_count,
        decoder.latent_dim(),
        init_scale,
        seed ^ 0x51a7_e000_51a7_e000,
        device,
    )?;
    Ok(WaveformLatentFitTrainer {
        decoder,
        latents: SteppableModule::new(latents),
        optimizer: AdamConfig::new().init(),
        learning_rate: learning_rate.get(),
        channels: decoder.channels(),
        sampling,
        rng: StdRng::seed_from_u64(seed),
        device: device.clone(),
    })
}

impl<'a> WaveformLatentFitTrainer<'a> {
    /// Render a context with the fitted latents.
    pub fn render(&self, context: &WaveformAutoDecoderFrameContext) -> Result<Tensor<2>> {
        let latents = self.latents.get().frame_latents(context.latent_indices())?;
        self.decoder
            .forward_coordinate_latents(context.coordinates(), latents)
    }

    fn sampled_frame_indices(&mut self, target_frames: usize) -> Result<Option<Vec<usize>>> {
        sampled_frame_indices_for_policy(self.sampling, &mut self.rng, target_frames)
    }
}

impl TrainStep for WaveformLatentFitTrainer<'_> {
    type Batch = WaveformAutoDecoderTarget;

    fn train_step(&mut self, batch: &WaveformAutoDecoderTarget) -> Result<TrainStepMetrics> {
        let channels = usize::from(batch.channels());
        if channels != self.channels {
            return Err(Error::validation(format!(
                "waveform_auto_decoder latent-fit clip has {channels} channel(s), but the decoder emits {}",
                self.channels
            )));
        }

        let (pred, target) = match self.sampled_frame_indices(batch.frames())? {
            Some(indices) => {
                let (coordinates, latent_indices) = batch.frame_context().sampled(&indices)?;
                let latents = self.latents.get().frame_latents(&latent_indices)?;
                (
                    self.decoder
                        .forward_coordinate_latents(&coordinates, latents)?,
                    batch.sampled_tensor(&indices, &self.device)?,
                )
            }
            None => {
                let latents = self
                    .latents
                    .get()
                    .frame_latents(batch.frame_context().latent_indices())?;
                (
                    self.decoder
                        .forward_coordinate_latents(batch.frame_context().coordinates(), latents)?,
                    batch.full_tensor(&self.device),
                )
            }
        };
        let diff = pred - target;
        let loss = diff.clone().mul(diff).mean();
        let loss_value = loss.clone().into_scalar::<f32>();
        let mut metrics = TrainStepMetrics::new(loss_value)?;
        metrics.insert_scalar(WAVEFORM_LATENT_FIT_MSE_LOSS, f64::from(loss_value))?;

        let grads = loss.backward();
        let grads = GradientsParams::from_grads(grads, self.latents.get());

        let learning_rate = self.learning_rate;
        let optimizer = &mut self.optimizer;
        self.latents
            .step(|latents| optimizer.step(learning_rate, latents, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for WaveformLatentFitTrainer<'_> {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

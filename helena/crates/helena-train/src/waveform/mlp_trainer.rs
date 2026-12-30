use burn::config::Config;
use burn::optim::{AdamConfig, GradientsParams};
use burn::tensor::Device;
use helena::{Error, Result};
use helena_model::{WaveformMlp, WaveformMlpConfig};
use rand::SeedableRng;
use rand::rngs::StdRng;

use crate::objective::TermName;
use crate::trainer::{
    LearningRate, SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics,
    synchronize_backend,
};

use super::sampling::sampled_frame_indices_for_policy;
use super::{WaveformMlpSampling, WaveformMlpTarget, WaveformMlpTrainingPolicy};

const WAVEFORM_MLP_MSE_LOSS: TermName = TermName("waveform_mlp.mse_loss");

/// Optimizer configuration for a [`WaveformMlpTrainer`].
#[derive(Config, Debug)]
pub struct WaveformMlpTrainerConfig {
    /// Output waveform channels.
    pub channels: usize,
    /// Width of every hidden layer.
    pub hidden_dim: usize,
    /// Number of hidden ReLU layers.
    pub hidden_layers: usize,
    /// Sin/cos coordinate frequency bands.
    pub fourier_bands: usize,
    /// Optional slower global sin/cos bands appended after local window features.
    #[config(default = 0)]
    pub global_fourier_bands: usize,
    /// Adam learning rate.
    #[config(default = 1e-3)]
    pub learning_rate: f64,
}

impl WaveformMlpTrainerConfig {
    /// Initialize a direct waveform trainer.
    pub fn init(&self, device: &Device) -> Result<WaveformMlpTrainer> {
        self.init_with_policy(device, WaveformMlpTrainingPolicy::full(0))
    }

    /// Initialize a direct waveform trainer with an explicit training policy.
    pub fn init_with_policy(
        &self,
        device: &Device,
        policy: WaveformMlpTrainingPolicy,
    ) -> Result<WaveformMlpTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        let model = WaveformMlpConfig::new(
            self.channels,
            self.hidden_dim,
            self.hidden_layers,
            self.fourier_bands,
        )
        .with_global_fourier_bands(self.global_fourier_bands)
        .try_init(device)?;
        helena_model::weights::validate_weight_capacity(&model)?;
        crate::runtime::lock_training_defaults(device)?;
        Ok(WaveformMlpTrainer {
            model: SteppableModule::new(model),
            optimizer: AdamConfig::new().init(),
            learning_rate: learning_rate.get(),
            channels: self.channels,
            sampling: policy.sampling(),
            rng: StdRng::seed_from_u64(policy.seed()),
            device: device.clone(),
        })
    }
}

/// A direct coordinate-to-waveform trainer.
pub struct WaveformMlpTrainer {
    model: SteppableModule<WaveformMlp>,
    optimizer: burn::optim::ModuleOptimizer,
    learning_rate: f64,
    channels: usize,
    sampling: WaveformMlpSampling,
    rng: StdRng,
    device: Device,
}

impl WaveformMlpTrainer {
    /// The model under training.
    pub fn model(&self) -> &WaveformMlp {
        self.model.get()
    }

    /// Sampling mode used during optimization.
    pub fn sampling(&self) -> WaveformMlpSampling {
        self.sampling
    }

    #[cfg(test)]
    pub(super) fn device(&self) -> &Device {
        &self.device
    }

    fn sampled_frame_indices(&mut self, target_frames: usize) -> Result<Option<Vec<usize>>> {
        sampled_frame_indices_for_policy(self.sampling, &mut self.rng, target_frames)
    }
}

impl TrainStep for WaveformMlpTrainer {
    type Batch = WaveformMlpTarget;

    fn train_step(&mut self, batch: &WaveformMlpTarget) -> Result<TrainStepMetrics> {
        let channels = usize::from(batch.channels());
        if channels != self.channels {
            return Err(Error::validation(format!(
                "waveform_mlp training clip has {channels} channel(s), but the model expects {}",
                self.channels
            )));
        }

        let (pred, target) = match self.sampled_frame_indices(batch.frames())? {
            Some(indices) => {
                let coordinates = batch.frame_context().sampled_coordinates(&indices)?;
                (
                    self.model().forward_coordinates(&coordinates)?,
                    batch.sampled_tensor(&indices, &self.device)?,
                )
            }
            None => (
                self.model()
                    .forward_coordinates(batch.frame_context().coordinates())?,
                batch.full_tensor(&self.device),
            ),
        };
        let diff = pred - target;
        let loss = diff.clone().mul(diff).mean();
        let loss_value = loss.clone().into_scalar::<f32>();
        let mut metrics = TrainStepMetrics::new(loss_value)?;
        metrics.insert_scalar(WAVEFORM_MLP_MSE_LOSS, f64::from(loss_value))?;

        let grads = loss.backward();
        let grads = GradientsParams::from_grads(grads, self.model.get());

        let learning_rate = self.learning_rate;
        let optimizer = &mut self.optimizer;
        self.model
            .step(|model| optimizer.step(learning_rate, model, grads));
        Ok(metrics)
    }
}

impl SynchronizedTrainStep for WaveformMlpTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

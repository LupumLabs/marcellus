use burn::config::Config;
use burn::optim::AdamConfig;
use burn::tensor::Device;
use helena::{Error, Result};
use helena_model::MlpConfig;

use super::trainer::MlpTrainer;
use crate::trainer::{LearningRate, SteppableModule};

/// Configuration for an [`MlpTrainer`].
#[derive(Config, Debug)]
pub struct MlpTrainerConfig {
    /// Width of the `z_global` conditioning vector.
    pub cond_dim: usize,
    /// Hidden width of the MLP.
    pub hidden_dim: usize,
    /// Width of each continuous audio-latent frame.
    pub latent_dim: usize,
    /// Adam learning rate.
    #[config(default = 1e-3)]
    pub learning_rate: f64,
}

impl MlpTrainerConfig {
    /// Initialize a trainer on `device`.
    ///
    /// The finite-positive learning-rate invariant is validated *once* here through the
    /// one [`LearningRate`] definition, not re-checked per step, so an invalid rate fails
    /// closed at construction rather than on the first optimizer step.
    pub fn init(&self, device: &Device) -> Result<MlpTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        crate::runtime::require_training_device(device)?;
        let width = self
            .cond_dim
            .checked_add(1)
            .ok_or_else(|| Error::validation("MLP conditioning width plus time overflows usize"))?;
        let model = MlpConfig::new(width, self.hidden_dim, self.latent_dim).init(device);
        model.validate_widths()?;
        // An unstepped trainer can project an inference model immediately.
        helena_model::weights::validate_weight_capacity(&model)?;
        crate::runtime::lock_training_defaults(device)?;
        Ok(MlpTrainer {
            model: SteppableModule::new(model),
            optimizer: AdamConfig::new().init(),
            learning_rate: learning_rate.get(),
            cond_dim: self.cond_dim,
            latent_dim: self.latent_dim,
            device: device.clone(),
        })
    }
}

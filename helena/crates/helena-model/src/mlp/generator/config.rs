use burn::tensor::Device;
use std::path::Path;

use burn::config::Config;
use helena::{Error, Result, TimeBase};

use super::super::MlpConfig;
use super::runtime::{MlpGenerator, lock_f32_defaults, require_f32_defaults};

/// Configuration for the baseline [`MlpGenerator`].
///
/// The latent clock is a [`TimeBase`] (sample rate over stride), not a bare
/// `latent_hz` float: the frame rate is exact integer arithmetic and the codec
/// side supplies the same clock, so the generator's frame count and the decoder's
/// clock cannot drift.
#[derive(Config, Debug)]
pub struct MlpGeneratorConfig {
    /// Width of the `z_global` conditioning vector consumed for a clip.
    pub cond_dim: usize,
    /// Hidden width of the MLP.
    pub hidden_dim: usize,
    /// Width of each emitted continuous audio-latent frame.
    pub latent_dim: usize,
    /// Latent clock: the frame rate the generator emits on.
    pub time_base: TimeBase,
}

impl MlpGeneratorConfig {
    /// The underlying [`MlpConfig`]. The extra input slot is the frame time.
    pub(in crate::mlp) fn mlp_config(&self) -> Result<MlpConfig> {
        let input_dim = self
            .cond_dim
            .checked_add(1)
            .ok_or_else(|| Error::validation("MLP input width overflows usize"))?;
        Ok(MlpConfig::new(input_dim, self.hidden_dim, self.latent_dim))
    }

    /// Build a lazy inference generator on an F32 device without autodiff.
    pub fn init(&self, device: &Device) -> Result<MlpGenerator> {
        let device = device.clone().without_autodiff();
        let mlp = self.mlp_config()?.init(&device);
        mlp.validate_widths()?;
        crate::weights::validate_weight_capacity(&mlp)?;
        lock_f32_defaults(&device)?;
        Ok(MlpGenerator {
            mlp,
            device,
            cond_dim: self.cond_dim,
            latent_dim: self.latent_dim,
            time_base: self.time_base,
        })
    }

    /// Restore a runnable generator from weights saved by [`crate::Mlp::save_weights`].
    pub fn load_generator(&self, path: impl AsRef<Path>, device: &Device) -> Result<MlpGenerator> {
        let config = self.mlp_config()?;
        require_f32_defaults(device.settings().float_dtype)?;
        let model = config.load_weights(path, device)?;
        MlpGenerator::from_model(model, self.time_base)
    }
}

use std::path::Path;

use burn::prelude::*;
use burn::tensor::TensorData;

use helena::diffusion::NoiseLevel;
use helena::{Error, Result};

use crate::mlp::{Mlp, MlpConfig};

use super::contract::{Conditioning, Denoiser, DenoiserConfig};
use super::embedding::noise_embedding;

/// Configuration for an [`MlpDenoiser`].
#[derive(Config, Debug)]
pub struct MlpDenoiserConfig {
    /// Width of an `x_t` frame and of a predicted velocity frame.
    pub latent_dim: usize,
    /// Width of the `z_global` conditioning vector.
    pub cond_dim: usize,
    /// Width of the noise-level embedding.
    pub time_dim: usize,
    /// Hidden width of the underlying [`Mlp`].
    pub hidden_dim: usize,
}

impl MlpDenoiserConfig {
    fn mlp_config(&self) -> MlpConfig {
        let input_dim = self
            .latent_dim
            .checked_add(self.time_dim)
            .and_then(|x| x.checked_add(self.cond_dim))
            .expect("denoiser dimensions (latent + time + cond) overflow usize");
        MlpConfig::new(input_dim, self.hidden_dim, self.latent_dim)
    }

    /// Initialize the denoiser on `device`.
    pub fn init(&self, device: &Device) -> MlpDenoiser {
        MlpDenoiser {
            mlp: self.mlp_config().init(device),
            latent_dim: self.latent_dim,
            cond_dim: self.cond_dim,
            time_dim: self.time_dim,
        }
    }

    /// Restore a runnable denoiser from weights saved by [`Mlp::save_weights`].
    pub fn load_denoiser(&self, path: impl AsRef<Path>, device: &Device) -> Result<MlpDenoiser> {
        let model = self.mlp_config().load_weights(path, device)?;
        MlpDenoiser::from_model(model, self.cond_dim, self.time_dim)
    }
}

impl DenoiserConfig for MlpDenoiserConfig {
    type Denoiser = MlpDenoiser;

    fn build_denoiser(&self, device: &Device) -> MlpDenoiser {
        self.init(device)
    }

    fn dims(&self) -> (usize, usize, usize) {
        (self.latent_dim, self.cond_dim, self.time_dim)
    }
}

/// The minimal v-prediction denoiser.
#[derive(Module, Debug)]
pub struct MlpDenoiser {
    mlp: Mlp,
    latent_dim: usize,
    cond_dim: usize,
    time_dim: usize,
}

impl MlpDenoiser {
    /// Wrap an already-trained or checkpoint-reloaded [`Mlp`] as a denoiser.
    pub fn from_model(model: Mlp, cond_dim: usize, time_dim: usize) -> Result<Self> {
        model.validate_widths()?;
        let (input_dim, latent_dim) = model.io_dims();
        let expected = latent_dim
            .checked_add(time_dim)
            .and_then(|x| x.checked_add(cond_dim));
        if expected != Some(input_dim) {
            return Err(Error::validation(format!(
                "denoiser model input width {input_dim} must equal latent_dim {latent_dim} \
                 + time_dim {time_dim} + cond_dim {cond_dim}"
            )));
        }
        Ok(Self {
            mlp: model,
            latent_dim,
            cond_dim,
            time_dim,
        })
    }

    /// The wrapped network.
    pub fn model(&self) -> &Mlp {
        &self.mlp
    }

    /// Consume the denoiser into its network.
    pub fn into_model(self) -> Mlp {
        self.mlp
    }

    /// Inherent shorthand for [`Denoiser::forward`].
    pub fn forward(
        &self,
        x_t: Tensor<2>,
        level: NoiseLevel,
        cond: Conditioning,
    ) -> Result<Tensor<2>> {
        <Self as Denoiser>::forward(self, x_t, level, cond)
    }

    /// Inherent shorthand for [`Denoiser::dims`].
    pub fn dims(&self) -> (usize, usize, usize) {
        <Self as Denoiser>::dims(self)
    }
}

impl Denoiser for MlpDenoiser {
    fn has_exact_lazy_shapes(&self) -> bool {
        true
    }

    /// The channel-mixing baseline has no temporal mixer, so `cond.temporal` is
    /// ignored; only `cond.global` enters the network.
    fn forward(&self, x_t: Tensor<2>, level: NoiseLevel, cond: Conditioning) -> Result<Tensor<2>> {
        let device = cond.validate_for(self, &x_t)?;
        self.validate_parameters(&device)?;
        let frames = x_t.dims()[0];
        let embedding = noise_embedding(level, self.time_dim);
        let embedding =
            Tensor::<2>::from_data(TensorData::new(embedding, [1, self.time_dim]), &device)
                .repeat_dim(0, frames);

        let input = Tensor::cat(vec![x_t, embedding, cond.global], 1);
        self.mlp.validate_input_width(&input)?;
        let v_hat = self.mlp.forward_prevalidated(input);
        debug_assert_eq!(v_hat.dims(), [frames, self.latent_dim]);
        Ok(v_hat)
    }

    fn dims(&self) -> (usize, usize, usize) {
        (self.latent_dim, self.cond_dim, self.time_dim)
    }

    fn validate_architecture(&self) -> Result<()> {
        self.mlp.validate_widths()?;
        let (input, output) = self.mlp.io_dims();
        let expected = self
            .latent_dim
            .checked_add(self.time_dim)
            .and_then(|n| n.checked_add(self.cond_dim));
        if expected != Some(input) || output != self.latent_dim {
            return Err(Error::validation(
                "MLP widths must match the denoiser dimensions",
            ));
        }
        Ok(())
    }

    fn validate_for_save(&self) -> Result<()> {
        self.validate_architecture()?;
        self.mlp.materialize_checked()
    }

    fn validate_parameters(&self, device: &Device) -> Result<()> {
        self.validate_architecture()?;
        self.mlp.materialize_checked()?;
        crate::validate_module_placement(self, device, burn::tensor::DType::F32)
    }

    fn device(&self) -> Device {
        self.mlp.device()
    }
}

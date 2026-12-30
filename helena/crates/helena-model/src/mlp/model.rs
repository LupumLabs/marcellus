use std::path::Path;

use burn::nn::{Linear, LinearConfig};
use burn::prelude::*;
use burn::tensor::activation::relu;

use helena::{Error, Result};

use crate::weights;

/// A two-layer perceptron applied over the last dimension: `[n, in] -> [n, out]`.
#[derive(Module, Debug)]
pub struct Mlp {
    input: Linear,
    output: Linear,
}

impl Mlp {
    /// Check both layers before materializing parameters. A zero fan-in gives
    /// Burn's Kaiming initializer an infinite bound, including for the bias.
    pub fn validate_widths(&self) -> Result<()> {
        for layer in [&self.input, &self.output] {
            let shape = layer.weight.lazy_shape();
            if shape.rank() != 2 || shape.contains(&0) {
                return Err(Error::validation("MLP layer widths must be positive"));
            }
            if layer
                .bias
                .as_ref()
                .is_none_or(|b| b.lazy_shape().iter().copied().ne([shape[1]]))
            {
                return Err(Error::validation(
                    "MLP bias width must match the layer output",
                ));
            }
        }
        if self.input.weight.lazy_shape()[1] != self.output.weight.lazy_shape()[0] {
            return Err(Error::validation("MLP hidden widths must match"));
        }
        Ok(())
    }

    // After lazy validation, enforce the same layout across Burn init_mapper.
    pub(crate) fn materialize_checked(&self) -> Result<()> {
        weights::validate_weight_capacity(self)?;
        for layer in [&self.input, &self.output] {
            if layer.weight.lazy_shape().dims::<2>() != layer.weight.dims()
                || layer
                    .bias
                    .as_ref()
                    .is_none_or(|b| b.lazy_shape().dims::<1>() != b.dims())
            {
                return Err(Error::validation("MLP width changed during initialization"));
            }
        }
        Ok(())
    }

    /// Forward a `[n, in_features]` batch to `[n, out_features]`.
    pub fn forward(&self, x: Tensor<2>) -> Result<Tensor<2>> {
        self.validate_widths()?;
        self.validate_input_width(&x)?;
        self.materialize_checked()?;
        crate::validate_module_placement(self, &x.device(), x.dtype())?;
        Ok(self.forward_prevalidated(x))
    }

    pub(crate) fn validate_input_width(&self, x: &Tensor<2>) -> Result<()> {
        let [rows, width] = x.dims();
        let (expected, _) = self.io_dims();
        if width != expected {
            return Err(Error::shape(vec![rows, expected], vec![rows, width]));
        }
        Ok(())
    }

    // The denoiser checks parameters before it allocates the embedding.
    pub(crate) fn forward_prevalidated(&self, x: Tensor<2>) -> Tensor<2> {
        let hidden = relu(self.input.forward(x));
        self.output.forward(hidden)
    }

    /// The MLP's `(in_features, out_features)`, derived from the layer shapes.
    ///
    /// Burn stores linear weights as `[d_input, d_output]`, the layout `forward`
    /// consumes. [`crate::MlpGenerator::from_model`] uses this instead of trusting
    /// separately supplied dimensions.
    pub fn io_dims(&self) -> (usize, usize) {
        let [in_features, _hidden] = self.input.weight.lazy_shape().dims();
        let [_hidden, out_features] = self.output.weight.lazy_shape().dims();
        (in_features, out_features)
    }

    /// The device the model parameters live on.
    pub fn device(&self) -> Device {
        self.input.weight.lazy_device()
    }

    /// Serialize weights to helena's keyed f32 checkpoint format.
    ///
    /// Restore with [`MlpConfig::load_weights`] or
    /// [`crate::MlpGeneratorConfig::load_generator`]. The write is atomic and
    /// mode-preserving through [`crate::weights`], which checks exact one-to-one
    /// parameter coverage on reload.
    pub fn save_weights(&self, path: impl AsRef<Path>) -> Result<()> {
        self.validate_widths()?;
        self.materialize_checked()?;
        weights::save_weights(self, path)
    }
}

/// Configuration for an [`Mlp`]: input, hidden, and output widths.
#[derive(Config, Debug)]
pub struct MlpConfig {
    pub input_dim: usize,
    pub hidden_dim: usize,
    pub output_dim: usize,
}

impl MlpConfig {
    /// Initialize the module's layers on `device`.
    pub fn init(&self, device: &Device) -> Mlp {
        let layer = |input, output| {
            let config = LinearConfig::new(input, output);
            // Generic Burn projection and HELW traversal can reach this lazy
            // skeleton without passing through the checked MLP entry points.
            if input == 0 {
                config
                    .with_initializer(burn::nn::Initializer::Zeros)
                    .init(device)
            } else {
                config.init(device)
            }
        };
        Mlp {
            input: layer(self.input_dim, self.hidden_dim),
            output: layer(self.hidden_dim, self.output_dim),
        }
    }

    /// Restore this architecture from weights written by [`Mlp::save_weights`].
    ///
    /// The initialized skeleton fixes every tensor's rank and shape. Wrong magic,
    /// truncated input, shape mismatch, or trailing bytes become
    /// [`helena::Error::Checkpoint`]; read failures remain [`helena::Error::Io`].
    pub fn load_weights(&self, path: impl AsRef<Path>, device: &Device) -> Result<Mlp> {
        let model = self.init(device);
        model.validate_widths()?;
        weights::load_declared_weights(model, path)
    }
}

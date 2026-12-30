use std::num::NonZeroU32;

use burn::nn::conv::Conv1dConfig;
use burn::nn::{Initializer, PaddingConfig1d};
use burn::prelude::*;
use burn::tensor::{DType, FloatDType};
use helena::{CausalLayer, Error, Result};
use serde::{Deserialize, Serialize};

use super::conv::CausalConv1d;
use super::upsample::CausalConvUp1d;

/// Upper bound on input/output channel width. Mirrors the U-Net's `MAX_WIDTH`
/// so the two conv stacks share one resource ceiling.
pub(super) const MAX_CHANNELS: usize = 1 << 14;
/// Upper bound on kernel taps. Audio causal convs use small kernels (RAVE: 3);
/// the cap only fails closed against a pathological config.
pub(super) const MAX_KERNEL: usize = 1 << 8;
/// Upper bound on dilation. Dilated residual stacks reach a few hundred; the cap
/// bounds the left-context a single layer can demand.
pub(super) const MAX_DILATION: usize = 1 << 12;
/// Upper bound on resampling stride. Encoders/decoders compose small per-layer
/// factors (2-8) into the total rate change; the cap fails closed against a
/// pathological config and keeps the fanned-out upsampler width below overflow.
pub(super) const MAX_STRIDE: usize = 1 << 8;
/// Upper bound on per-layer streaming memory `(kernel_size - 1) * dilation`,
/// bounding the cache a stream must hold independent of the other caps.
const MAX_LEFT_CONTEXT: usize = 1 << 20;

/// Weight reparameterization applied inside a causal convolution.
///
/// `None` preserves Burn's raw `Conv1d` parameterization and checkpoint layout.
/// `PerOutputChannel` uses `w = exp(log_g) * v / ||v||` for each output
/// channel's `[channels_in, kernel]` vector. It has no activation-time
/// statistics, so it preserves streaming equivalence.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CausalWeightNormalization {
    /// Raw convolution weights.
    #[default]
    None,
    /// One positive learned gain per output channel. Requires a precision
    /// whose normal range includes the normalization floor.
    PerOutputChannel,
}

impl CausalWeightNormalization {
    pub(crate) fn validate_precision(self, dtype: DType) -> Result<()> {
        // Accelerators may flush subnormal denominators to zero.
        if self == Self::PerOutputChannel
            && dtype
                .finfo()
                .is_none_or(|info| f64::from(super::conv::WEIGHT_NORM_EPS) < info.min_positive)
        {
            return Err(Error::validation(format!(
                "causal weight normalization floor is outside the normal range of {dtype:?}"
            )));
        }
        Ok(())
    }
}

#[must_use = "commit the device defaults before initializing weights"]
pub(crate) struct WeightAdmission {
    name: &'static str,
    elements: usize,
    normalization: CausalWeightNormalization,
}

impl WeightAdmission {
    /// A concurrent configure can change precision after the preliminary check.
    pub(crate) fn commit(self, device: &Device) -> Result<()> {
        let settings = burn::backend::get_or_init_device_settings::<burn::backend::Dispatch>(
            device.as_dispatch(),
        );
        validate_weight_capacity(
            self.name,
            Some(self.elements),
            self.normalization,
            settings.float_dtype,
        )
        .map(|_| ())
    }
}

pub(crate) fn validate_weight_capacity(
    name: &'static str,
    elements: Option<usize>,
    normalization: CausalWeightNormalization,
    dtype: FloatDType,
) -> Result<WeightAdmission> {
    normalization.validate_precision(dtype.into())?;
    // Bound raw parameters at the wider of checkpoint and device precision.
    // A lazy mapping to F64 must also remain addressable on this target.
    let bytes = DType::from(dtype).size().max(size_of::<f32>()) as u64;
    let limit = (crate::MAX_WEIGHTS_BYTES / bytes).min(isize::MAX as u64 / size_of::<f64>() as u64);
    let Some(elements) = elements.filter(|&n| n as u64 <= limit) else {
        return Err(Error::validation(format!(
            "{name} exceeds the weight capacity of {limit} elements"
        )));
    };
    Ok(WeightAdmission {
        name,
        elements,
        normalization,
    })
}

/// Wrap a positive `usize` as a [`NonZeroU32`], failing closed on zero or an
/// over-`u32` value, the shared gate the plan descriptors below route through.
fn nz32(value: usize, field: &str) -> Result<NonZeroU32> {
    u32::try_from(value)
        .ok()
        .and_then(NonZeroU32::new)
        .ok_or_else(|| Error::validation(format!("{field} must be a positive value that fits u32")))
}

/// Configuration for a [`CausalConv1d`].
///
/// `stride` selects the role. `1` (the default) is the dilated,
/// length-preserving residual-stack convolution that carries the bulk of a
/// backbone's receptive field. `stride > 1` is a causal *downsampling*
/// convolution for the encoder, decimating the temporal rate by `stride`; both
/// share one streaming core and one cache discipline. The *upsampling*
/// counterpart is [`CausalConvUp1d`] (a distinct type, because its phase shuffle
/// is structural rather than a parameter); see the `mod.adoc` for the asymmetry.
///
/// Construct through [`new`](Self::new) and `with_*` setters; the struct is
/// non-exhaustive so additive config fields do not become downstream source
/// breaks. Direct cross-crate struct literals are intentionally not the
/// construction contract for this unpublished model crate.
#[derive(Config, Debug)]
#[non_exhaustive]
pub struct CausalConv1dConfig {
    /// Input channel width.
    pub channels_in: usize,
    /// Output channel width.
    pub channels_out: usize,
    /// Kernel taps. `1` is a pointwise, memory-free channel mixer.
    pub kernel_size: usize,
    /// Spacing between kernel taps. `1` is a dense kernel.
    #[config(default = 1)]
    pub dilation: usize,
    /// Temporal decimation factor. `1` preserves length (the residual conv);
    /// `stride > 1` downsamples by `stride`. Streaming blocks must be a multiple
    /// of `stride` (the alignment invariant; see [`CausalConv1d`]).
    #[config(default = 1)]
    pub stride: usize,
    /// Whether the convolution carries a bias term.
    #[config(default = true)]
    pub bias: bool,
    /// Streaming-safe weight reparameterization.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
}

impl CausalConv1dConfig {
    /// Number of learned elements allocated by this convolution.
    pub(crate) fn parameter_elements(&self) -> Option<usize> {
        let weights = self
            .channels_in
            .checked_mul(self.channels_out)?
            .checked_mul(self.kernel_size)?;
        let bias = if self.bias { self.channels_out } else { 0 };
        let gain = if self.weight_normalization == CausalWeightNormalization::PerOutputChannel {
            self.channels_out
        } else {
            0
        };
        weights.checked_add(bias)?.checked_add(gain)
    }

    /// Past samples each output depends on: `(kernel_size - 1) * dilation`. This
    /// is the causal left-pad in the full-sequence forward, the cache width in
    /// the streaming forward, and the layer's contribution to algorithmic
    /// latency, all independent of `stride`. `0` for a pointwise kernel.
    pub fn left_context(&self) -> usize {
        (self.kernel_size - 1) * self.dilation
    }

    /// The [`CausalLayer`] plan descriptor for this convolution's temporal
    /// geometry, so its latency is checkable before a weight exists (A4).
    /// Returns [`Error::Validation`] if a geometry field is zero or exceeds
    /// `u32`, matching the fields [`validate`](Self::validate) bounds.
    pub fn plan_layer(&self) -> Result<CausalLayer> {
        Ok(CausalLayer::Conv {
            kernel: nz32(self.kernel_size, "kernel_size")?,
            dilation: nz32(self.dilation, "dilation")?,
            stride: nz32(self.stride, "stride")?,
        })
    }

    /// Check the layer geometry independently of device precision.
    pub fn validate(&self) -> Result<()> {
        if self.channels_in == 0 || self.channels_out == 0 {
            return Err(Error::validation(
                "channels_in and channels_out must be positive",
            ));
        }
        if self.kernel_size == 0 || self.dilation == 0 {
            return Err(Error::validation(
                "kernel_size and dilation must be positive",
            ));
        }
        if self.stride == 0 {
            return Err(Error::validation("stride must be positive"));
        }
        if self.channels_in > MAX_CHANNELS || self.channels_out > MAX_CHANNELS {
            return Err(Error::validation(format!(
                "channels_in and channels_out must each be <= {MAX_CHANNELS}"
            )));
        }
        if self.kernel_size > MAX_KERNEL {
            return Err(Error::validation(format!(
                "kernel_size must be <= {MAX_KERNEL}"
            )));
        }
        if self.dilation > MAX_DILATION {
            return Err(Error::validation(format!(
                "dilation must be <= {MAX_DILATION}"
            )));
        }
        if self.stride > MAX_STRIDE {
            return Err(Error::validation(format!("stride must be <= {MAX_STRIDE}")));
        }
        if self.left_context() > MAX_LEFT_CONTEXT {
            return Err(Error::validation(format!(
                "left context (kernel_size - 1) * dilation must be <= {MAX_LEFT_CONTEXT}"
            )));
        }
        Ok(())
    }

    pub(super) fn validate_initialization(&self, dtype: FloatDType) -> Result<WeightAdmission> {
        self.validate()?;
        validate_weight_capacity(
            "causal convolution",
            self.parameter_elements(),
            self.weight_normalization,
            dtype,
        )
    }

    /// Check geometry, parameter storage and normalization precision before initialization.
    pub fn try_init(&self, device: &Device) -> Result<CausalConv1d> {
        self.try_init_with(device, None)
    }

    /// Initialize an identically zero convolution for residual branches that must
    /// preserve their base path until optimization learns a contribution.
    pub(crate) fn try_init_zeroed(&self, device: &Device) -> Result<CausalConv1d> {
        self.validate_zero_initialization()?;
        self.try_init_with(device, Some(Initializer::Zeros))
    }

    /// Validate the raw parameterization required by
    /// [`try_init_zeroed`](Self::try_init_zeroed).
    pub(crate) fn validate_zero_initialization(&self) -> Result<()> {
        self.validate()?;
        if self.weight_normalization != CausalWeightNormalization::None {
            return Err(Error::validation(
                "a zero-initialized causal convolution requires weight_normalization = none",
            ));
        }
        Ok(())
    }

    fn try_init_with(
        &self,
        device: &Device,
        initializer: Option<Initializer>,
    ) -> Result<CausalConv1d> {
        self.validate_initialization(device.settings().float_dtype)?
            .commit(device)?;
        let config = Conv1dConfig::new(self.channels_in, self.channels_out, self.kernel_size)
            .with_dilation(self.dilation)
            .with_stride(self.stride)
            .with_padding(PaddingConfig1d::Valid)
            .with_bias(self.bias);
        let conv = match initializer {
            Some(initializer) => config.with_initializer(initializer).init(device),
            None => config.init(device),
        };
        Ok(CausalConv1d::new(
            conv,
            self.left_context(),
            self.channels_in,
            self.stride,
            self.weight_normalization,
        ))
    }
}

/// Configuration for a [`CausalConvUp1d`], the causal *upsampling* convolution.
///
/// Realized as a sub-pixel (polyphase) convolution: a stride-1 [`CausalConv1d`]
/// fans the input out to `channels_out * stride` channels, whose output is then
/// shuffled into `stride` interleaved time positions. Upsampling is a distinct
/// type rather than a `stride` parameter because that channel-to-time shuffle is
/// structural; see the `mod.adoc`. `kernel_size` is the taps *per output phase*.
///
/// Construct through [`new`](Self::new) and `with_*` setters; the struct is
/// non-exhaustive so additive config fields do not become downstream source
/// breaks. Direct cross-crate struct literals are intentionally not the
/// construction contract for this unpublished model crate.
#[derive(Config, Debug)]
#[non_exhaustive]
pub struct CausalConvUp1dConfig {
    /// Input channel width.
    pub channels_in: usize,
    /// Output channel width, after the phase shuffle.
    pub channels_out: usize,
    /// Kernel taps per output phase.
    pub kernel_size: usize,
    /// Temporal upsampling factor, and the number of polyphase phases.
    pub stride: usize,
    /// Spacing between kernel taps. `1` is a dense kernel.
    #[config(default = 1)]
    pub dilation: usize,
    /// Whether the convolution carries a bias term.
    #[config(default = true)]
    pub bias: bool,
    /// Streaming-safe weight reparameterization applied to the inner causal conv.
    #[config(default = "CausalWeightNormalization::None")]
    pub weight_normalization: CausalWeightNormalization,
}

impl CausalConvUp1dConfig {
    /// Number of learned elements allocated by the fanned-out convolution.
    pub(crate) fn parameter_elements(&self) -> Option<usize> {
        self.inner_config().ok()?.parameter_elements()
    }

    /// Past *input* frames each output depends on, at the pre-upsampling (latent)
    /// rate: `(kernel_size - 1) * dilation`. The cache width and the layer's
    /// algorithmic latency, identical to the inner stride-1 convolution.
    pub fn left_context(&self) -> usize {
        (self.kernel_size - 1) * self.dilation
    }

    /// The [`CausalLayer`] plan descriptor for this upsampler, so its latency is
    /// checkable before a weight exists (A4). Returns [`Error::Validation`] if a
    /// geometry field is zero or exceeds `u32`.
    pub fn plan_layer(&self) -> Result<CausalLayer> {
        Ok(CausalLayer::Upsample {
            factor: nz32(self.stride, "stride")?,
            kernel: nz32(self.kernel_size, "kernel_size")?,
        })
    }

    /// Check the construction invariants as a typed [`Error::Validation`], so a
    /// config-driven caller fails closed at the trust boundary. Beyond the
    /// per-field caps, the fanned-out inner width `channels_out * stride` must fit
    /// the channel ceiling; the per-field caps already keep that product well
    /// below `usize` overflow, but `checked_mul` makes the guard self-evidently
    /// safe regardless.
    pub fn validate(&self) -> Result<()> {
        if self.channels_in == 0 || self.channels_out == 0 {
            return Err(Error::validation(
                "channels_in and channels_out must be positive",
            ));
        }
        if self.kernel_size == 0 || self.dilation == 0 {
            return Err(Error::validation(
                "kernel_size and dilation must be positive",
            ));
        }
        if self.stride == 0 {
            return Err(Error::validation("stride must be positive"));
        }
        if self.channels_in > MAX_CHANNELS || self.channels_out > MAX_CHANNELS {
            return Err(Error::validation(format!(
                "channels_in and channels_out must each be <= {MAX_CHANNELS}"
            )));
        }
        if self.kernel_size > MAX_KERNEL {
            return Err(Error::validation(format!(
                "kernel_size must be <= {MAX_KERNEL}"
            )));
        }
        if self.dilation > MAX_DILATION {
            return Err(Error::validation(format!(
                "dilation must be <= {MAX_DILATION}"
            )));
        }
        if self.stride > MAX_STRIDE {
            return Err(Error::validation(format!("stride must be <= {MAX_STRIDE}")));
        }
        if self
            .channels_out
            .checked_mul(self.stride)
            .is_none_or(|fanned| fanned > MAX_CHANNELS)
        {
            return Err(Error::validation(format!(
                "channels_out * stride (the fanned-out inner width) must be <= {MAX_CHANNELS}"
            )));
        }
        if self.left_context() > MAX_LEFT_CONTEXT {
            return Err(Error::validation(format!(
                "left context (kernel_size - 1) * dilation must be <= {MAX_LEFT_CONTEXT}"
            )));
        }
        Ok(())
    }

    pub(super) fn inner_config(&self) -> Result<CausalConv1dConfig> {
        self.validate()?;
        // The stride-1 kernel emits one channel per output phase.
        Ok(CausalConv1dConfig::new(
            self.channels_in,
            self.channels_out * self.stride,
            self.kernel_size,
        )
        .with_dilation(self.dilation)
        .with_bias(self.bias)
        .with_weight_normalization(self.weight_normalization))
    }

    /// Check the fanned-out kernel's geometry and raw storage before initialization.
    pub fn try_init(&self, device: &Device) -> Result<CausalConvUp1d> {
        let inner = self.inner_config()?.try_init(device)?;
        Ok(CausalConvUp1d::new(inner, self.channels_out, self.stride))
    }
}

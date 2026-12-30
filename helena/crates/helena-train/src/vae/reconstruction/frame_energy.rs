use std::num::NonZeroUsize;

use burn::tensor::Tensor;
use helena::{Error, Result};

const FRAME_RMS_EPS: f64 = 1e-12;

/// Per-example temporal frame-energy supervision for the final waveform.
///
/// Prediction and target RMS are centered independently per channel across latent-rate
/// frames, then normalized by the target's mean RMS plus a positive floor. A
/// frame-constant RMS offset cannot reduce this loss; only the signed temporal profile can.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FrameEnergyVariationLoss {
    state: FrameEnergyVariationState,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum FrameEnergyVariationState {
    Disabled,
    Enabled {
        weight: f64,
        samples_per_frame: NonZeroUsize,
        rms_floor: f64,
    },
}

impl FrameEnergyVariationLoss {
    /// Disabled frame-energy variation supervision.
    pub const DISABLED: Self = Self {
        state: FrameEnergyVariationState::Disabled,
    };

    /// Build a finite non-negative loss with a finite positive silence floor.
    pub fn new(weight: f64, samples_per_frame: usize, rms_floor: f64) -> Result<Self> {
        if !weight.is_finite() || weight < 0.0 {
            return Err(Error::validation(format!(
                "frame-energy variation weight must be finite and non-negative, got {weight}"
            )));
        }
        let samples_per_frame = NonZeroUsize::new(samples_per_frame).ok_or_else(|| {
            Error::validation("frame-energy variation needs samples_per_frame > 0")
        })?;
        samples_per_frame.get().checked_mul(2).ok_or_else(|| {
            Error::validation("frame-energy variation minimum signal length overflows usize")
        })?;
        if !rms_floor.is_finite() || rms_floor <= 0.0 {
            return Err(Error::validation(format!(
                "frame-energy variation RMS floor must be finite and positive, got {rms_floor}"
            )));
        }
        let state = if weight == 0.0 {
            FrameEnergyVariationState::Disabled
        } else {
            FrameEnergyVariationState::Enabled {
                weight,
                samples_per_frame,
                rms_floor,
            }
        };
        Ok(Self { state })
    }

    /// The multiplier applied to normalized centered frame-RMS error.
    pub fn weight(self) -> f64 {
        match self.state {
            FrameEnergyVariationState::Disabled => 0.0,
            FrameEnergyVariationState::Enabled { weight, .. } => weight,
        }
    }

    /// Audio samples represented by one supervised frame, when enabled.
    pub fn samples_per_frame(self) -> Option<NonZeroUsize> {
        match self.state {
            FrameEnergyVariationState::Disabled => None,
            FrameEnergyVariationState::Enabled {
                samples_per_frame, ..
            } => Some(samples_per_frame),
        }
    }

    /// The target-mean RMS floor used for normalization, when enabled.
    pub fn rms_floor(self) -> Option<f64> {
        match self.state {
            FrameEnergyVariationState::Disabled => None,
            FrameEnergyVariationState::Enabled { rms_floor, .. } => Some(rms_floor),
        }
    }

    /// Whether this term contributes to the objective.
    pub fn is_enabled(self) -> bool {
        matches!(self.state, FrameEnergyVariationState::Enabled { .. })
    }

    pub(super) fn min_signal_len(self) -> usize {
        self.samples_per_frame().map_or(0, |width| width.get() * 2)
    }

    pub(in crate::vae) fn forward_channels(
        self,
        predicted: Tensor<3>,
        target: Tensor<3>,
    ) -> Result<Tensor<1>> {
        let device = predicted.device();
        let FrameEnergyVariationState::Enabled {
            weight,
            samples_per_frame,
            rms_floor,
        } = self.state
        else {
            return Ok(Tensor::zeros([1], &device));
        };
        let predicted_dims = predicted.dims();
        let target_dims = target.dims();
        if predicted_dims != target_dims {
            return Err(Error::shape(target_dims.to_vec(), predicted_dims.to_vec()));
        }
        let [batch, channels, samples] = predicted_dims;
        let width = samples_per_frame.get();
        if !samples.is_multiple_of(width) {
            return Err(Error::validation(format!(
                "frame-energy variation waveform length {samples} must be divisible by samples_per_frame {width}"
            )));
        }
        let frames = samples / width;
        if frames < 2 {
            return Err(Error::validation(
                "frame-energy variation needs at least two frames",
            ));
        }
        let frame_rms = |waveform: Tensor<3>| {
            waveform
                .reshape([batch, channels, frames, width])
                .powf_scalar(2.0)
                .mean_dim(3)
                .reshape([batch, channels, frames])
                .add_scalar(FRAME_RMS_EPS)
                .sqrt()
        };
        let predicted = frame_rms(predicted);
        let target = frame_rms(target);
        let predicted_mean = predicted.clone().mean_dim(2);
        let target_mean = target.clone().mean_dim(2);
        let predicted_centered = predicted - predicted_mean.repeat_dim(2, frames);
        let target_centered = target - target_mean.clone().repeat_dim(2, frames);
        let normalizer = target_mean.add_scalar(rms_floor).repeat_dim(2, frames);
        Ok(predicted_centered
            .sub(target_centered)
            .abs()
            .div(normalizer)
            .mean()
            .mul_scalar(weight))
    }
}

impl Default for FrameEnergyVariationLoss {
    fn default() -> Self {
        Self::DISABLED
    }
}

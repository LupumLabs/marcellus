use std::num::NonZeroUsize;

use burn::tensor::{Device, Tensor};
use helena::{Error, Result};
use helena_model::validate_tensor_placement;

use super::WaveformL1Loss;

/// Predicted fine-detail waveform and the residual target it should explain.
pub struct FineDetailReconstruction {
    predicted: Tensor<3>,
    target: Tensor<3>,
    latent_skip_correction: Option<FineDetailLatentSkipCorrection>,
}

impl FineDetailReconstruction {
    /// Pair waveforms with matching, nonempty batch, channel and sample axes.
    pub fn new(predicted: Tensor<3>, target: Tensor<3>) -> Result<Self> {
        let predicted_dims = predicted.dims();
        let target_dims = target.dims();
        if predicted_dims != target_dims {
            return Err(Error::validation(format!(
                "fine_detail_loss target shape {target_dims:?} must match predicted fine_detail shape {predicted_dims:?}",
            )));
        }
        if predicted_dims.contains(&0) {
            return Err(Error::validation(format!(
                "fine-detail waveform axes must be nonempty, got {predicted_dims:?}"
            )));
        }
        validate_tensor_placement(
            &target,
            &predicted.device(),
            predicted.dtype(),
            "fine-detail target",
        )?;
        Ok(Self {
            predicted,
            target,
            latent_skip_correction: None,
        })
    }

    /// Attach the post-bound latent-skip ablation used to train the direct path as
    /// a correction to the residual the shared branch leaves behind.
    pub fn with_latent_skip_ablation(mut self, without_skip: Tensor<3>) -> Result<Self> {
        let expected = self.predicted.dims();
        let actual = without_skip.dims();
        if actual != expected {
            return Err(Error::validation(format!(
                "fine_detail_loss latent-skip ablation shape {actual:?} must match predicted fine_detail shape {expected:?}",
            )));
        }
        validate_tensor_placement(
            &without_skip,
            &self.predicted.device(),
            self.predicted.dtype(),
            "latent-skip ablation",
        )?;
        let predicted = self.predicted.clone() - without_skip.clone();
        let target = self.target.clone() - without_skip.detach();
        self.latent_skip_correction = Some(FineDetailLatentSkipCorrection { predicted, target });
        Ok(self)
    }

    pub(super) fn validate_for(&self, waveform: &Tensor<3>) -> Result<()> {
        let expected = waveform.dims();
        let actual = self.predicted.dims();
        if actual != expected {
            return Err(Error::shape(expected.to_vec(), actual.to_vec()));
        }
        validate_tensor_placement(
            &self.predicted,
            &waveform.device(),
            waveform.dtype(),
            "fine-detail prediction",
        )
    }

    fn into_parts(self) -> (Tensor<3>, Tensor<3>, Option<FineDetailLatentSkipCorrection>) {
        (self.predicted, self.target, self.latent_skip_correction)
    }
}

struct FineDetailLatentSkipCorrection {
    predicted: Tensor<3>,
    target: Tensor<3>,
}

/// Optional sample-domain supervision for the decoder's deterministic fine-detail stratum.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FineDetailWaveformLoss {
    waveform_l1: WaveformL1Loss,
    latent_skip_correction: LatentSkipCorrectionLoss,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum LatentSkipCorrectionLoss {
    Disabled,
    Uncentered(WaveformL1Loss),
    FrameCentered {
        l1: WaveformL1Loss,
        samples_per_frame: NonZeroUsize,
    },
}

impl FineDetailWaveformLoss {
    /// Disabled fine-detail reconstruction term.
    pub const DISABLED: Self = Self {
        waveform_l1: WaveformL1Loss::DISABLED,
        latent_skip_correction: LatentSkipCorrectionLoss::Disabled,
    };

    /// Build a finite, non-negative fine-detail waveform L1 weight.
    pub fn new(weight: f64) -> Result<Self> {
        Ok(Self {
            waveform_l1: WaveformL1Loss::new(weight)?,
            latent_skip_correction: LatentSkipCorrectionLoss::Disabled,
        })
    }

    /// Build from an already validated waveform L1 policy.
    pub const fn from_waveform_l1(waveform_l1: WaveformL1Loss) -> Self {
        Self {
            waveform_l1,
            latent_skip_correction: LatentSkipCorrectionLoss::Disabled,
        }
    }

    /// Add sample-domain supervision for the latent skip's post-bound correction.
    pub fn with_latent_skip_correction_l1(mut self, weight: f64) -> Result<Self> {
        let l1 = WaveformL1Loss::new(weight)?;
        if l1.is_enabled()
            && !matches!(
                self.latent_skip_correction,
                LatentSkipCorrectionLoss::Disabled
            )
        {
            return Err(Error::validation(
                "latent-skip correction policies are mutually exclusive",
            ));
        }
        if l1.is_enabled() {
            self.latent_skip_correction = LatentSkipCorrectionLoss::Uncentered(l1);
        }
        Ok(self)
    }

    /// Add correction supervision after centering each sample offset across frames.
    pub fn with_frame_centered_latent_skip_correction_l1(
        mut self,
        weight: f64,
        samples_per_frame: usize,
    ) -> Result<Self> {
        let l1 = WaveformL1Loss::new(weight)?;
        if !l1.is_enabled() {
            return Ok(self);
        }
        if !matches!(
            self.latent_skip_correction,
            LatentSkipCorrectionLoss::Disabled
        ) {
            return Err(Error::validation(
                "latent-skip correction policies are mutually exclusive",
            ));
        }
        let samples_per_frame = NonZeroUsize::new(samples_per_frame).ok_or_else(|| {
            Error::validation("frame-centered latent-skip correction needs samples_per_frame > 0")
        })?;
        self.latent_skip_correction = LatentSkipCorrectionLoss::FrameCentered {
            l1,
            samples_per_frame,
        };
        Ok(self)
    }

    /// The underlying sample-domain L1 policy.
    pub fn waveform_l1(self) -> WaveformL1Loss {
        self.waveform_l1
    }

    /// The latent-skip correction policy.
    pub fn latent_skip_correction_l1(self) -> WaveformL1Loss {
        match self.latent_skip_correction {
            LatentSkipCorrectionLoss::Uncentered(l1) => l1,
            _ => WaveformL1Loss::DISABLED,
        }
    }

    /// The frame-centered latent-skip correction policy.
    pub fn frame_centered_latent_skip_correction_l1(self) -> WaveformL1Loss {
        match self.latent_skip_correction {
            LatentSkipCorrectionLoss::FrameCentered { l1, .. } => l1,
            _ => WaveformL1Loss::DISABLED,
        }
    }

    /// The multiplier applied to mean absolute fine-detail sample error.
    pub fn weight(self) -> f64 {
        self.waveform_l1.weight()
    }

    /// Whether this term contributes to the objective.
    pub fn is_enabled(self) -> bool {
        self.waveform_l1.is_enabled()
            || !matches!(
                self.latent_skip_correction,
                LatentSkipCorrectionLoss::Disabled
            )
    }

    /// Whether scoring needs a skip-ablated fine-detail render.
    pub fn requires_latent_skip_ablation(self) -> bool {
        !matches!(
            self.latent_skip_correction,
            LatentSkipCorrectionLoss::Disabled
        )
    }

    pub(super) fn forward_channels(
        self,
        fine_detail: Option<FineDetailReconstruction>,
        device: &Device,
    ) -> Result<(Tensor<1>, Tensor<1>, Tensor<1>)> {
        match fine_detail {
            Some(fine_detail) => {
                let (predicted, target, correction) = fine_detail.into_parts();
                let waveform_l1 = self.waveform_l1.forward_channels(predicted, target);
                let (correction_l1, centered_correction_l1) = match correction {
                    Some(correction) => self.latent_skip_correction.forward_channels(correction)?,
                    None if !self.requires_latent_skip_ablation() => {
                        let zero = Tensor::<1>::zeros([1], device);
                        (zero.clone(), zero)
                    }
                    None => {
                        return Err(Error::validation(format!(
                            "fine_detail_loss.{} requires a latent-skip ablation",
                            self.latent_skip_correction.field_name()
                        )));
                    }
                };
                Ok((waveform_l1, correction_l1, centered_correction_l1))
            }
            None if !self.is_enabled() => Ok((
                Tensor::<1>::zeros([1], device),
                Tensor::<1>::zeros([1], device),
                Tensor::<1>::zeros([1], device),
            )),
            None if self.requires_latent_skip_ablation() => Err(Error::validation(format!(
                "fine_detail_loss.{} requires a decoder latent-skip fine_detail output",
                self.latent_skip_correction.field_name()
            ))),
            None => Err(Error::validation(
                "fine_detail_loss.waveform_l1_weight requires a decoder fine_detail output",
            )),
        }
    }
}

impl LatentSkipCorrectionLoss {
    fn field_name(self) -> &'static str {
        match self {
            Self::Disabled | Self::Uncentered(_) => "latent_skip_correction_l1_weight",
            Self::FrameCentered { .. } => "latent_skip_frame_centered_correction_l1_weight",
        }
    }

    fn forward_channels(
        self,
        correction: FineDetailLatentSkipCorrection,
    ) -> Result<(Tensor<1>, Tensor<1>)> {
        let device = correction.predicted.device();
        let zero = || Tensor::<1>::zeros([1], &device);
        match self {
            Self::Disabled => Ok((zero(), zero())),
            Self::Uncentered(l1) => Ok((
                l1.forward_channels(correction.predicted, correction.target),
                zero(),
            )),
            Self::FrameCentered {
                l1,
                samples_per_frame,
            } => Ok((
                zero(),
                l1.forward_channels(
                    frame_center(correction.predicted, samples_per_frame)?,
                    frame_center(correction.target, samples_per_frame)?,
                ),
            )),
        }
    }
}

pub(in crate::vae) fn frame_center(
    waveform: Tensor<3>,
    samples_per_frame: NonZeroUsize,
) -> Result<Tensor<3>> {
    let [batch, channels, samples] = waveform.dims();
    let width = samples_per_frame.get();
    if !samples.is_multiple_of(width) {
        return Err(Error::validation(format!(
            "frame-centered latent-skip correction waveform length {samples} must be divisible by samples_per_frame {width}"
        )));
    }
    let frames = samples / width;
    let framed = waveform.reshape([batch, channels, frames, width]);
    let mean = framed.clone().mean_dim(2).repeat_dim(2, frames);
    Ok((framed - mean).reshape([batch, channels, samples]))
}

impl Default for FineDetailWaveformLoss {
    fn default() -> Self {
        Self::DISABLED
    }
}

use burn::tensor::{Device, Tensor};

use helena::{Error, Result};

use crate::mrstft::MultiResolutionStftLoss;

mod complex_stft;
mod fine_detail;
mod frame_energy;

pub use complex_stft::ComplexStftLoss;
#[cfg(test)]
pub(super) use fine_detail::frame_center;
pub use fine_detail::{FineDetailReconstruction, FineDetailWaveformLoss};
pub use frame_energy::FrameEnergyVariationLoss;

/// Non-negative weight for the sample-domain L1 reconstruction term.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WaveformL1Loss {
    weight: f64,
}

impl WaveformL1Loss {
    /// Disabled waveform reconstruction term.
    pub const DISABLED: Self = Self { weight: 0.0 };

    /// Build a finite, non-negative waveform L1 weight.
    pub fn new(weight: f64) -> Result<Self> {
        if !weight.is_finite() || weight < 0.0 {
            return Err(Error::validation(format!(
                "waveform L1 reconstruction weight must be finite and non-negative, got {weight}"
            )));
        }
        Ok(Self { weight })
    }

    /// The multiplier applied to mean absolute sample error.
    pub fn weight(self) -> f64 {
        self.weight
    }

    /// Whether this term contributes to the objective.
    pub fn is_enabled(self) -> bool {
        self.weight > 0.0
    }

    fn forward_channels(self, predicted: Tensor<3>, target: Tensor<3>) -> Tensor<1> {
        assert_eq!(
            predicted.dims(),
            target.dims(),
            "waveform L1 predicted/target shape mismatch"
        );
        let device = predicted.device();
        if !self.is_enabled() {
            return Tensor::<1>::zeros([1], &device);
        }
        predicted.sub(target).abs().mean().mul_scalar(self.weight)
    }
}

impl Default for WaveformL1Loss {
    fn default() -> Self {
        Self::DISABLED
    }
}

/// Reconstruction terms that train the decoded waveform against the input clip.
pub struct VaeReconstructionObjective {
    spectral: MultiResolutionStftLoss,
    waveform_l1: WaveformL1Loss,
    complex_stft: ComplexStftLoss,
    fine_detail_waveform_l1: FineDetailWaveformLoss,
    frame_energy_variation: FrameEnergyVariationLoss,
}

/// Decomposed reconstruction loss.
pub struct VaeReconstructionLoss {
    /// Weighted reconstruction sum.
    pub total: Tensor<1>,
    /// MR-STFT magnitude reconstruction term.
    pub spectral: Tensor<1>,
    /// Weighted mean absolute sample error.
    pub waveform_l1: Tensor<1>,
    /// Weighted phase-aware complex-STFT term.
    pub complex_stft: Tensor<1>,
    /// Weighted L1 term for the deterministic fine-detail stratum.
    pub fine_detail_waveform_l1: Tensor<1>,
    /// Weighted L1 term for the latent skip's residual correction.
    pub fine_detail_latent_skip_correction_l1: Tensor<1>,
    /// Weighted frame-centered correction term for the latent skip.
    pub fine_detail_frame_centered_latent_skip_correction_l1: Tensor<1>,
    /// Weighted normalized frame-energy variation error for the final waveform.
    pub frame_energy_variation: Tensor<1>,
}

impl VaeReconstructionObjective {
    /// Build a spectral-only reconstruction objective.
    pub fn spectral_only(spectral: MultiResolutionStftLoss) -> Self {
        Self {
            spectral,
            waveform_l1: WaveformL1Loss::DISABLED,
            complex_stft: ComplexStftLoss::DISABLED,
            fine_detail_waveform_l1: FineDetailWaveformLoss::DISABLED,
            frame_energy_variation: FrameEnergyVariationLoss::DISABLED,
        }
    }

    /// Build a reconstruction objective with optional final-waveform and fine-detail terms.
    pub fn new(
        spectral: MultiResolutionStftLoss,
        waveform_l1: WaveformL1Loss,
        complex_stft: ComplexStftLoss,
        fine_detail_waveform_l1: FineDetailWaveformLoss,
    ) -> Self {
        Self {
            spectral,
            waveform_l1,
            complex_stft,
            fine_detail_waveform_l1,
            frame_energy_variation: FrameEnergyVariationLoss::DISABLED,
        }
    }

    /// Add final-waveform frame-energy variation supervision.
    pub fn with_frame_energy_variation(mut self, loss: FrameEnergyVariationLoss) -> Self {
        self.frame_energy_variation = loss;
        self
    }

    /// The sample-domain L1 policy.
    pub fn waveform_l1(&self) -> WaveformL1Loss {
        self.waveform_l1
    }

    /// The phase-aware complex-STFT policy.
    pub fn complex_stft(&self) -> ComplexStftLoss {
        self.complex_stft
    }

    /// The deterministic fine-detail reconstruction policy.
    pub fn fine_detail_waveform_l1(&self) -> FineDetailWaveformLoss {
        self.fine_detail_waveform_l1
    }

    /// The final-waveform frame-energy variation policy.
    pub fn frame_energy_variation(&self) -> FrameEnergyVariationLoss {
        self.frame_energy_variation
    }

    pub(super) fn validate_training_device(&self, device: &Device) -> Result<()> {
        self.spectral.validate_training_device(device)
    }

    pub(super) fn validate_signal(&self, signal: &Tensor<3>) -> Result<()> {
        self.spectral.validate_signal(signal)
    }

    /// The minimum signal length this objective can frame.
    pub fn min_signal_len(&self) -> usize {
        self.spectral
            .max_window()
            .max(self.frame_energy_variation.min_signal_len())
    }

    pub(super) fn forward_channels(
        &self,
        predicted: Tensor<3>,
        fine_detail: Option<FineDetailReconstruction>,
        target: Tensor<3>,
    ) -> Result<VaeReconstructionLoss> {
        let device = predicted.device();
        let dtype = predicted.dtype();
        self.validate_signal(&predicted)?;
        helena_model::validate_tensor_placement(&target, &device, dtype, "reconstruction target")?;
        if let Some(detail) = &fine_detail {
            detail.validate_for(&predicted)?;
        }
        let spectral = self
            .spectral
            .forward_channels(predicted.clone(), target.clone())?;
        let complex_stft = self.complex_stft.forward_channels(
            &self.spectral,
            predicted.clone(),
            target.clone(),
        )?;
        let waveform_l1 = self
            .waveform_l1
            .forward_channels(predicted.clone(), target.clone());
        let frame_energy_variation = self
            .frame_energy_variation
            .forward_channels(predicted, target.clone())?;
        let (
            fine_detail_waveform_l1,
            fine_detail_latent_skip_correction_l1,
            fine_detail_frame_centered_latent_skip_correction_l1,
        ) = self
            .fine_detail_waveform_l1
            .forward_channels(fine_detail, &device)?;
        let total = spectral.clone()
            + waveform_l1.clone()
            + complex_stft.clone()
            + fine_detail_waveform_l1.clone()
            + fine_detail_latent_skip_correction_l1.clone()
            + fine_detail_frame_centered_latent_skip_correction_l1.clone()
            + frame_energy_variation.clone();
        Ok(VaeReconstructionLoss {
            total,
            spectral,
            waveform_l1,
            complex_stft,
            fine_detail_waveform_l1,
            fine_detail_latent_skip_correction_l1,
            fine_detail_frame_centered_latent_skip_correction_l1,
            frame_energy_variation,
        })
    }
}

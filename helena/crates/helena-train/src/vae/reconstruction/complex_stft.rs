use burn::tensor::Tensor;
use helena::{Error, Result};

use crate::mrstft::MultiResolutionStftLoss;

/// Non-negative weight for the phase-aware complex-STFT reconstruction term.
///
/// The magnitude MR-STFT loss is invariant to phase (`√(re²+im²)` discards it), so a
/// decoder can minimize it while scrambling the waveform's time-domain phase. This term
/// penalizes the complex spectral distance over the same DFT bases.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ComplexStftLoss {
    weight: f64,
}

impl ComplexStftLoss {
    /// Disabled complex-STFT term.
    pub const DISABLED: Self = Self { weight: 0.0 };

    /// Build a finite, non-negative complex-STFT weight.
    pub fn new(weight: f64) -> Result<Self> {
        if !weight.is_finite() || weight < 0.0 {
            return Err(Error::validation(format!(
                "complex-STFT reconstruction weight must be finite and non-negative, got {weight}"
            )));
        }
        Ok(Self { weight })
    }

    /// The multiplier applied to the complex-STFT distance.
    pub fn weight(self) -> f64 {
        self.weight
    }

    /// Whether this term contributes to the objective.
    pub fn is_enabled(self) -> bool {
        self.weight > 0.0
    }

    pub(super) fn forward_channels(
        self,
        spectral: &MultiResolutionStftLoss,
        predicted: Tensor<3>,
        target: Tensor<3>,
    ) -> Result<Tensor<1>> {
        if !self.is_enabled() {
            return Ok(Tensor::<1>::zeros([1], &predicted.device()));
        }
        Ok(spectral
            .complex_distance_channels(predicted, target)?
            .mul_scalar(self.weight))
    }
}

impl Default for ComplexStftLoss {
    fn default() -> Self {
        Self::DISABLED
    }
}

use std::num::NonZeroUsize;

use helena::Result;
use helena_dsp::{HAAR_BANDS, HaarBand, HaarNormalization};
use helena_model::{
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HaarMacroAttentionDecoder, HaarMacroInnovationDrawPolicy,
    HaarMacroInnovationSeed, HaarMacroInnovationStream, HaarMacroPriorObjectiveProfile,
    HaarPhysicalGainBounds,
};

/// Named diagonal-Gaussian negative log likelihood optimized by the macro prior.
pub const HAAR_MACRO_PRIOR_NLL_LOSS: &str = "haar_macro_prior.nll_loss";

/// Named mean squared location error optimized by a deterministic prior.
pub const HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS: &str = "haar_macro_prior.location_mse_loss";

/// Optimized frozen-decoder quadratic after fixed physical-band scaling.
pub const HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS: &str =
    "haar_macro_prior.decoded_physical_mse_loss";

/// Optimized true-prefix correction-plus-decoder quadratic in physical units.
pub const HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS: &str =
    "haar_macro_prior.deployed_one_step_physical_mse_loss";

/// Direct normalized physical-Haar quadratic optimized without a decoder.
pub const HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS: &str =
    "haar_macro_prior.direct_physical_haar_mse_loss";

/// Composed physical-Haar quadratic optimized by the factorized prior.
pub const HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS: &str =
    "haar_macro_prior.factorized_physical_haar_mse_loss";

/// Two-sample physical Haar energy score optimized by the stochastic prior.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS: &str =
    "haar_macro_prior.physical_haar_energy_score_loss";

/// Physical energy score plus the scale-matched waveform variogram score.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS: &str =
    "haar_macro_prior.physical_haar_energy_variogram_score_loss";

/// Physical energy score plus the waveform first-difference energy score.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS: &str =
    "haar_macro_prior.physical_haar_energy_first_difference_score_loss";

/// Unbiased lag-localized order-one variogram-score estimator.
pub const HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE: &str =
    "haar_macro_prior.waveform_variogram_score";

/// Physical-unit contribution of the waveform variogram score.
pub const HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION: &str =
    "haar_macro_prior.waveform_variogram_contribution";

/// Proper energy score over operator-normalized signed waveform first differences.
pub const HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE: &str =
    "haar_macro_prior.waveform_first_difference_energy_score";

/// Mean generated-to-target first-difference distance in physical units.
pub const HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE: &str =
    "haar_macro_prior.waveform_first_difference_target_distance";

/// Half the first-difference distance between the two generated samples.
pub const HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE: &str =
    "haar_macro_prior.waveform_first_difference_repulsive_distance";

/// First-difference repulsion divided by target distance with the standard floor.
pub const HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO: &str =
    "haar_macro_prior.waveform_first_difference_repulsion_to_target_ratio";

/// Log-spaced causal waveform lags scored by the versioned variogram objective.
pub const HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_LAGS: [NonZeroUsize; 10] = [
    NonZeroUsize::new(1).unwrap(),
    NonZeroUsize::new(2).unwrap(),
    NonZeroUsize::new(4).unwrap(),
    NonZeroUsize::new(8).unwrap(),
    NonZeroUsize::new(16).unwrap(),
    NonZeroUsize::new(32).unwrap(),
    NonZeroUsize::new(64).unwrap(),
    NonZeroUsize::new(128).unwrap(),
    NonZeroUsize::new(256).unwrap(),
    NonZeroUsize::new(512).unwrap(),
];

const PHYSICAL_HAAR_BANDS: [HaarBand; HAAR_BANDS] = [
    HaarBand::Low,
    HaarBand::LowMid,
    HaarBand::HighMid,
    HaarBand::High,
];

/// Mean generated-to-target distance in denormalized physical Haar units.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE: &str =
    "haar_macro_prior.physical_haar_target_distance";

/// Half the distance between the two generated physical Haar samples.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE: &str =
    "haar_macro_prior.physical_haar_repulsive_distance";

/// Repulsive distance divided by target distance with a fixed finite floor.
pub const HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO: &str =
    "haar_macro_prior.physical_haar_repulsion_to_target_ratio";

pub(super) const ENERGY_RATIO_DENOMINATOR_FLOOR: f64 = 1e-12;

/// Unscaled physical-band MSE emitted beside the optimized objective.
pub const HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE: &str = "haar_macro_prior.physical_band_mse";

/// Code-space MSE retained only as a diagnostic for decoded-space training.
pub const HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC: &str = "haar_macro_prior.code_mse_diagnostic";

pub(super) const DECODED_BAND_MSE_METRICS: [&str; HAAR_BANDS] = [
    "haar_macro_prior.physical_low_mse",
    "haar_macro_prior.physical_low_mid_mse",
    "haar_macro_prior.physical_high_mid_mse",
    "haar_macro_prior.physical_high_mse",
];

pub(super) const FACTORIZED_GAIN_MSE_METRICS: [&str; HAAR_BANDS] = [
    "haar_macro_prior.physical_low_gain_mse",
    "haar_macro_prior.physical_low_mid_gain_mse",
    "haar_macro_prior.physical_high_mid_gain_mse",
    "haar_macro_prior.physical_high_gain_mse",
];

pub(super) const FACTORIZED_SHAPE_COSINE_METRICS: [&str; HAAR_BANDS] = [
    "haar_macro_prior.physical_low_shape_cosine",
    "haar_macro_prior.physical_low_mid_shape_cosine",
    "haar_macro_prior.physical_high_mid_shape_cosine",
    "haar_macro_prior.physical_high_shape_cosine",
];

/// Runtime capability required by the selected persisted objective profile.
pub enum HaarMacroPriorTrainerObjective {
    /// Diagonal-Gaussian likelihood with no decoder dependency.
    GaussianNll,
    /// Deterministic code-space quadratic with no decoder dependency.
    CodeMse,
    /// Deterministic physical quadratic through one authenticated decoder.
    DecodedPhysicalMse(Box<HaarMacroAttentionDecoder>),
    /// True-prefix physical quadratic through the frozen corrector and decoder.
    DeployedOneStepPhysicalMse(Box<HaarMacroAttentionDecoder>),
    /// Direct physical quadratic with its authenticated normalization artifact.
    DirectPhysicalHaarMse(Box<HaarNormalization>),
    /// Factorized physical quadratic with its authenticated normalization artifact.
    FactorizedPhysicalHaarMse(Box<FactorizedPhysicalHaarObjective>),
    /// Two-sample physical energy score with its owned innovation stream.
    PhysicalHaarEnergyScore(Box<PhysicalHaarEnergyScoreObjective>),
    /// Physical energy plus lag-localized waveform variogram scoring.
    PhysicalHaarEnergyVariogramScore(Box<PhysicalHaarEnergyVariogramScoreObjective>),
    /// Physical energy plus a proper waveform first-difference energy score.
    PhysicalHaarEnergyFirstDifferenceScore(Box<PhysicalHaarEnergyFirstDifferenceScoreObjective>),
}

/// Authenticated normalization and derived bounds for factorized training.
pub struct FactorizedPhysicalHaarObjective {
    pub(super) normalization: HaarNormalization,
    pub(super) bounds: HaarPhysicalGainBounds,
}

impl FactorizedPhysicalHaarObjective {
    /// Derive the complete factorized objective capability from training statistics.
    pub fn new(normalization: HaarNormalization) -> Result<Self> {
        let bounds = HaarPhysicalGainBounds::from_normalization(&normalization)?;
        Ok(Self {
            normalization,
            bounds,
        })
    }

    /// Exact training-only normalization artifact.
    pub const fn normalization(&self) -> &HaarNormalization {
        &self.normalization
    }
}

/// Authenticated normalization and owned stochastic state for energy-score training.
pub struct PhysicalHaarEnergyScoreObjective {
    pub(super) normalization: HaarNormalization,
    pub(super) innovation: HaarMacroInnovationStream,
}

/// Authenticated stochastic state and fixed waveform scale for variogram training.
pub struct PhysicalHaarEnergyVariogramScoreObjective {
    pub(super) energy: PhysicalHaarEnergyScoreObjective,
    pub(super) waveform_scale: f64,
}

/// Authenticated stochastic state for first-difference energy scoring.
pub struct PhysicalHaarEnergyFirstDifferenceScoreObjective {
    pub(super) energy: PhysicalHaarEnergyScoreObjective,
}

impl PhysicalHaarEnergyFirstDifferenceScoreObjective {
    /// Bind the fixed first-difference policy to normalization and innovation state.
    pub fn new(normalization: HaarNormalization, seed: HaarMacroInnovationSeed) -> Self {
        Self {
            energy: PhysicalHaarEnergyScoreObjective::new(normalization, seed),
        }
    }

    /// Exact training-only normalization artifact.
    pub const fn normalization(&self) -> &HaarNormalization {
        self.energy.normalization()
    }

    /// Versioned innovation law fixed by this objective profile.
    pub const fn draw_policy(&self) -> HaarMacroInnovationDrawPolicy {
        self.energy.draw_policy()
    }
}

impl PhysicalHaarEnergyVariogramScoreObjective {
    /// Bind the fixed lag policy to normalization and the versioned innovation law.
    pub fn new(normalization: HaarNormalization, seed: HaarMacroInnovationSeed) -> Result<Self> {
        let mean_scale_squared = PHYSICAL_HAAR_BANDS
            .map(|band| normalization.band(band).scale().powi(2))
            .into_iter()
            .sum::<f64>()
            / HAAR_BANDS as f64;
        let waveform_scale = mean_scale_squared.sqrt();
        if !waveform_scale.is_finite() || waveform_scale <= 0.0 {
            return Err(helena::Error::validation(
                "macro prior variogram objective requires a finite positive waveform scale",
            ));
        }
        Ok(Self {
            energy: PhysicalHaarEnergyScoreObjective::new(normalization, seed),
            waveform_scale,
        })
    }

    /// Exact training-only normalization artifact.
    pub const fn normalization(&self) -> &HaarNormalization {
        self.energy.normalization()
    }

    /// Versioned innovation law fixed by this objective profile.
    pub const fn draw_policy(&self) -> HaarMacroInnovationDrawPolicy {
        self.energy.draw_policy()
    }

    /// Orthonormal-Haar scale that makes the variogram contribution physical-unit matched.
    pub const fn waveform_scale(&self) -> f64 {
        self.waveform_scale
    }
}

impl PhysicalHaarEnergyScoreObjective {
    /// Bind normalization and seed to the fixed versioned innovation law.
    pub fn new(normalization: HaarNormalization, seed: HaarMacroInnovationSeed) -> Self {
        Self {
            normalization,
            innovation: HaarMacroInnovationStream::new(seed),
        }
    }

    /// Exact training-only normalization artifact.
    pub const fn normalization(&self) -> &HaarNormalization {
        &self.normalization
    }

    /// Versioned innovation law fixed by this objective profile.
    pub const fn draw_policy(&self) -> HaarMacroInnovationDrawPolicy {
        HAAR_MACRO_INNOVATION_DRAW_POLICY
    }
}

impl HaarMacroPriorTrainerObjective {
    /// Persisted objective identity independent of its runtime capability.
    pub const fn profile(&self) -> HaarMacroPriorObjectiveProfile {
        match self {
            Self::GaussianNll => HaarMacroPriorObjectiveProfile::GaussianNllV1,
            Self::CodeMse => HaarMacroPriorObjectiveProfile::CodeMseV1,
            Self::DecodedPhysicalMse(_) => HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1,
            Self::DeployedOneStepPhysicalMse(_) => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            Self::DirectPhysicalHaarMse(_) => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            Self::FactorizedPhysicalHaarMse(_) => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            Self::PhysicalHaarEnergyScore(_) => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
            Self::PhysicalHaarEnergyVariogramScore(_) => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
            }
            Self::PhysicalHaarEnergyFirstDifferenceScore(_) => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
            }
        }
    }

    pub(super) const fn stochastic(&self) -> Option<&PhysicalHaarEnergyScoreObjective> {
        match self {
            Self::PhysicalHaarEnergyScore(objective) => Some(objective),
            Self::PhysicalHaarEnergyVariogramScore(objective) => Some(&objective.energy),
            Self::PhysicalHaarEnergyFirstDifferenceScore(objective) => Some(&objective.energy),
            _ => None,
        }
    }

    pub(super) fn stochastic_mut(&mut self) -> Option<&mut PhysicalHaarEnergyScoreObjective> {
        match self {
            Self::PhysicalHaarEnergyScore(objective) => Some(objective),
            Self::PhysicalHaarEnergyVariogramScore(objective) => Some(&mut objective.energy),
            Self::PhysicalHaarEnergyFirstDifferenceScore(objective) => Some(&mut objective.energy),
            _ => None,
        }
    }

    pub(super) const fn waveform_score(&self) -> StochasticWaveformScore {
        match self {
            Self::PhysicalHaarEnergyVariogramScore(objective) => {
                StochasticWaveformScore::Variogram {
                    waveform_scale: objective.waveform_scale,
                }
            }
            Self::PhysicalHaarEnergyFirstDifferenceScore(_) => {
                StochasticWaveformScore::FirstDifferenceEnergy
            }
            _ => StochasticWaveformScore::None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum StochasticWaveformScore {
    None,
    Variogram { waveform_scale: f64 },
    FirstDifferenceEnergy,
}

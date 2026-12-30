use clap::ValueEnum;
use helena_model::{
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA,
    HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA, HaarMacroInnovationDrawPolicy,
    HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile,
};

/// Train the source-bound causal macro prior over a retained suffix.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, ValueEnum)]
#[serde(rename_all = "snake_case")]
pub enum HaarMacroPriorLearningContract {
    /// Qualify deterministic next-token location with mean squared error.
    DeterministicLocation,
    /// Qualify a nonlinear 256-channel deterministic location head.
    DeterministicLocationMlp256,
    /// Train that nonlinear head through the frozen decoder in physical band units.
    DeterministicDecodedPhysicalMlp256,
    /// Train through the true-prefix frozen corrector and decoder in physical units.
    DeterministicDeployedOneStepPhysicalMlp256,
    /// Emit normalized physical Haar tokens and synthesize them without a decoder.
    DirectPhysicalHaarMlp256,
    /// Emit bounded physical gains times pooled unit-RMS Haar shapes.
    FactorizedPhysicalHaarMlp256,
    /// Learn an implicit physical sampler with the two-sample energy score.
    StochasticPhysicalHaarEnergyMlp256,
    /// Learn the same sampler with versioned open cap-64 output support.
    StochasticPhysicalHaarEnergyMlp256Cap64,
    /// Add a lag-localized waveform variogram score to the cap-64 sampler.
    StochasticPhysicalHaarEnergyVariogramMlp256Cap64,
    /// Use a bias-free local excitation filter with the waveform variogram score.
    StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64,
    /// Add a proper waveform first-difference score to the cap-64 sampler.
    StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64,
    /// Learn a fully diagonal Gaussian with negative log likelihood.
    #[default]
    DiagonalGaussian,
}

impl HaarMacroPriorLearningContract {
    pub(crate) const fn prior_config(self) -> HaarMacroPriorConfig {
        match self {
            Self::DeterministicLocation => HaarMacroPriorConfig::deterministic_location_64_v1(),
            Self::DeterministicLocationMlp256 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            Self::DeterministicDecodedPhysicalMlp256 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            Self::DeterministicDeployedOneStepPhysicalMlp256 => {
                HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
            }
            Self::DirectPhysicalHaarMlp256 => {
                HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
            }
            Self::FactorizedPhysicalHaarMlp256 => {
                HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
            }
            Self::StochasticPhysicalHaarEnergyMlp256 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            }
            Self::StochasticPhysicalHaarEnergyMlp256Cap64 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
            Self::StochasticPhysicalHaarEnergyVariogramMlp256Cap64 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
            Self::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64 => {
                HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1()
            }
            Self::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64 => {
                HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
            }
            Self::DiagonalGaussian => HaarMacroPriorConfig::gaussian_64_v1(),
        }
    }

    pub(crate) const fn objective(self) -> HaarMacroPriorObjectiveProfile {
        match self {
            Self::DeterministicLocation | Self::DeterministicLocationMlp256 => {
                HaarMacroPriorObjectiveProfile::CodeMseV1
            }
            Self::DeterministicDecodedPhysicalMlp256 => {
                HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
            }
            Self::DeterministicDeployedOneStepPhysicalMlp256 => {
                HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
            }
            Self::DirectPhysicalHaarMlp256 => {
                HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
            }
            Self::FactorizedPhysicalHaarMlp256 => {
                HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
            }
            Self::StochasticPhysicalHaarEnergyMlp256
            | Self::StochasticPhysicalHaarEnergyMlp256Cap64 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
            }
            Self::StochasticPhysicalHaarEnergyVariogramMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
            }
            Self::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64 => {
                HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
            }
            Self::DiagonalGaussian => HaarMacroPriorObjectiveProfile::GaussianNllV1,
        }
    }

    pub(crate) const fn recipe_objective(self) -> Option<HaarMacroPriorObjectiveProfile> {
        match self {
            Self::DeterministicDecodedPhysicalMlp256 => {
                Some(HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1)
            }
            Self::DeterministicDeployedOneStepPhysicalMlp256 => {
                Some(HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1)
            }
            Self::DirectPhysicalHaarMlp256 => {
                Some(HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1)
            }
            Self::FactorizedPhysicalHaarMlp256 => {
                Some(HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1)
            }
            Self::StochasticPhysicalHaarEnergyMlp256
            | Self::StochasticPhysicalHaarEnergyMlp256Cap64 => {
                Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1)
            }
            Self::StochasticPhysicalHaarEnergyVariogramMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64 => {
                Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1)
            }
            Self::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64 => {
                Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1)
            }
            Self::DeterministicLocation
            | Self::DeterministicLocationMlp256
            | Self::DiagonalGaussian => None,
        }
    }

    pub(crate) const fn gain_head_parameter_delta(self) -> usize {
        match self {
            Self::FactorizedPhysicalHaarMlp256 => 1_028,
            _ => 0,
        }
    }

    pub(crate) const fn innovation_projection_parameter_delta(self) -> usize {
        match self {
            Self::StochasticPhysicalHaarEnergyMlp256
            | Self::StochasticPhysicalHaarEnergyMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyVariogramMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64 => {
                HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA
            }
            Self::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64 => {
                HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA
            }
            _ => 0,
        }
    }

    pub(crate) const fn innovation_draw_policy(self) -> Option<HaarMacroInnovationDrawPolicy> {
        match self {
            Self::StochasticPhysicalHaarEnergyMlp256
            | Self::StochasticPhysicalHaarEnergyMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyVariogramMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64
            | Self::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64 => {
                Some(HAAR_MACRO_INNOVATION_DRAW_POLICY)
            }
            _ => None,
        }
    }
}

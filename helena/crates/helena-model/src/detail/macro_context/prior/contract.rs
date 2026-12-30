use helena::{Error, Result};
use serde::{Deserialize, Serialize};

use super::{HaarMacroStochasticPhysicalSupport, validate_prior_prefix_extent};

/// Learning contract for one complete causal macro token.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarMacroPriorTopology {
    /// Predict one 64-frame token from a non-empty causal prefix.
    #[default]
    Gaussian64V1,
    /// Qualify the deterministic location without learning an uncertainty model.
    DeterministicLocation64V1,
    /// Qualify a nonlinear deterministic location head without uncertainty.
    DeterministicLocationMlp256V1,
    /// Predict one direct normalized physical Haar token without uncertainty.
    DeterministicPhysicalHaarMlp256V1,
    /// Predict bounded physical gain times pooled unit-RMS shape.
    DeterministicFactorizedPhysicalHaarMlp256V1,
    /// Generate one bounded physical token from context and explicit innovation.
    StochasticPhysicalHaarEnergyMlp256V1,
    /// Generate one cap-64 physical token from context and explicit innovation.
    StochasticPhysicalHaarEnergyMlp256Cap64V1,
    /// Add locally filtered excitation to a context-owned physical center.
    StochasticPhysicalHaarLocalInnovationMlp256Cap64V1,
}

/// Persisted training objective for one causal macro-prior checkpoint.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarMacroPriorObjectiveProfile {
    /// Diagonal-Gaussian negative log likelihood in code space.
    #[default]
    GaussianNllV1,
    /// Mean squared deterministic location error in code space.
    CodeMseV1,
    /// Frozen-decoder quadratic in denormalized Haar-band units.
    DecodedPhysicalMseV1,
    /// True-prefix frozen-corrector and decoder quadratic in physical band units.
    DeployedOneStepPhysicalMseV1,
    /// Direct quadratic over normalized physical Haar coefficients.
    DirectPhysicalHaarMseV1,
    /// Composed quadratic over factorized denormalized physical coefficients.
    FactorizedPhysicalHaarMseV1,
    /// Two-sample energy score over denormalized physical Haar coefficients.
    PhysicalHaarEnergyScoreV1,
    /// Physical energy score plus a lag-localized waveform variogram score.
    PhysicalHaarEnergyVariogramScoreV1,
    /// Physical energy score plus a proper score over waveform first differences.
    PhysicalHaarEnergyFirstDifferenceScoreV1,
}

impl HaarMacroPriorObjectiveProfile {
    /// Reject objective and topology combinations with incompatible semantics.
    pub fn validate(self, config: HaarMacroPriorConfig) -> Result<()> {
        let valid = matches!(
            (self, config.topology()),
            (Self::GaussianNllV1, HaarMacroPriorTopology::Gaussian64V1)
                | (
                    Self::CodeMseV1,
                    HaarMacroPriorTopology::DeterministicLocation64V1
                        | HaarMacroPriorTopology::DeterministicLocationMlp256V1
                )
                | (
                    Self::DecodedPhysicalMseV1,
                    HaarMacroPriorTopology::DeterministicLocationMlp256V1
                )
                | (
                    Self::DeployedOneStepPhysicalMseV1,
                    HaarMacroPriorTopology::DeterministicLocationMlp256V1
                )
                | (
                    Self::DirectPhysicalHaarMseV1,
                    HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1
                )
                | (
                    Self::FactorizedPhysicalHaarMseV1,
                    HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1
                )
                | (
                    Self::PhysicalHaarEnergyScoreV1,
                    HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
                        | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
                )
                | (
                    Self::PhysicalHaarEnergyVariogramScoreV1,
                    HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
                        | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1
                )
                | (
                    Self::PhysicalHaarEnergyFirstDifferenceScoreV1,
                    HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
                )
        );
        if !valid {
            return Err(Error::validation(format!(
                "macro prior objective {self:?} is incompatible with topology {:?}",
                config.topology()
            )));
        }
        Ok(())
    }

    /// Historical objective implied by a checkpoint that predates objective persistence.
    pub const fn legacy_for(config: HaarMacroPriorConfig) -> Self {
        match config.topology() {
            HaarMacroPriorTopology::Gaussian64V1 => Self::GaussianNllV1,
            HaarMacroPriorTopology::DeterministicLocation64V1
            | HaarMacroPriorTopology::DeterministicLocationMlp256V1 => Self::CodeMseV1,
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1 => {
                Self::DirectPhysicalHaarMseV1
            }
            HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1 => {
                Self::FactorizedPhysicalHaarMseV1
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
            | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                Self::PhysicalHaarEnergyScoreV1
            }
        }
    }
}

/// Complete topology identity for the first causal macro prior.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroPriorConfig {
    pub(super) topology: HaarMacroPriorTopology,
}

impl HaarMacroPriorConfig {
    /// Diagonal Gaussian prediction over one complete macro token.
    pub const fn gaussian_64_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::Gaussian64V1,
        }
    }

    /// Deterministic location prediction over one complete macro token.
    pub const fn deterministic_location_64_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::DeterministicLocation64V1,
        }
    }

    /// Deterministic location with one 256-channel nonlinear hidden layer.
    pub const fn deterministic_location_mlp_256_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::DeterministicLocationMlp256V1,
        }
    }

    /// Deterministic direct physical Haar output with one 256-channel hidden layer.
    pub const fn deterministic_physical_haar_mlp_256_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        }
    }

    /// Deterministic bounded gain times unit-RMS physical Haar output.
    pub const fn deterministic_factorized_physical_haar_mlp_256_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::DeterministicFactorizedPhysicalHaarMlp256V1,
        }
    }

    /// Stochastic direct physical output trained by a two-sample energy score.
    pub const fn stochastic_physical_haar_energy_mlp_256_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1,
        }
    }

    /// Stochastic direct physical output with versioned open cap-64 support.
    pub const fn stochastic_physical_haar_energy_mlp_256_cap64_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1,
        }
    }

    /// Cap-64 physical output with a bias-free local innovation filter.
    pub const fn stochastic_physical_haar_local_innovation_mlp_256_cap64_v1() -> Self {
        Self {
            topology: HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1,
        }
    }

    /// Versioned topology selected by this config.
    pub const fn topology(self) -> HaarMacroPriorTopology {
        self.topology
    }

    /// Whether this topology carries a learned sampling distribution.
    pub const fn supports_sampling(self) -> bool {
        matches!(
            self.topology,
            HaarMacroPriorTopology::Gaussian64V1
                | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1
                | HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1
                | HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1
        )
    }

    /// Output support carried by stochastic physical topologies.
    pub const fn stochastic_physical_support(self) -> Option<HaarMacroStochasticPhysicalSupport> {
        match self.topology {
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256V1 => {
                Some(HaarMacroStochasticPhysicalSupport::Cap8V1)
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarEnergyMlp256Cap64V1 => {
                Some(HaarMacroStochasticPhysicalSupport::Cap64V1)
            }
            HaarMacroPriorTopology::StochasticPhysicalHaarLocalInnovationMlp256Cap64V1 => {
                Some(HaarMacroStochasticPhysicalSupport::Cap64V1)
            }
            _ => None,
        }
    }

    /// Validate a causal prefix before device allocation or attention.
    pub fn validate_prefix_extent(self, batch: usize, tokens: usize) -> Result<()> {
        validate_prior_prefix_extent(
            batch,
            tokens,
            super::super::CONTEXT_TOKENS,
            super::super::ATTENTION_HEADS,
        )
    }
}

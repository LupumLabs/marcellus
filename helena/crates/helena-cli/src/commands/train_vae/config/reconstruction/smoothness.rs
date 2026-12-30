use helena::{Error, Result};
use helena_train::InterpolationConsistencySpec;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct SmoothnessConfig {
    weight: f64,
    perturbation: f64,
}

impl SmoothnessConfig {
    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        if !self.weight.is_finite() || self.weight < 0.0 {
            return Err(Error::validation(format!(
                "smoothness.weight must be finite and non-negative, got {}",
                self.weight
            )));
        }
        if !self.perturbation.is_finite() || self.perturbation <= 0.0 {
            return Err(Error::validation(format!(
                "smoothness.perturbation must be finite and positive, got {}",
                self.perturbation
            )));
        }
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn spec(self) -> InterpolationConsistencySpec {
        InterpolationConsistencySpec {
            weight: self.weight,
            perturbation: self.perturbation,
        }
    }

    pub(in crate::commands::train_vae::config) fn weight(self) -> f64 {
        self.weight
    }

    pub(in crate::commands::train_vae::config) fn perturbation(self) -> f64 {
        self.perturbation
    }
}

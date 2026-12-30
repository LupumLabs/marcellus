use burn::prelude::*;
use helena::{Error, Result};

use super::{
    CODE_FRAMES_PER_TOKEN, CodeIdentity, HaarMacroNoise, HaarMacroPriorSourceIdentity,
    joint_code_channels, repack_codes, unpack_codes,
};
use crate::detail::BandCodeSet;
use crate::detail::band::validate_placement;

/// Opaque causal state that contains no current or future fine code.
#[derive(Clone)]
pub struct HaarMacroPriorState {
    pub(super) context: Tensor<2>,
    pub(super) output: CodeIdentity,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// One topology-qualified prediction over the next complete macro token.
pub struct HaarMacroPriorPrediction {
    pub(super) location: Tensor<3>,
    pub(super) diagonal_scale: Option<Tensor<3>>,
    pub(super) output: CodeIdentity,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

/// Host-side calibration measurements for one predicted macro token.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarMacroPriorTokenDiagnostics {
    location_rms_error: f32,
    prediction_rms_error: f32,
    calibration: Option<HaarMacroPriorCalibrationDiagnostics>,
}

/// Scale-dependent diagnostics emitted only by stochastic prior topologies.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct HaarMacroPriorCalibrationDiagnostics {
    negative_log_likelihood: f32,
    standardized_location_rms_error: f32,
    mean_scale: f32,
    minimum_scale: f32,
    maximum_scale: f32,
}

impl HaarMacroPriorTokenDiagnostics {
    pub(in crate::detail::macro_context::prior) const fn deterministic(error: f32) -> Self {
        Self {
            location_rms_error: error,
            prediction_rms_error: error,
            calibration: None,
        }
    }

    /// RMS error between the distribution location and the true token.
    pub const fn location_rms_error(self) -> f32 {
        self.location_rms_error
    }

    /// RMS error between the emitted token and the true token.
    pub const fn prediction_rms_error(self) -> f32 {
        self.prediction_rms_error
    }

    /// Scale-dependent diagnostics, absent for deterministic location prediction.
    pub const fn calibration(self) -> Option<HaarMacroPriorCalibrationDiagnostics> {
        self.calibration
    }
}

impl HaarMacroPriorCalibrationDiagnostics {
    /// Mean diagonal-Gaussian negative log likelihood.
    pub const fn negative_log_likelihood(self) -> f32 {
        self.negative_log_likelihood
    }

    /// Location RMS error after division by the predicted diagonal scale.
    pub const fn standardized_location_rms_error(self) -> f32 {
        self.standardized_location_rms_error
    }

    /// Mean predicted diagonal scale.
    pub const fn mean_scale(self) -> f32 {
        self.mean_scale
    }

    /// Minimum predicted diagonal scale.
    pub const fn minimum_scale(self) -> f32 {
        self.minimum_scale
    }

    /// Maximum predicted diagonal scale.
    pub const fn maximum_scale(self) -> f32 {
        self.maximum_scale
    }
}

impl HaarMacroPriorPrediction {
    /// Mean squared location error for one matching token.
    pub fn location_mean_squared_error(&self, target: &BandCodeSet) -> Result<Tensor<1>> {
        let target = self.checked_target(target.clone())?;
        Ok((target - self.location.clone())
            .powf_scalar(2.0)
            .mean()
            .reshape([1]))
    }

    /// Mean diagonal-Gaussian negative log likelihood for one matching token.
    pub fn negative_log_likelihood(self, target: BandCodeSet) -> Result<Tensor<1>> {
        let target = self.checked_target(target)?;
        let Some(scale) = self.diagonal_scale else {
            return Err(Error::validation(
                "deterministic macro prior has no likelihood scale",
            ));
        };
        let standardized_squared = ((target - self.location) / scale.clone())
            .powf_scalar(2.0)
            .mean();
        let mean_log_scale = scale.log().mean();
        Ok(standardized_squared.mul_scalar(0.5)
            + mean_log_scale
            + 0.5 * (2.0 * std::f64::consts::PI).ln())
    }

    /// Return the deterministic distribution location as source-branded codes.
    pub fn mean(self) -> Result<HaarMacroPredictedToken> {
        Ok(HaarMacroPredictedToken {
            codes: repack_codes(self.output, self.location)?,
            source_identity: self.source_identity,
        })
    }

    /// Apply explicit bounded standardized noise to the predicted token.
    pub fn sample(self, noise: &HaarMacroNoise) -> Result<HaarMacroPredictedToken> {
        let Some(scale) = &self.diagonal_scale else {
            return Err(Error::validation("deterministic macro prior cannot sample"));
        };
        let noise = self.noise_tensor(noise)?;
        Ok(HaarMacroPredictedToken {
            codes: repack_codes(self.output, self.location + scale.clone() * noise)?,
            source_identity: self.source_identity,
        })
    }

    /// Emit one token and synchronize bounded calibration metrics to the host.
    pub fn diagnose(
        self,
        target: BandCodeSet,
        noise: Option<&HaarMacroNoise>,
    ) -> Result<(HaarMacroPredictedToken, HaarMacroPriorTokenDiagnostics)> {
        let target = self.checked_target(target)?;
        let prediction = match (&self.diagonal_scale, noise) {
            (Some(scale), Some(noise)) => {
                self.location.clone() + scale.clone() * self.noise_tensor(noise)?
            }
            (_, None) => self.location.clone(),
            (None, Some(_)) => {
                return Err(Error::validation("deterministic macro prior cannot sample"));
            }
        };
        // Diagnostics need no saved extremum indices. Keep the emitted prediction tracked.
        let location_error = (target.clone() - self.location.clone()).without_autodiff();
        let prediction_error = (target - prediction.clone()).without_autodiff();
        let mut diagnostics = vec![
            location_error
                .clone()
                .powf_scalar(2.0)
                .mean()
                .sqrt()
                .reshape([1]),
            prediction_error.powf_scalar(2.0).mean().sqrt().reshape([1]),
        ];
        if let Some(scale) = self.diagonal_scale {
            let scale = scale.without_autodiff();
            let standardized = location_error / scale.clone();
            let nll = standardized.clone().powf_scalar(2.0).mean().mul_scalar(0.5)
                + scale.clone().log().mean()
                + 0.5 * (2.0 * std::f64::consts::PI).ln();
            diagnostics.extend([
                nll.reshape([1]),
                standardized.powf_scalar(2.0).mean().sqrt().reshape([1]),
                scale.clone().mean().reshape([1]),
                scale.clone().min().reshape([1]),
                scale.max().reshape([1]),
            ]);
        }
        let values = Tensor::cat(diagnostics, 0)
            .try_into_data()
            .map_err(burn::tensor::TensorReadError::from)
            .and_then(|data| data.try_into_vec::<f32>().map_err(Into::into))
            .map_err(|error| {
                Error::validation(format!("invalid macro prior diagnostics: {error}"))
            })?;
        if !matches!(values.len(), 2 | 7) || values.iter().any(|value| !value.is_finite()) {
            return Err(Error::validation(
                "macro prior diagnostics must contain two or seven finite values",
            ));
        }
        let calibration = (values.len() == 7).then(|| HaarMacroPriorCalibrationDiagnostics {
            negative_log_likelihood: values[2],
            standardized_location_rms_error: values[3],
            mean_scale: values[4],
            minimum_scale: values[5],
            maximum_scale: values[6],
        });
        Ok((
            HaarMacroPredictedToken {
                codes: repack_codes(self.output, prediction)?,
                source_identity: self.source_identity,
            },
            HaarMacroPriorTokenDiagnostics {
                location_rms_error: values[0],
                prediction_rms_error: values[1],
                calibration,
            },
        ))
    }

    fn checked_target(&self, target: BandCodeSet) -> Result<Tensor<3>> {
        if target.config() != self.output.config
            || target.original_len() != self.output.original_len
            || target.normalization() != self.output.normalization
            || target.batch() != self.output.batch
            || target.frames() != self.output.frames
        {
            return Err(Error::validation(
                "macro prior target does not match the predicted token identity",
            ));
        }
        validate_placement(
            &self.location,
            target.low().tensor(),
            "macro prior and target",
        )?;
        Ok(unpack_codes(target).1)
    }

    fn noise_tensor(&self, noise: &HaarMacroNoise) -> Result<Tensor<3>> {
        if noise.batch != self.output.batch {
            return Err(Error::shape(vec![self.output.batch], vec![noise.batch]));
        }
        let shape = [noise.batch, joint_code_channels(), CODE_FRAMES_PER_TOKEN];
        Ok(Tensor::from_data(
            TensorData::new(noise.values.clone(), shape),
            &self.location.device(),
        ))
    }
}

/// One predicted token carrying the exact prior-context checkpoint identity.
pub struct HaarMacroPredictedToken {
    pub(super) codes: BandCodeSet,
    pub(super) source_identity: HaarMacroPriorSourceIdentity,
}

impl HaarMacroPredictedToken {
    /// Exact trained attention checkpoint that conditioned this token.
    pub const fn source_identity(&self) -> HaarMacroPriorSourceIdentity {
        self.source_identity
    }

    /// Borrow the predicted Haar codes without discarding their prior identity.
    pub const fn codes(&self) -> &BandCodeSet {
        &self.codes
    }

    /// Consume the provenance wrapper at an explicit composition boundary.
    pub fn into_codes(self) -> BandCodeSet {
        self.codes
    }
}

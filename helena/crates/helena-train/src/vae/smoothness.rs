use burn::tensor::{Device, Tensor};

use helena::{Error, Result};

use crate::mrstft::MultiResolutionStftLoss;

/// The interpolation-consistency smoothness objective (`SYNTH-6`): make the decoder
/// interpolate linearly in log-magnitude spectral space between nearby latent points.
///
/// Along a short latent step `z -> z + eps * delta`, with
/// `y0 = decode(z)`, `y_mid = decode(z + 0.5 * eps * delta)`, and
/// `y1 = decode(z + eps * delta)`, the penalty is the midpoint's deviation from the
/// endpoint average in log-magnitude space. It permits large smooth changes while
/// penalizing decoded curvature.
///
/// The trainer owns the RNG and decoder, then hands the decoded triple here.
pub struct InterpolationConsistency {
    features: MultiResolutionStftLoss,
    weight: f64,
    perturbation: f64,
}

/// Three decoded interpolation points packed in point-major batch order.
pub(crate) struct DecodedInterpolation {
    waveforms: Tensor<3>,
    observations_per_point: usize,
    far_observation_start: usize,
}

impl DecodedInterpolation {
    pub(crate) fn new(waveforms: Tensor<3>, point_batch: usize) -> Result<Self> {
        let [combined_batch, channels, _] = waveforms.dims();
        if point_batch == 0 || channels == 0 {
            return Err(Error::validation(
                "smoothness interpolation needs non-zero batch and channels",
            ));
        }
        let expected = point_batch
            .checked_mul(3)
            .ok_or_else(|| Error::validation("smoothness interpolation batch overflows usize"))?;
        if combined_batch != expected {
            return Err(Error::shape(
                vec![expected, channels],
                vec![combined_batch, channels],
            ));
        }
        let observations_per_point = point_batch.checked_mul(channels).ok_or_else(|| {
            Error::validation("smoothness interpolation observation count overflows usize")
        })?;
        let far_observation_start = observations_per_point.checked_mul(2).ok_or_else(|| {
            Error::validation("smoothness interpolation observation offset overflows usize")
        })?;
        Ok(Self {
            waveforms,
            observations_per_point,
            far_observation_start,
        })
    }
}

impl InterpolationConsistency {
    /// Build from the spectral feature space, penalty weight, and latent probe scale.
    pub fn new(features: MultiResolutionStftLoss, weight: f64, perturbation: f64) -> Result<Self> {
        if !weight.is_finite() || weight < 0.0 {
            return Err(Error::validation(format!(
                "interpolation-consistency weight must be finite and non-negative, got {weight}"
            )));
        }
        if !perturbation.is_finite() || perturbation <= 0.0 {
            return Err(Error::validation(format!(
                "interpolation-consistency perturbation scale must be finite and positive, \
                 got {perturbation}"
            )));
        }
        Ok(Self {
            features,
            weight,
            perturbation,
        })
    }

    /// Build over the standard 512/1024/2048 MR-STFT resolution set.
    pub fn standard(weight: f64, perturbation: f64, device: &Device) -> Result<Self> {
        Self::new(
            MultiResolutionStftLoss::standard(device),
            weight,
            perturbation,
        )
    }

    /// The penalty weight.
    pub fn weight(&self) -> f64 {
        self.weight
    }

    /// The latent probe scale the trainer perturbs the control surface with.
    pub fn perturbation(&self) -> f64 {
        self.perturbation
    }

    pub(super) fn validate_training_device(&self, device: &Device) -> Result<()> {
        self.features.validate_training_device(device)
    }

    /// The minimum clip length this objective can score.
    pub fn min_signal_len(&self) -> usize {
        self.features.max_window()
    }

    /// Score a decoded latent-interpolation triple.
    pub fn forward(&self, y0: Tensor<3>, y_mid: Tensor<3>, y1: Tensor<3>) -> Result<Tensor<1>> {
        self.features.validate_pair(&y0, &y_mid)?;
        self.features.validate_pair(&y0, &y1)?;
        let point_batch = y0.dims()[0];
        let decoded = DecodedInterpolation::new(Tensor::cat(vec![y0, y_mid, y1], 0), point_batch)?;
        self.forward_decoded(decoded)
    }

    pub(crate) fn forward_decoded(&self, decoded: DecodedInterpolation) -> Result<Tensor<1>> {
        let observations = decoded.observations_per_point;
        let far_start = decoded.far_observation_start;
        let magnitudes = self.features.log_magnitudes_channels(decoded.waveforms)?;
        let resolutions = magnitudes.len();
        let device = magnitudes[0].device();

        let mut total = Tensor::<1>::zeros([1], &device);
        for magnitude in magnitudes {
            let l0 = magnitude.clone().narrow(0, 0, observations);
            let l_mid = magnitude.clone().narrow(0, observations, observations);
            let l1 = magnitude.narrow(0, far_start, observations);
            let chord = l0.add(l1).mul_scalar(0.5);
            let deviation = l_mid.sub(chord);
            total = total + deviation.clone().mul(deviation).mean();
        }
        Ok(total.div_scalar(resolutions as f64).mul_scalar(self.weight))
    }

    #[cfg(test)]
    pub(crate) fn forward_separate_reference(
        &self,
        y0: Tensor<3>,
        y_mid: Tensor<3>,
        y1: Tensor<3>,
    ) -> Result<Tensor<1>> {
        let m0 = self.features.log_magnitudes_channels(y0)?;
        let m_mid = self.features.log_magnitudes_channels(y_mid)?;
        let m1 = self.features.log_magnitudes_channels(y1)?;
        let resolutions = m_mid.len();
        let device = m_mid[0].device();
        let mut total = Tensor::<1>::zeros([1], &device);
        for ((l0, l_mid), l1) in m0.into_iter().zip(m_mid).zip(m1) {
            let deviation = l_mid - l0.add(l1).mul_scalar(0.5);
            total = total + deviation.clone().mul(deviation).mean();
        }
        Ok(total.div_scalar(resolutions as f64).mul_scalar(self.weight))
    }
}

use burn::prelude::*;
use burn::tensor::activation::tanh;
use helena::{Error, Result};

use crate::causal::{CausalConv1d, CausalConv1dConfig, CausalWeightNormalization};

pub(super) fn body_film_projection_config(
    feature_dim: usize,
    body_dim: usize,
) -> Result<CausalConv1dConfig> {
    let output_dim = body_dim
        .checked_mul(2)
        .ok_or_else(|| Error::validation("decoder body FiLM width overflows usize"))?;
    Ok(CausalConv1dConfig::new(feature_dim, output_dim, 1)
        .with_bias(true)
        .with_weight_normalization(CausalWeightNormalization::None))
}

pub(super) fn input_film_projection_config(
    feature_dim: usize,
    latent_dim: usize,
) -> Result<CausalConv1dConfig> {
    let output_dim = latent_dim
        .checked_mul(2)
        .ok_or_else(|| Error::validation("decoder input FiLM width overflows usize"))?;
    Ok(CausalConv1dConfig::new(feature_dim, output_dim, 1)
        .with_bias(true)
        .with_weight_normalization(CausalWeightNormalization::None))
}

/// Owned tensors for one decoder invocation.
pub struct DecoderInput {
    pub(super) latent: Tensor<3>,
    pub(super) residual_latent: Option<Tensor<3>>,
    pub(super) conditioning: Option<Tensor<3>>,
}

/// Bounded latent-space modulation emitted by decoder-input FiLM.
///
/// The zero-conditioning tensors retain the trained projection's response when
/// feature values are all zero. For the current pointwise affine projection,
/// this isolates its learned bias without exposing parameter-layout details.
#[derive(Clone)]
pub struct DecoderInputFilmModulation {
    scale_delta: Tensor<3>,
    shift: Tensor<3>,
    zero_conditioning_scale_delta: Tensor<3>,
    zero_conditioning_shift: Tensor<3>,
}

impl DecoderInputFilmModulation {
    /// Bounded multiplicative delta for the provided features. The applied scale
    /// is `1 + scale_delta`.
    pub fn scale_delta(&self) -> &Tensor<3> {
        &self.scale_delta
    }

    /// Bounded additive shift for the provided features.
    pub fn shift(&self) -> &Tensor<3> {
        &self.shift
    }

    /// Multiplicative delta when all conditioning features are zero.
    pub fn zero_conditioning_scale_delta(&self) -> &Tensor<3> {
        &self.zero_conditioning_scale_delta
    }

    /// Additive shift when all conditioning features are zero.
    pub fn zero_conditioning_shift(&self) -> &Tensor<3> {
        &self.zero_conditioning_shift
    }
}

pub(super) struct DecoderInputFilmApplication {
    pub(super) modulated: Tensor<3>,
    pub(super) without_film: Tensor<3>,
    pub(super) with_zero_conditioning: Tensor<3>,
    pub(super) modulation: DecoderInputFilmModulation,
}

/// Bounded modulation at the post-upsampling decoder body/head boundary.
#[derive(Clone)]
pub struct DecoderBodyFilmModulation {
    scale_delta: Tensor<3>,
    shift: Tensor<3>,
    zero_conditioning_scale_delta: Tensor<3>,
    zero_conditioning_shift: Tensor<3>,
}

impl DecoderBodyFilmModulation {
    /// Bounded multiplicative delta for the provided features.
    pub fn scale_delta(&self) -> &Tensor<3> {
        &self.scale_delta
    }

    /// Bounded additive shift for the provided features.
    pub fn shift(&self) -> &Tensor<3> {
        &self.shift
    }

    /// Multiplicative delta when all conditioning features are zero.
    pub fn zero_conditioning_scale_delta(&self) -> &Tensor<3> {
        &self.zero_conditioning_scale_delta
    }

    /// Additive shift when all conditioning features are zero.
    pub fn zero_conditioning_shift(&self) -> &Tensor<3> {
        &self.zero_conditioning_shift
    }
}

pub(super) struct DecoderBodyFilmApplication {
    pub(super) modulated: Tensor<3>,
    pub(super) without_film: Tensor<3>,
    pub(super) with_zero_conditioning: Tensor<3>,
    pub(super) modulation: DecoderBodyFilmModulation,
}

impl DecoderInput {
    pub(in crate::vae) fn validate_parts(
        latent: &Tensor<3>,
        residual: Option<&Tensor<3>>,
        conditioning: Option<&Tensor<3>>,
    ) -> Result<()> {
        let [batch, _, frames] = latent.dims();
        if batch == 0 || frames == 0 {
            return Err(Error::validation(
                "decoder latent needs a nonempty batch and frame axis",
            ));
        }
        let device = latent.device();
        let dtype = latent.dtype();
        if let Some(residual) = residual {
            crate::validate_tensor_placement(residual, &device, dtype, "decoder residual latent")?;
        }
        if let Some(features) = conditioning {
            crate::validate_tensor_placement(features, &device, dtype, "decoder conditioning")?;
        }
        Ok(())
    }

    /// A stochastic latent for a decoder without FiLM conditioning.
    pub fn latent_only(latent: Tensor<3>) -> Self {
        Self {
            latent,
            residual_latent: None,
            conditioning: None,
        }
    }

    /// A decoder-body latent and a disjoint residual-only latent.
    pub fn residual_split(latent: Tensor<3>, residual_latent: Tensor<3>) -> Self {
        Self {
            latent,
            residual_latent: Some(residual_latent),
            conditioning: None,
        }
    }

    /// A stochastic latent and its separate frame-rate FiLM features.
    pub fn frame_conditioned(latent: Tensor<3>, conditioning: Tensor<3>) -> Self {
        Self {
            latent,
            residual_latent: None,
            conditioning: Some(conditioning),
        }
    }

    pub(in crate::vae) fn with_conditioning(mut self, conditioning: Tensor<3>) -> Self {
        self.conditioning = Some(conditioning);
        self
    }

    /// The stochastic latent carried by this input.
    pub fn latent(&self) -> &Tensor<3> {
        &self.latent
    }

    /// Residual-only latent, when the encoder posterior is partitioned.
    pub fn residual_latent(&self) -> Option<&Tensor<3>> {
        self.residual_latent.as_ref()
    }
}

/// Identity-initialized bounded FiLM at the decoder's latent boundary.
#[derive(Module, Debug)]
pub(super) struct DecoderInputFilm {
    projection: CausalConv1d,
    feature_dim: usize,
    latent_dim: usize,
}

/// Identity-initialized bounded FiLM after decoder upsampling and before its heads.
#[derive(Module, Debug)]
pub(super) struct DecoderBodyFilm {
    projection: CausalConv1d,
    feature_dim: usize,
    body_dim: usize,
    frame_factor: usize,
}

impl DecoderInputFilm {
    pub(super) fn try_new(feature_dim: usize, latent_dim: usize, device: &Device) -> Result<Self> {
        let config = input_film_projection_config(feature_dim, latent_dim)?;
        config.validate_zero_initialization()?;
        Ok(Self {
            projection: config.try_init_zeroed(device)?,
            feature_dim,
            latent_dim,
        })
    }

    pub(super) fn apply(&self, latent: Tensor<3>, conditioning: Tensor<3>) -> Result<Tensor<3>> {
        self.validate_shapes(&latent, &conditioning)?;
        let (scale_delta, shift) = self.project(conditioning);
        Ok(Self::modulate(latent, scale_delta, shift))
    }

    pub(super) fn apply_attributed(
        &self,
        latent: Tensor<3>,
        conditioning: Tensor<3>,
    ) -> Result<DecoderInputFilmApplication> {
        self.validate_shapes(&latent, &conditioning)?;
        let (scale_delta, shift) = self.project(conditioning.clone());
        let (zero_conditioning_scale_delta, zero_conditioning_shift) =
            self.project(conditioning.zeros_like());
        let modulated = Self::modulate(latent.clone(), scale_delta.clone(), shift.clone());
        let with_zero_conditioning = Self::modulate(
            latent.clone(),
            zero_conditioning_scale_delta.clone(),
            zero_conditioning_shift.clone(),
        );
        Ok(DecoderInputFilmApplication {
            modulated,
            without_film: latent,
            with_zero_conditioning,
            modulation: DecoderInputFilmModulation {
                scale_delta,
                shift,
                zero_conditioning_scale_delta,
                zero_conditioning_shift,
            },
        })
    }

    fn validate_shapes(&self, latent: &Tensor<3>, conditioning: &Tensor<3>) -> Result<()> {
        let [batch, latent_dim, frames] = latent.dims();
        let [feature_batch, feature_dim, feature_frames] = conditioning.dims();
        if latent_dim != self.latent_dim {
            return Err(Error::shape(
                vec![batch, self.latent_dim, frames],
                vec![batch, latent_dim, frames],
            ));
        }
        if feature_batch != batch || feature_dim != self.feature_dim || feature_frames != frames {
            return Err(Error::shape(
                vec![batch, self.feature_dim, frames],
                vec![feature_batch, feature_dim, feature_frames],
            ));
        }
        Ok(())
    }

    fn project(&self, conditioning: Tensor<3>) -> (Tensor<3>, Tensor<3>) {
        let modulation = self.projection.forward_prevalidated(conditioning);
        let scale_delta = tanh(modulation.clone().narrow(1, 0, self.latent_dim));
        let shift = tanh(modulation.narrow(1, self.latent_dim, self.latent_dim));
        (scale_delta, shift)
    }

    fn modulate(latent: Tensor<3>, scale_delta: Tensor<3>, shift: Tensor<3>) -> Tensor<3> {
        latent.mul(scale_delta.add_scalar(1.0)).add(shift)
    }

    pub(super) const fn feature_dim(&self) -> usize {
        self.feature_dim
    }
}

impl DecoderBodyFilm {
    pub(super) fn try_new(
        feature_dim: usize,
        body_dim: usize,
        frame_factor: usize,
        device: &Device,
    ) -> Result<Self> {
        let config = body_film_projection_config(feature_dim, body_dim)?;
        config.validate_zero_initialization()?;
        Ok(Self {
            projection: config.try_init_zeroed(device)?,
            feature_dim,
            body_dim,
            frame_factor,
        })
    }

    pub(super) fn apply(&self, body: Tensor<3>, conditioning: Tensor<3>) -> Result<Tensor<3>> {
        self.validate_shapes(&body, &conditioning)?;
        let (scale_delta, shift) = self.project(conditioning);
        Ok(DecoderInputFilm::modulate(body, scale_delta, shift))
    }

    pub(super) fn validate_decoder_input(
        &self,
        latent: &Tensor<3>,
        conditioning: &Tensor<3>,
    ) -> Result<()> {
        let [batch, _, latent_frames] = latent.dims();
        let [feature_batch, feature_dim, feature_frames] = conditioning.dims();
        latent_frames
            .checked_mul(self.frame_factor)
            .ok_or_else(|| Error::validation("decoder body FiLM frame count overflows usize"))?;
        if feature_batch != batch
            || feature_dim != self.feature_dim
            || feature_frames != latent_frames
        {
            return Err(Error::shape(
                vec![batch, self.feature_dim, latent_frames],
                vec![feature_batch, feature_dim, feature_frames],
            ));
        }
        Ok(())
    }

    pub(super) fn apply_prevalidated(&self, body: Tensor<3>, conditioning: Tensor<3>) -> Tensor<3> {
        let (scale_delta, shift) = self.project(conditioning);
        DecoderInputFilm::modulate(body, scale_delta, shift)
    }

    pub(super) fn apply_attributed(
        &self,
        body: Tensor<3>,
        conditioning: Tensor<3>,
    ) -> Result<DecoderBodyFilmApplication> {
        self.validate_shapes(&body, &conditioning)?;
        let (scale_delta, shift) = self.project(conditioning.clone());
        let (zero_conditioning_scale_delta, zero_conditioning_shift) =
            self.project(conditioning.zeros_like());
        let modulated =
            DecoderInputFilm::modulate(body.clone(), scale_delta.clone(), shift.clone());
        let with_zero_conditioning = DecoderInputFilm::modulate(
            body.clone(),
            zero_conditioning_scale_delta.clone(),
            zero_conditioning_shift.clone(),
        );
        Ok(DecoderBodyFilmApplication {
            modulated,
            without_film: body,
            with_zero_conditioning,
            modulation: DecoderBodyFilmModulation {
                scale_delta,
                shift,
                zero_conditioning_scale_delta,
                zero_conditioning_shift,
            },
        })
    }

    fn validate_shapes(&self, body: &Tensor<3>, conditioning: &Tensor<3>) -> Result<()> {
        let [batch, body_dim, body_frames] = body.dims();
        let [feature_batch, feature_dim, feature_frames] = conditioning.dims();
        let expected_body_frames = feature_frames
            .checked_mul(self.frame_factor)
            .ok_or_else(|| Error::validation("decoder body FiLM frame count overflows usize"))?;
        if body_dim != self.body_dim || body_frames != expected_body_frames {
            return Err(Error::shape(
                vec![batch, self.body_dim, expected_body_frames],
                vec![batch, body_dim, body_frames],
            ));
        }
        if feature_batch != batch || feature_dim != self.feature_dim {
            return Err(Error::shape(
                vec![batch, self.feature_dim, feature_frames],
                vec![feature_batch, feature_dim, feature_frames],
            ));
        }
        Ok(())
    }

    fn project(&self, conditioning: Tensor<3>) -> (Tensor<3>, Tensor<3>) {
        let modulation = self.projection.forward_prevalidated(conditioning);
        let scale_delta = tanh(modulation.clone().narrow(1, 0, self.body_dim));
        let shift = tanh(modulation.narrow(1, self.body_dim, self.body_dim));
        (
            repeat_frames(scale_delta, self.frame_factor),
            repeat_frames(shift, self.frame_factor),
        )
    }

    pub(super) const fn feature_dim(&self) -> usize {
        self.feature_dim
    }
}

fn repeat_frames(values: Tensor<3>, factor: usize) -> Tensor<3> {
    let [batch, channels, frames] = values.dims();
    let expanded: Tensor<4> = values.unsqueeze_dim(3).repeat_dim(3, factor);
    expanded.reshape([batch, channels, frames * factor])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::max_abs_diff;

    #[test]
    fn zero_initialized_film_is_exact_identity() {
        let device = crate::cpu_device();
        let film = DecoderInputFilm::try_new(1, 2, &device).unwrap();
        let latent = Tensor::from_floats([[[0.25, -0.5], [1.0, -1.0]]], &device);
        let conditioning = Tensor::ones([1, 1, 2], &device);

        let got = film.apply(latent.clone(), conditioning).unwrap();

        assert_eq!(max_abs_diff(got, latent), 0.0);
    }

    #[test]
    fn identity_film_projection_remains_learnable() {
        let device = crate::cpu_device().autodiff();
        let film = DecoderInputFilm::try_new(1, 2, &device).unwrap();
        let weight = film.projection.raw_weight();
        let latent = Tensor::<3>::ones([1, 2, 3], &device);
        let conditioning = Tensor::<3>::ones([1, 1, 3], &device);

        let grads = film.apply(latent, conditioning).unwrap().sum().backward();
        let values = weight
            .grad(&grads)
            .expect("FiLM projection weight gradient")
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();

        assert!(values.iter().all(|value| value.is_finite()));
        assert!(values.iter().any(|value| *value != 0.0));
    }

    #[test]
    fn zero_initialized_body_film_is_exact_identity_and_learnable() {
        let device = crate::cpu_device().autodiff();
        let film = DecoderBodyFilm::try_new(1, 3, 2, &device).unwrap();
        let weight = film.projection.raw_weight();
        let body = Tensor::<3>::ones([1, 3, 4], &device);
        let conditioning = Tensor::<3>::ones([1, 1, 2], &device);

        let got = film.apply(body.clone(), conditioning.clone()).unwrap();
        assert_eq!(max_abs_diff(got.inner(), body.clone().inner()), 0.0);

        let grads = film.apply(body, conditioning).unwrap().sum().backward();
        let values = weight
            .grad(&grads)
            .expect("body FiLM projection weight gradient")
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        assert!(values.iter().all(|value| value.is_finite()));
        assert!(values.iter().any(|value| *value != 0.0));
    }

    #[test]
    fn body_film_rejects_a_rate_mismatch() {
        let device = crate::cpu_device();
        let film = DecoderBodyFilm::try_new(1, 3, 2, &device).unwrap();
        let body = Tensor::<3>::ones([1, 3, 5], &device);
        let conditioning = Tensor::<3>::ones([1, 1, 2], &device);

        assert!(matches!(
            film.apply(body, conditioning),
            Err(Error::Shape { .. })
        ));
    }
}

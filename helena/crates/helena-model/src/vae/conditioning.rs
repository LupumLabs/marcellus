use burn::prelude::*;
use burn::tensor::TensorData;
use helena::{Error, Result};
use serde::{Deserialize, Serialize};

use super::DecoderInput;

/// Decoder-side conditioning carried at the latent frame rate.
///
/// `Disabled` preserves the latent-only contract. `FrameEnergy` concatenates RMS
/// features with the posterior. The FiLM variants keep the stochastic latent at
/// its declared width and route the same features through bounded decoder FiLM at
/// an explicit architecture boundary.
/// Both derive features from the reconstruction window, so neither is source-data
/// conditioning.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum VaeConditioningConfig {
    /// No decoder conditioning. Decoder input width equals encoder latent width.
    #[default]
    Disabled,
    /// Per-latent-frame RMS energy, one feature per audio channel.
    FrameEnergy {
        /// Audio channel count. Must equal the synth channel count.
        channels: usize,
    },
    /// Per-channel RMS energy through identity-initialized decoder FiLM.
    FrameEnergyFilm {
        /// Audio channel count. Must equal the synth channel count.
        channels: usize,
    },
    /// Per-channel RMS energy through identity-initialized post-upsampling FiLM.
    FrameEnergyBodyFilm {
        /// Audio channel count. Must equal the synth channel count.
        channels: usize,
    },
}

impl VaeConditioningConfig {
    /// Disabled decoder conditioning.
    pub const fn disabled() -> Self {
        Self::Disabled
    }

    /// Per-channel frame-energy conditioning.
    pub const fn frame_energy(channels: usize) -> Self {
        Self::FrameEnergy { channels }
    }

    /// Per-channel frame-energy FiLM conditioning.
    pub const fn frame_energy_film(channels: usize) -> Self {
        Self::FrameEnergyFilm { channels }
    }

    /// Per-channel frame-energy FiLM at the decoder body/head boundary.
    pub const fn frame_energy_body_film(channels: usize) -> Self {
        Self::FrameEnergyBodyFilm { channels }
    }

    /// Whether this VAE remains a latent-only decoder.
    pub const fn is_disabled(self) -> bool {
        matches!(self, Self::Disabled)
    }

    /// Number of frame-rate conditioning features.
    pub const fn feature_dim(self) -> usize {
        match self {
            Self::Disabled => 0,
            Self::FrameEnergy { channels }
            | Self::FrameEnergyFilm { channels }
            | Self::FrameEnergyBodyFilm { channels } => channels,
        }
    }

    pub(super) fn decoder_input_dim(self, posterior_dim: usize) -> Option<usize> {
        match self {
            Self::Disabled | Self::FrameEnergyFilm { .. } | Self::FrameEnergyBodyFilm { .. } => {
                Some(posterior_dim)
            }
            Self::FrameEnergy { .. } => posterior_dim.checked_add(self.feature_dim()),
        }
    }

    pub(super) const fn decoder_film_feature_dim(self) -> Option<usize> {
        match self {
            Self::FrameEnergyFilm { channels } => Some(channels),
            Self::Disabled | Self::FrameEnergy { .. } | Self::FrameEnergyBodyFilm { .. } => None,
        }
    }

    #[cfg(test)]
    pub(super) const fn uses_decoder_input_film(self) -> bool {
        matches!(self, Self::FrameEnergyFilm { .. })
    }

    #[cfg(test)]
    pub(super) const fn uses_decoder_body_film(self) -> bool {
        matches!(self, Self::FrameEnergyBodyFilm { .. })
    }

    pub(super) const fn decoder_body_film_feature_dim(self) -> Option<usize> {
        match self {
            Self::FrameEnergyBodyFilm { channels } => Some(channels),
            Self::Disabled | Self::FrameEnergy { .. } | Self::FrameEnergyFilm { .. } => None,
        }
    }

    /// Check local invariants. Cross-boundary matching against the synth and decoder
    /// input width lives in [`super::VaeConfig`].
    pub fn validate(self) -> Result<()> {
        match self {
            Self::Disabled => Ok(()),
            Self::FrameEnergy { channels }
            | Self::FrameEnergyFilm { channels }
            | Self::FrameEnergyBodyFilm { channels }
                if channels > 0 =>
            {
                Ok(())
            }
            Self::FrameEnergy { .. }
            | Self::FrameEnergyFilm { .. }
            | Self::FrameEnergyBodyFilm { .. } => Err(Error::validation(
                "frame_energy conditioning needs positive channels",
            )),
        }
    }

    /// Route already-partitioned latent and frame-rate features into the decoder
    /// contract.
    ///
    /// Concatenative conditioning returns one latent-only decoder input after the
    /// join. FiLM retains separate tensors. Missing, extra, or mismatched features
    /// fail before decoder execution. This stays private to the VAE composition:
    /// conditioning alone cannot know whether a full posterior must first be split
    /// into decoder-body and residual-only coordinates. Public callers route through
    /// [`super::VaeConfig::decoder_input`] or [`super::Vae::decoder_input`], which own
    /// that invariant.
    pub(super) fn decoder_input(
        self,
        z: Tensor<3>,
        residual_latent: Option<Tensor<3>>,
        conditioning: Option<Tensor<3>>,
    ) -> Result<DecoderInput> {
        DecoderInput::validate_parts(&z, residual_latent.as_ref(), conditioning.as_ref())?;
        match (self, conditioning) {
            (Self::Disabled, None) => Ok(decoder_latents(z, residual_latent)),
            (Self::Disabled, Some(_)) => Err(Error::validation(
                "unconditioned VAE does not accept decoder conditioning",
            )),
            (Self::FrameEnergy { channels }, Some(features)) => {
                let [batch, latent_dim, frames] = z.dims();
                let [feature_batch, feature_dim, feature_frames] = features.dims();
                if feature_batch != batch || feature_dim != channels || feature_frames != frames {
                    return Err(Error::shape(
                        vec![batch, channels, frames],
                        vec![feature_batch, feature_dim, feature_frames],
                    ));
                }
                if latent_dim.checked_add(feature_dim).is_none() {
                    return Err(Error::validation(
                        "decoder conditioning input width overflows usize",
                    ));
                }
                Ok(decoder_latents(
                    Tensor::cat(vec![z, features], 1),
                    residual_latent,
                ))
            }
            (Self::FrameEnergy { .. }, None) => Err(Error::validation(
                "frame_energy VAE decode requires frame-energy conditioning",
            )),
            (Self::FrameEnergyFilm { channels }, Some(features)) => {
                let [batch, _, frames] = z.dims();
                let [feature_batch, feature_dim, feature_frames] = features.dims();
                if feature_batch != batch || feature_dim != channels || feature_frames != frames {
                    return Err(Error::shape(
                        vec![batch, channels, frames],
                        vec![feature_batch, feature_dim, feature_frames],
                    ));
                }
                Ok(decoder_latents(z, residual_latent).with_conditioning(features))
            }
            (Self::FrameEnergyFilm { .. }, None) => Err(Error::validation(
                "frame_energy_film VAE decode requires frame-energy conditioning",
            )),
            (Self::FrameEnergyBodyFilm { channels }, Some(features)) => {
                let [batch, _, frames] = z.dims();
                let [feature_batch, feature_dim, feature_frames] = features.dims();
                if feature_batch != batch || feature_dim != channels || feature_frames != frames {
                    return Err(Error::shape(
                        vec![batch, channels, frames],
                        vec![feature_batch, feature_dim, feature_frames],
                    ));
                }
                Ok(decoder_latents(z, residual_latent).with_conditioning(features))
            }
            (Self::FrameEnergyBodyFilm { .. }, None) => Err(Error::validation(
                "frame_energy_body_film VAE decode requires frame-energy conditioning",
            )),
        }
    }
}

fn decoder_latents(latent: Tensor<3>, residual_latent: Option<Tensor<3>>) -> DecoderInput {
    match residual_latent {
        Some(residual) => DecoderInput::residual_split(latent, residual),
        None => DecoderInput::latent_only(latent),
    }
}

/// Host-side frame-rate conditioning features.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeFrameConditioning {
    feature_dim: usize,
    frames: usize,
    values: Vec<f32>,
}

impl VaeFrameConditioning {
    /// Adopt channel-major `[feature_dim, frames]` values.
    pub fn new(feature_dim: usize, frames: usize, values: Vec<f32>) -> Result<Self> {
        if feature_dim == 0 {
            return Err(Error::validation(
                "frame conditioning needs at least one feature",
            ));
        }
        if frames == 0 {
            return Err(Error::validation(
                "frame conditioning needs at least one frame",
            ));
        }
        let expected = feature_dim
            .checked_mul(frames)
            .ok_or_else(|| Error::validation("frame conditioning shape overflows usize"))?;
        if values.len() != expected {
            return Err(Error::shape(vec![feature_dim, frames], vec![values.len()]));
        }
        if let Some(index) = values.iter().position(|value| !value.is_finite()) {
            return Err(Error::validation(format!(
                "frame conditioning contains a non-finite value at index {index}"
            )));
        }
        Ok(Self {
            feature_dim,
            frames,
            values,
        })
    }

    /// Build per-channel RMS energy over fixed-size audio frame groups.
    ///
    /// Input samples are interleaved `[frame0_ch0, frame0_ch1, ...]`. Output values
    /// are channel-major `[channel, latent_frame]`, matching the decoder's channel
    /// dimension for direct concatenation.
    pub fn frame_energy(
        channels: usize,
        samples: &[f32],
        samples_per_frame: usize,
    ) -> Result<Self> {
        if channels == 0 || samples_per_frame == 0 {
            return Err(Error::validation(
                "frame_energy conditioning needs positive channels and samples_per_frame",
            ));
        }
        if samples.is_empty() {
            return Err(Error::validation(
                "frame_energy conditioning needs at least one sample",
            ));
        }
        if !samples.len().is_multiple_of(channels) {
            return Err(Error::validation(format!(
                "frame_energy conditioning has {} interleaved sample(s), not a whole number \
                 of {channels}-channel frames",
                samples.len()
            )));
        }
        let audio_frames = samples.len() / channels;
        if !audio_frames.is_multiple_of(samples_per_frame) {
            return Err(Error::validation(format!(
                "frame_energy conditioning has {audio_frames} audio frame(s), not a multiple \
                 of {samples_per_frame}"
            )));
        }
        if let Some(index) = samples.iter().position(|sample| !sample.is_finite()) {
            return Err(Error::validation(format!(
                "frame_energy conditioning contains a non-finite sample at index {index}"
            )));
        }

        let frames = audio_frames / samples_per_frame;
        let mut values = Vec::with_capacity(channels * frames);
        for channel in 0..channels {
            for frame in 0..frames {
                let start = frame * samples_per_frame;
                let mut sum = 0.0f32;
                for offset in 0..samples_per_frame {
                    let sample = samples[(start + offset) * channels + channel];
                    sum += sample * sample;
                }
                values.push((sum / samples_per_frame as f32).sqrt());
            }
        }
        Self::new(channels, frames, values)
    }

    /// Feature width.
    pub fn feature_dim(&self) -> usize {
        self.feature_dim
    }

    /// Latent-frame count.
    pub fn frames(&self) -> usize {
        self.frames
    }

    /// Channel-major `[feature_dim, frames]` values.
    pub fn values(&self) -> &[f32] {
        &self.values
    }

    /// Upload as `[1, feature_dim, frames]`.
    pub fn to_tensor(&self, device: &Device) -> Tensor<3> {
        Tensor::from_data(
            TensorData::new(self.values.clone(), [1, self.feature_dim, self.frames]),
            device,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_energy_is_channel_major_rms() {
        let features =
            VaeFrameConditioning::frame_energy(2, &[3.0, 4.0, 3.0, 4.0, 8.0, 5.0, 8.0, 5.0], 2)
                .unwrap();

        assert_eq!(features.feature_dim(), 2);
        assert_eq!(features.frames(), 2);
        assert_eq!(features.values(), &[3.0, 8.0, 4.0, 5.0]);
    }

    #[test]
    fn frame_energy_rejects_unaligned_audio_frames() {
        let err = VaeFrameConditioning::frame_energy(1, &[0.0, 1.0, 2.0], 2).unwrap_err();
        assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    }

    #[test]
    fn conditioning_requires_matching_tensor_shape() {
        let device = crate::cpu_device();
        let z = Tensor::<3>::zeros([1, 2, 4], &device);
        let features = Tensor::<3>::zeros([1, 1, 4], &device);

        let joined = VaeConditioningConfig::frame_energy(1)
            .decoder_input(z, None, Some(features))
            .unwrap();

        assert_eq!(joined.latent().dims(), [1, 3, 4]);
    }
}

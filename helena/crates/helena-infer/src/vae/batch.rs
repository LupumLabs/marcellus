use burn::tensor::{Tensor as BurnTensor, TensorData};
use helena::{Continuous, Error, Latent, Pcm, Result};
use helena_model::{VaeConditioningConfig, VaeFrameConditioning};

use super::{VaeCodec, tensor_vec};
use crate::acceptance::GeneratedDecodeConditioning;

/// One VAE decode input at the host-side codec boundary.
#[derive(Clone, Copy, Debug)]
pub struct VaeDecodeInput<'a> {
    latent: &'a Latent<Continuous>,
    frame_conditioning: Option<&'a VaeFrameConditioning>,
}

impl<'a> VaeDecodeInput<'a> {
    /// Decode a latent without decoder-side conditioning.
    pub const fn latent_only(latent: &'a Latent<Continuous>) -> Self {
        Self {
            latent,
            frame_conditioning: None,
        }
    }

    /// Decode a latent with explicit frame-rate conditioning features.
    pub const fn frame_conditioned(
        latent: &'a Latent<Continuous>,
        conditioning: &'a VaeFrameConditioning,
    ) -> Self {
        Self {
            latent,
            frame_conditioning: Some(conditioning),
        }
    }

    fn latent(self) -> &'a Latent<Continuous> {
        self.latent
    }

    fn frame_conditioning(self) -> Option<&'a VaeFrameConditioning> {
        self.frame_conditioning
    }
}

pub(super) struct UploadedDecodeBatch {
    pub(super) z: BurnTensor<3>,
    pub(super) conditioning: Option<BurnTensor<3>>,
    pub(super) batch_size: usize,
}

impl VaeCodec {
    pub(super) fn upload_decode_batch(
        &self,
        inputs: &[VaeDecodeInput<'_>],
    ) -> Result<Option<UploadedDecodeBatch>> {
        let Some(first) = inputs.first().copied() else {
            return Ok(None);
        };
        let first_seq = self.validated_frame_seq(first.latent())?;
        let (frames, latent_dim) = (first_seq.frames(), first_seq.dim());
        let batch_size = inputs.len();
        let input_len = batch_size
            .checked_mul(latent_dim)
            .and_then(|value| value.checked_mul(frames))
            .ok_or_else(|| Error::validation("VAE batched decode input size overflows usize"))?;
        let mut channel_major = Vec::with_capacity(input_len);
        let first_conditioning = first.frame_conditioning();
        let feature_shape = first_conditioning.map(|conditioning| {
            (
                conditioning.feature_dim(),
                conditioning.frames(),
                conditioning.values().len(),
            )
        });
        let conditioning_len = feature_shape
            .map(|(_, _, len)| {
                batch_size.checked_mul(len).ok_or_else(|| {
                    Error::validation("VAE batched conditioning input size overflows usize")
                })
            })
            .transpose()?;
        let mut conditioning_values = conditioning_len.map(Vec::with_capacity);
        for input in inputs {
            let seq = self.validated_frame_seq(input.latent())?;
            if seq.frames() != frames || seq.dim() != latent_dim {
                return Err(Error::shape(
                    vec![frames, latent_dim],
                    vec![seq.frames(), seq.dim()],
                ));
            }
            match (feature_shape, input.frame_conditioning()) {
                (None, None) => {}
                (None, Some(_)) | (Some(_), None) => {
                    return Err(Error::validation(
                        "VAE batched decode cannot mix latent-only and frame-conditioned inputs",
                    ));
                }
                (Some((feature_dim, feature_frames, _)), Some(conditioning)) => {
                    if conditioning.feature_dim() != feature_dim
                        || conditioning.frames() != feature_frames
                        || feature_frames != frames
                    {
                        return Err(Error::shape(
                            vec![feature_dim, frames],
                            vec![conditioning.feature_dim(), conditioning.frames()],
                        ));
                    }
                    conditioning_values
                        .as_mut()
                        .expect("feature_shape is some")
                        .extend_from_slice(conditioning.values());
                }
            }
            for dim in 0..latent_dim {
                for frame in 0..frames {
                    channel_major.push(seq.frame(frame)[dim]);
                }
            }
        }

        let z = BurnTensor::<3>::from_data(
            TensorData::new(channel_major, [batch_size, latent_dim, frames]),
            &self.device,
        );
        let conditioning = match (feature_shape, conditioning_values) {
            (None, None) => None,
            (Some((feature_dim, feature_frames, _)), Some(values)) => {
                Some(BurnTensor::<3>::from_data(
                    TensorData::new(values, [batch_size, feature_dim, feature_frames]),
                    &self.device,
                ))
            }
            _ => unreachable!("conditioning presence is derived from feature_shape"),
        };
        Ok(Some(UploadedDecodeBatch {
            z,
            conditioning,
            batch_size,
        }))
    }

    pub(super) fn pcm_batch_from_channel_major(
        &self,
        decoded: BurnTensor<3>,
        expected_batch: usize,
        label: &str,
    ) -> Result<Vec<Pcm>> {
        let [observed_batch, channels, samples] = decoded.dims();
        let expected_channels = self.layout.channels();
        if observed_batch != expected_batch || channels != expected_channels {
            return Err(Error::validation(format!(
                "VAE decoder emitted shape [{observed_batch}, {channels}, {samples}], expected \
                 [{expected_batch}, {expected_channels}, samples] for {label}"
            )));
        }

        let channel_major = tensor_vec(decoded, label)?;
        let waveform_len = channels
            .checked_mul(samples)
            .ok_or_else(|| Error::validation("decoded VAE waveform shape overflows usize"))?;
        let expected_len = expected_batch
            .checked_mul(waveform_len)
            .ok_or_else(|| Error::validation("decoded VAE batch shape overflows usize"))?;
        if channel_major.len() != expected_len {
            return Err(Error::validation(format!(
                "VAE decoder emitted {} value(s) for {label}, expected {expected_len}",
                channel_major.len()
            )));
        }

        let mut waveforms = Vec::with_capacity(expected_batch);
        for batch in 0..expected_batch {
            let start = batch * waveform_len;
            let end = start + waveform_len;
            waveforms.push(self.pcm_from_channel_major(&channel_major[start..end], samples)?);
        }
        Ok(waveforms)
    }

    /// Decode same-shaped inputs to interleaved PCM.
    pub fn decode_conditioned_batch(&self, inputs: &[VaeDecodeInput<'_>]) -> Result<Vec<Pcm>> {
        let Some(UploadedDecodeBatch {
            z,
            conditioning,
            batch_size,
        }) = self.upload_decode_batch(inputs)?
        else {
            return Ok(Vec::new());
        };
        self.pcm_batch_from_channel_major(
            self.vae.decode_conditioned(z, conditioning)?,
            batch_size,
            "decoded VAE waveform",
        )
    }

    pub(super) fn generated_frame_conditioning(
        &self,
        latent: &Latent<Continuous>,
        conditioning: GeneratedDecodeConditioning,
    ) -> Result<Option<VaeFrameConditioning>> {
        let frames = self.validated_frame_seq(latent)?.frames();
        match (self.vae.conditioning(), conditioning) {
            (VaeConditioningConfig::Disabled, GeneratedDecodeConditioning::LatentOnly) => Ok(None),
            (
                VaeConditioningConfig::Disabled,
                GeneratedDecodeConditioning::FrameEnergyConstant(_),
            ) => Err(Error::validation(
                "unconditioned VAE generated decode does not accept frame-energy conditioning",
            )),
            (
                VaeConditioningConfig::FrameEnergy { .. }
                | VaeConditioningConfig::FrameEnergyFilm { .. }
                | VaeConditioningConfig::FrameEnergyBodyFilm { .. },
                GeneratedDecodeConditioning::LatentOnly,
            ) => Err(Error::validation(
                "frame_energy VAE generated decode requires generated frame-energy conditioning",
            )),
            (
                VaeConditioningConfig::FrameEnergy { channels }
                | VaeConditioningConfig::FrameEnergyFilm { channels }
                | VaeConditioningConfig::FrameEnergyBodyFilm { channels },
                GeneratedDecodeConditioning::FrameEnergyConstant(generated),
            ) => {
                let feature_dim = generated.channels();
                if feature_dim != channels {
                    return Err(Error::shape(
                        vec![channels, frames],
                        vec![feature_dim, frames],
                    ));
                }
                let len = channels.checked_mul(frames).ok_or_else(|| {
                    Error::validation("generated frame_energy conditioning shape overflows usize")
                })?;
                VaeFrameConditioning::new(channels, frames, vec![generated.value(); len]).map(Some)
            }
        }
    }
}

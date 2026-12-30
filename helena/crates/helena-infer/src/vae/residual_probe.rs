use std::num::{NonZeroU32, NonZeroUsize};
use std::path::Path;

use burn::tensor::{Tensor as BurnTensor, TensorData};
use helena::{
    AudioDecoder, ChannelLayout, Clocked, Continuous, Error, Latent, Pcm, RecipeFingerprint,
    Result, SampleRate, TimeBase,
};
use helena_model::{CausalResidualDecoder, ResidualProbeCheckpointMeta, load_residual_probe};

use super::{VaeInferenceRuntime, tensor_vec};

/// Host-side attribution for an independently owned residual probe.
#[derive(Clone, Debug)]
pub struct ResidualProbeDecodeAttribution {
    residual: Pcm,
    bias_only: Pcm,
    weight_conditioned_effect: Pcm,
}

impl ResidualProbeDecodeAttribution {
    /// Full bounded residual waveform.
    pub const fn residual(&self) -> &Pcm {
        &self.residual
    }

    /// Residual emitted by the probe's final projection bias alone.
    pub const fn bias_only(&self) -> &Pcm {
        &self.bias_only
    }

    /// Exact post-activation change introduced by the latent-conditioned body.
    pub const fn weight_conditioned_effect(&self) -> &Pcm {
        &self.weight_conditioned_effect
    }
}

/// Inference adapter for one trained residual-probe checkpoint.
pub struct ResidualProbeCodec {
    decoder: CausalResidualDecoder,
    device: burn::tensor::Device,
    time_base: TimeBase,
    rate: SampleRate,
    layout: ChannelLayout,
    latent_dim: usize,
}

impl ResidualProbeCodec {
    /// Bind a validated checkpoint and decoder to its source VAE clock.
    pub fn new(
        meta: &ResidualProbeCheckpointMeta,
        decoder: CausalResidualDecoder,
        device: burn::tensor::Device,
    ) -> Result<Self> {
        ResidualProbeCheckpointMeta::validate_composition(&meta.config, &meta.source_vae)?;
        super::runtime::require_inference_device(&device)?;
        if decoder.config() != &meta.config {
            return Err(Error::Checkpoint(
                "residual probe decoder config does not match its checkpoint metadata".to_owned(),
            ));
        }
        helena_model::weights::validate_weight_capacity(&decoder)?;
        helena_model::validate_module_placement(&decoder, &device, burn::tensor::DType::F32)?;
        let rate = SampleRate::try_from(meta.source_vae.config.synth.sample_rate)?;
        let layout = ChannelLayout::from_channels(meta.config.channels)?;
        let stride = u32::try_from(meta.source_vae.config.encoder.total_stride())
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or_else(|| Error::validation("residual probe source stride does not fit u32"))?;
        Ok(Self {
            decoder,
            device,
            time_base: TimeBase::new(rate, stride),
            rate,
            layout,
            latent_dim: meta.config.latent_dim,
        })
    }

    fn validate_latent<'a>(&self, latent: &'a Latent<Continuous>) -> Result<&'a helena::FrameSeq> {
        if latent.time_base() != self.time_base {
            return Err(Error::ClockMismatch {
                left: latent.time_base(),
                right: self.time_base,
            });
        }
        let seq = latent.repr();
        if seq.frames() == 0 {
            return Err(Error::validation(
                "residual probe decode needs at least one latent frame",
            ));
        }
        if seq.dim() != self.latent_dim {
            return Err(Error::shape(
                vec![seq.frames(), self.latent_dim],
                vec![seq.frames(), seq.dim()],
            ));
        }
        Ok(seq)
    }

    fn upload_batch_range(
        &self,
        latents: &[Latent<Continuous>],
        start: usize,
        len: usize,
    ) -> Result<BurnTensor<3>> {
        let first = latents
            .first()
            .ok_or_else(|| Error::validation("residual probe decode batch must not be empty"))?;
        let first = self.validate_latent(first)?;
        let frames = first.frames();
        if start.checked_add(len).is_none_or(|end| end > frames) || len == 0 {
            return Err(Error::validation(
                "residual probe latent block is empty or out of range",
            ));
        }
        let values_len = latents
            .len()
            .checked_mul(self.latent_dim)
            .and_then(|value| value.checked_mul(len))
            .ok_or_else(|| Error::validation("residual probe decode batch size overflows usize"))?;
        let mut channel_major = Vec::with_capacity(values_len);
        for latent in latents {
            let seq = self.validate_latent(latent)?;
            if seq.frames() != frames {
                return Err(Error::shape(
                    vec![frames, self.latent_dim],
                    vec![seq.frames(), seq.dim()],
                ));
            }
            for dim in 0..self.latent_dim {
                for frame in start..start + len {
                    channel_major.push(seq.frame(frame)[dim]);
                }
            }
        }
        Ok(BurnTensor::<3>::from_data(
            TensorData::new(channel_major, [latents.len(), self.latent_dim, len]),
            &self.device,
        ))
    }

    fn pcm_batch(
        &self,
        decoded: BurnTensor<3>,
        expected_batch: usize,
        label: &str,
    ) -> Result<Vec<Pcm>> {
        let [batch, channels, samples] = decoded.dims();
        if batch != expected_batch || channels != self.layout.channels() {
            return Err(Error::validation(format!(
                "residual probe emitted shape [{batch}, {channels}, {samples}], expected [{expected_batch}, {}, samples] for {label}",
                self.layout.channels()
            )));
        }
        let values = tensor_vec(decoded, label)?;
        let per_item = channels
            .checked_mul(samples)
            .ok_or_else(|| Error::validation("residual probe output shape overflows usize"))?;
        let mut out = Vec::with_capacity(batch);
        for item in 0..batch {
            let item_values = &values[item * per_item..(item + 1) * per_item];
            let mut interleaved = Vec::with_capacity(per_item);
            for frame in 0..samples {
                for channel in 0..channels {
                    interleaved.push(item_values[channel * samples + frame]);
                }
            }
            out.push(Pcm::new(self.rate, self.layout, interleaved)?);
        }
        Ok(out)
    }

    /// Decode a non-empty equal-shaped latent batch.
    pub fn decode_batch(&self, latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>> {
        let frames = self
            .validate_latent(
                latents
                    .first()
                    .ok_or_else(|| Error::validation("residual probe decode batch is empty"))?,
            )?
            .frames();
        let uploaded = self.upload_batch_range(latents, 0, frames)?;
        self.pcm_batch(self.decoder.forward(uploaded)?, latents.len(), "residual")
    }

    /// Decode and attribute a non-empty equal-shaped latent batch.
    pub fn decode_attribution_batch(
        &self,
        latents: &[Latent<Continuous>],
    ) -> Result<Vec<ResidualProbeDecodeAttribution>> {
        let frames = self
            .validate_latent(
                latents
                    .first()
                    .ok_or_else(|| Error::validation("residual probe decode batch is empty"))?,
            )?
            .frames();
        let uploaded = self.upload_batch_range(latents, 0, frames)?;
        let (residual, bias_only, effect) = self.decoder.forward_attributed(uploaded)?.into_parts();
        let residual = self.pcm_batch(residual, latents.len(), "attributed residual")?;
        let bias_only = self.pcm_batch(bias_only, latents.len(), "bias-only residual")?;
        let effect = self.pcm_batch(effect, latents.len(), "weight-conditioned effect")?;
        Ok(residual
            .into_iter()
            .zip(bias_only)
            .zip(effect)
            .map(|((residual, bias_only), weight_conditioned_effect)| {
                ResidualProbeDecodeAttribution {
                    residual,
                    bias_only,
                    weight_conditioned_effect,
                }
            })
            .collect())
    }

    /// Decode equal-shaped latents through one persistent cache per batch item.
    pub fn decode_streaming_batch(
        &self,
        latents: &[Latent<Continuous>],
        block_frames: NonZeroUsize,
    ) -> Result<Vec<Pcm>> {
        let frames = self
            .validate_latent(
                latents
                    .first()
                    .ok_or_else(|| Error::validation("residual probe stream batch is empty"))?,
            )?
            .frames();
        let mut cache = self.decoder.empty_cache(latents.len(), &self.device);
        let mut pieces = Vec::new();
        let mut start = 0;
        while start < frames {
            let len = block_frames.get().min(frames - start);
            let block = self.upload_batch_range(latents, start, len)?;
            pieces.push(self.decoder.forward_streaming(&mut cache, block)?);
            start += len;
        }
        let decoded = BurnTensor::cat(pieces, 2);
        self.pcm_batch(decoded, latents.len(), "streamed residual")
    }
}

impl Clocked for ResidualProbeCodec {
    fn time_base(&self) -> TimeBase {
        self.time_base
    }
}

impl AudioDecoder<Continuous> for ResidualProbeCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        self.decode_batch(std::slice::from_ref(latent))?
            .pop()
            .ok_or_else(|| Error::validation("residual probe single decode returned no waveform"))
    }
}

/// Reload a trained residual probe after authenticating its source checkpoint.
pub fn load_trained_residual_probe_codec_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    source_checkpoint_dir: impl AsRef<Path>,
    runtime: VaeInferenceRuntime,
) -> Result<(ResidualProbeCheckpointMeta, ResidualProbeCodec)> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let source_checkpoint_dir = source_checkpoint_dir.as_ref();
    let preflight = ResidualProbeCheckpointMeta::load_from_dir(checkpoint_dir)?;
    preflight.provenance.verify_recipe(expected_recipe)?;
    preflight.verify_source_checkpoint(source_checkpoint_dir)?;
    let device = runtime.device()?;
    let (meta, decoder) = load_residual_probe(checkpoint_dir, expected_recipe, &device)?;
    let codec = ResidualProbeCodec::new(&meta, decoder, device)?;
    Ok((meta, codec))
}

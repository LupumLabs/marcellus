//! Trained causal-VAE checkpoint reload and the host-side codec boundary.
//!
//! [`VaeCodec`] wraps a trained [`Vae`] as the workspace codec seams: it is
//! [`Clocked`] (its [`TimeBase`] is the encoder's total stride over the synth
//! sample rate), an [`AudioEncoder<Continuous>`] and [`AudioDecoder<Continuous>`]
//! (the offline directions), and a
//! [`StreamingDecoder<Continuous>`](helena::StreamingDecoder) (the block-wise
//! streaming path). `VaeCodec` implementing the codec seam is the
//! refoundation's proof that the *Surface* and *Prior* postures collapse onto
//! one vocabulary (PRD §9.3).
//!
//! Training and inference share WGPU registration through [`helena_model::wgpu_device`].

use std::sync::Arc;

use burn::tensor::{DType, Device, Tensor as BurnTensor, TensorData};
use helena::{
    AudioDecoder, AudioEncoder, ChannelLayout, Clocked, Continuous, Error, FrameSeq, Frames,
    Latent, Pcm, Result, SampleRate, TimeBase,
};
use helena_model::{Posterior, Vae};

use crate::acceptance::{BatchedAudioCodec, EncoderKlSampler, GeneratedDecodeConditioning};

mod attributed_decode;
mod attribution;
mod batch;
mod haar_adapter;
mod haar_detail;
mod haar_macro_attention;
mod haar_macro_prior;
mod residual_probe;
mod runtime;
mod streaming;

pub use attribution::{
    VaeBoundedLatentSkipAttribution, VaeBoundedLatentSkipCounterfactual, VaeBoundedLatentSkipGain,
    VaeBoundedLatentSkipProjectionDecomposition, VaeCarrierProjectionAttribution,
    VaeDecodeAttribution, VaeDecoderBodyFilmAttribution, VaeDecoderBodyFilmModulationStats,
    VaeDecoderInputFilmAttribution, VaeDecoderInputFilmModulationStats,
    VaeEnergyEnvelopeChannelStats, VaeEnergyEnvelopeStats, VaeFilmValueStats,
    VaeLatentSkipAttribution,
};
pub use batch::VaeDecodeInput;
pub use haar_adapter::{
    HaarDetailAdapterEvaluation, HaarDetailAdapterEvaluator, HaarDetailBandCodePair,
    HaarDetailCodePair, load_trained_haar_detail_adapter_evaluator_with_runtime,
};
pub use haar_detail::{
    HaarDetailDonorArrayEvaluation, HaarDetailDonorArrayIntervention,
    HaarDetailDonorArrayInterventionSpec, HaarDetailDonorArraySpec, HaarDetailDonorArrayVariation,
    HaarDetailDonorEvaluation, HaarDetailDonorPair, HaarDetailDonorVariation, HaarDetailProbeCodec,
    HaarDetailProbeEvaluation, load_trained_haar_detail_probe_codec_with_runtime,
};
pub use haar_macro_attention::{
    HaarMacroAttentionCodec, HaarMacroAttentionEvaluation,
    load_trained_haar_macro_attention_codec_with_runtime,
};
pub use haar_macro_prior::{
    HaarMacroPriorCodec, HaarMacroPriorEvaluation, HaarMacroPriorPhysicalEnergyToken,
    HaarMacroPriorPhysicalEvaluation, HaarMacroPriorPhysicalSample, HaarMacroPriorRolloutTokens,
    HaarMacroPriorSample, HaarMacroPriorTokenDiagnostics,
    load_trained_haar_macro_prior_codec_with_runtime,
};
pub use residual_probe::{
    ResidualProbeCodec, ResidualProbeDecodeAttribution,
    load_trained_residual_probe_codec_with_runtime,
};
pub use runtime::{
    VaeInferenceBackend, VaeInferenceRuntime, load_trained_vae_codec,
    load_trained_vae_codec_with_runtime,
    load_trained_vae_codec_with_runtime_and_weights_fingerprint, validate_vae_inference_backend,
};
pub use streaming::{VaePushRefusal, VaeStreamSession};

#[cfg(test)]
pub(crate) use streaming::StreamFault;

#[cfg(test)]
use helena::RecipeFingerprint;

/// Codec adapter around a trained causal continuous-latent VAE.
///
/// The public latent boundary is a continuous [`Latent<Continuous>`] whose
/// payload is a `[frames, latent_dim]` [`FrameSeq`] on the codec's [`TimeBase`].
/// Internally the VAE decodes a single batch shaped `[1, latent_dim, frames]`
/// (channel-major) and returns interleaved PCM.
pub struct VaeCodec {
    // Shared so a streaming session can own a cheap handle to the decoder
    // without borrowing the codec (the `helena::StreamSession` associated type cannot
    // capture `open`'s `&self` lifetime) and without cloning tensor weights.
    vae: Arc<Vae>,
    device: Device,
    time_base: TimeBase,
    rate: SampleRate,
    layout: ChannelLayout,
    latent_dim: usize,
    encoder_stride: usize,
    hop: usize,
    block_frames: Frames,
    bounded_latent_skip_gain: Option<VaeBoundedLatentSkipGain>,
}

impl VaeCodec {
    /// Wrap a trained VAE on `device`, with a streaming block of one latent
    /// frame.
    pub fn new(vae: Vae, device: Device) -> Result<Self> {
        Self::with_block(vae, device, Frames(1))
    }

    /// Wrap a trained VAE on `device`, fixing the streaming block size.
    ///
    /// `block_frames` is the number of latent frames a
    /// [`helena::StreamSession::push`] consumes. Returns [`Error::Validation`] on a zero
    /// block. The decoder's causal stack block modulus is `1` (every stage
    /// upsamples), so any positive block streams correctly.
    pub fn with_block(vae: Vae, device: Device, block_frames: Frames) -> Result<Self> {
        if block_frames.get() == 0 {
            return Err(Error::validation("VAE stream block must be nonzero"));
        }
        runtime::require_inference_device(&device)?;
        helena_model::validate_module_placement(vae.encoder(), &device, DType::F32)?;
        helena_model::validate_module_placement(vae.decoder(), &device, DType::F32)?;
        let synth_device = vae.synth().device();
        if synth_device != device || synth_device.is_autodiff() || vae.synth().dtype() != DType::F32
        {
            return Err(Error::validation(
                "VAE noise table must match the inference device and dtype",
            ));
        }
        let layout = ChannelLayout::from_channels(vae.synth().channels())?;
        let rate = SampleRate::try_from(vae.synth().sample_rate())?;
        let stride = u32::try_from(vae.encoder().total_stride()).map_err(|_| {
            Error::validation(format!(
                "VAE encoder total stride {} does not fit a TimeBase stride",
                vae.encoder().total_stride()
            ))
        })?;
        let stride = std::num::NonZeroU32::new(stride)
            .ok_or_else(|| Error::validation("VAE encoder total stride must be nonzero"))?;
        let bounded_latent_skip_gain = vae
            .decoder()
            .bounded_latent_skip_gain()?
            .map(VaeBoundedLatentSkipGain::from);
        Ok(Self {
            time_base: TimeBase::new(rate, stride),
            rate,
            layout,
            latent_dim: vae.encoder().latent_dim(),
            encoder_stride: vae.encoder().total_stride(),
            hop: vae.synth().hop(),
            block_frames,
            bounded_latent_skip_gain,
            vae: Arc::new(vae),
            device,
        })
    }

    /// Borrow the wrapped VAE.
    pub fn vae(&self) -> &Vae {
        &self.vae
    }

    /// Consume into the wrapped VAE, if this is the last handle to it.
    ///
    /// Returns the shared [`Arc`] unchanged when an open streaming session (or
    /// another clone) still holds a handle, so a decoder in use is never torn out
    /// from under a live stream.
    pub fn into_vae(self) -> std::result::Result<Vae, Arc<Vae>> {
        Arc::try_unwrap(self.vae)
    }

    /// Latent width this codec accepts at its host-side boundary.
    pub fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Channel layout of the decoded waveform.
    pub fn layout(&self) -> ChannelLayout {
        self.layout
    }

    fn encode_posterior(&self, pcm: &Pcm) -> Result<Posterior> {
        let (frames, channels) = self.validate_encode_pcm(pcm)?;
        let channel_major = channel_major_samples(pcm, frames, channels);
        let input = BurnTensor::<3>::from_data(
            TensorData::new(channel_major, [1, channels, frames]),
            &self.device,
        );
        self.vae.encode(input)
    }

    fn validate_encode_pcm(&self, pcm: &Pcm) -> Result<(usize, usize)> {
        if pcm.rate() != self.rate {
            return Err(Error::validation(format!(
                "pcm rate {} does not match VAE rate {}",
                pcm.rate(),
                self.rate
            )));
        }
        if pcm.layout() != self.layout {
            return Err(Error::validation(format!(
                "pcm layout {} does not match VAE layout {}",
                pcm.layout(),
                self.layout
            )));
        }
        let frames = pcm.frames();
        if frames == 0 {
            return Err(Error::validation("VAE encode needs at least one frame"));
        }
        if !frames.is_multiple_of(self.encoder_stride) {
            return Err(Error::validation(format!(
                "pcm frame count {frames} must be a multiple of the VAE encoder \
                 stride {} for an exact decode length",
                self.encoder_stride
            )));
        }
        // Finiteness is the `Pcm` invariant, so it needs no re-scan here.
        Ok((frames, self.layout.channels()))
    }

    /// Validate the latent's clock and width against this codec.
    fn validated_frame_seq<'a>(&self, latent: &'a Latent<Continuous>) -> Result<&'a FrameSeq> {
        if latent.time_base() != self.time_base {
            return Err(Error::ClockMismatch {
                left: latent.time_base(),
                right: self.time_base,
            });
        }
        let seq = latent.repr();
        if seq.frames() == 0 {
            return Err(Error::validation(
                "VAE decode needs at least one latent frame",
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

    fn pcm_from_channel_major(&self, channel_major: &[f32], samples: usize) -> Result<Pcm> {
        let channels = self.layout.channels();
        let mut interleaved = Vec::with_capacity(channel_major.len());
        for frame in 0..samples {
            for channel in 0..channels {
                interleaved.push(channel_major[channel * samples + frame]);
            }
        }
        // `Pcm::new` re-proves finiteness; a non-finite decoded sample is a
        // genuine model/backend failure, so it fails closed rather than silently
        // clamping.
        Pcm::new(self.rate, self.layout, interleaved)
    }

    /// Decode a whole latent payload to interleaved PCM: the shared core of the
    /// offline [`decode`](AudioDecoder::decode) and the streaming session's
    /// recompute fallback.
    fn decode_seq(&self, seq: &FrameSeq) -> Result<Pcm> {
        let z = upload_frame_seq(seq, &self.device);
        interleave_pcm(self.vae.decode(z)?, self.rate, self.layout)
    }
}

impl Clocked for VaeCodec {
    fn time_base(&self) -> TimeBase {
        self.time_base
    }
}

impl AudioEncoder<Continuous> for VaeCodec {
    fn encode(&self, pcm: &Pcm) -> Result<Latent<Continuous>> {
        let mean = self.encode_posterior(pcm)?.mean;
        let [batch, latent_dim, latent_frames] = mean.dims();
        if batch != 1 || latent_dim != self.latent_dim {
            return Err(Error::validation(format!(
                "VAE encoder emitted shape [{batch}, {latent_dim}, {latent_frames}], expected \
                 [1, {}, frames]",
                self.latent_dim
            )));
        }
        let channel_major = tensor_vec(mean, "encoded VAE latent")?;
        let mut frame_major = Vec::with_capacity(channel_major.len());
        for frame in 0..latent_frames {
            for dim in 0..latent_dim {
                frame_major.push(channel_major[dim * latent_frames + frame]);
            }
        }
        // `FrameSeq::new` re-proves finiteness and the [frames, dim] shape.
        let seq = FrameSeq::new(latent_frames, latent_dim, frame_major)?;
        Ok(Latent::new(seq, self.time_base))
    }
}

impl AudioDecoder<Continuous> for VaeCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        let seq = self.validated_frame_seq(latent)?;
        self.decode_seq(seq)
    }
}

impl BatchedAudioCodec for VaeCodec {
    fn decode_batch(&self, latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>> {
        let inputs = latents
            .iter()
            .map(VaeDecodeInput::latent_only)
            .collect::<Vec<_>>();
        self.decode_conditioned_batch(&inputs)
    }

    fn decode_generated_batch(
        &self,
        latents: &[Latent<Continuous>],
        conditioning: GeneratedDecodeConditioning,
    ) -> Result<Vec<Pcm>> {
        let features = latents
            .iter()
            .map(|latent| self.generated_frame_conditioning(latent, conditioning))
            .collect::<Result<Vec<_>>>()?;
        let inputs = latents
            .iter()
            .zip(&features)
            .map(|(latent, features)| match features {
                Some(features) => VaeDecodeInput::frame_conditioned(latent, features),
                None => VaeDecodeInput::latent_only(latent),
            })
            .collect::<Vec<_>>();
        self.decode_conditioned_batch(&inputs)
    }
}

impl EncoderKlSampler for VaeCodec {
    fn mean_kl_by_latent_dim(&self, pcm: &Pcm) -> Result<Vec<f64>> {
        let posterior = self.encode_posterior(pcm)?;
        let [batch, latent_dim, _] = posterior.mean.dims();
        if batch != 1 || latent_dim != self.latent_dim {
            return Err(Error::validation(format!(
                "VAE encoder emitted KL shape with batch {batch}, latent_dim {latent_dim}; \
                 expected [1, {}]",
                self.latent_dim
            )));
        }

        let kl = tensor_vec(posterior.kl_divergence()?, "encoded VAE posterior KL")?;
        if kl.len() != self.latent_dim {
            return Err(Error::validation(format!(
                "VAE posterior KL has {} value(s), expected latent_dim {}",
                kl.len(),
                self.latent_dim
            )));
        }
        let mut out = Vec::with_capacity(kl.len());
        for (dim, value) in kl.into_iter().enumerate() {
            if !value.is_finite() || value < 0.0 {
                return Err(Error::validation(format!(
                    "VAE posterior KL dimension {dim} must be finite and non-negative"
                )));
            }
            out.push(value as f64);
        }
        Ok(out)
    }
}

fn tensor_vec<const D: usize>(tensor: BurnTensor<D>, label: &str) -> Result<Vec<f32>> {
    let data = tensor
        .try_into_data()
        .map_err(|err| Error::validation(format!("failed to collect {label}: {err}")))?;
    data.try_into_vec::<f32>().map_err(|err| {
        Error::validation(format!(
            "expected an f32 tensor while collecting {label}: {err}"
        ))
    })
}

/// Upload a `[frames, dim]` payload as a channel-major `[1, dim, frames]`
/// decode tensor - the shared boundary crossing of the offline decode, the
/// incremental stream, and the recompute fallback.
pub(super) fn upload_frame_seq(seq: &FrameSeq, device: &Device) -> BurnTensor<3> {
    let (frames, dim) = (seq.frames(), seq.dim());
    let mut channel_major = vec![0.0f32; frames * dim];
    for frame in 0..frames {
        for (d, value) in seq.frame(frame).iter().enumerate() {
            channel_major[d * frames + frame] = *value;
        }
    }
    BurnTensor::<3>::from_data(TensorData::new(channel_major, [1, dim, frames]), device)
}

/// Collect a `[1, channels, samples]` device waveform into interleaved [`Pcm`].
///
/// `Pcm::new` re-proves finiteness; a non-finite decoded sample is a genuine
/// model/backend failure, so it fails closed rather than silently clamping.
pub(super) fn interleave_pcm(
    decoded: BurnTensor<3>,
    rate: SampleRate,
    layout: ChannelLayout,
) -> Result<Pcm> {
    let [batch, channels, samples] = decoded.dims();
    let expected_channels = layout.channels();
    if batch != 1 || channels != expected_channels {
        return Err(Error::validation(format!(
            "VAE decoder emitted shape [{batch}, {channels}, {samples}], expected \
             [1, {expected_channels}, samples]"
        )));
    }
    let channel_major = tensor_vec(decoded, "decoded VAE waveform")?;
    let mut interleaved = Vec::with_capacity(channel_major.len());
    for frame in 0..samples {
        for channel in 0..channels {
            interleaved.push(channel_major[channel * samples + frame]);
        }
    }
    Pcm::new(rate, layout, interleaved)
}

fn channel_major_samples(pcm: &Pcm, frames: usize, channels: usize) -> Vec<f32> {
    let mut channel_major = Vec::with_capacity(pcm.samples().len());
    for channel in 0..channels {
        for frame in 0..frames {
            channel_major.push(pcm.samples()[frame * channels + channel]);
        }
    }
    channel_major
}

#[cfg(test)]
mod tests;

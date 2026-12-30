use std::sync::Arc;

use burn::tensor::Tensor as BurnTensor;
use helena::{
    ChannelLayout, Continuous, Error, FrameSeq, Frames, LatentBlock, Pcm, PcmBlock, PushOutcome,
    Result, SampleRate, StreamSession, StreamSpec, StreamingDecoder,
};
use helena_model::{DecoderCache, Vae};

use super::{VaeCodec, interleave_pcm, upload_frame_seq};

impl VaeCodec {
    /// The existing cached-strategy gate, shared with checked control admission.
    /// Frame conditioning remains a separate operation-level preflight check.
    pub(crate) fn incremental_streaming_refusal(&self) -> Option<&'static str> {
        let decoder = self.vae.decoder();
        if !decoder.fine_detail().is_disabled() {
            Some("fine detail")
        } else if !decoder.energy_envelope().is_disabled() {
            Some("energy envelopes")
        } else if decoder.noise_band_gain() >= 1.0 {
            None
        } else {
            Some("non-unit noise-band gain")
        }
    }
}

impl StreamingDecoder<Continuous> for VaeCodec {
    type Session = VaeStreamSession;

    fn spec(&self) -> StreamSpec {
        // Preserve the published lookahead of one latent frame. The synth
        // retains one amplitude frame, potentially shorter after upsampling.
        StreamSpec::new(self.block_frames, Frames(1), self.time_base)
            .expect("constructor guarantees a nonzero block")
    }

    fn open(&self) -> Self::Session {
        // Raw synth rendering omits auxiliary strata and gain attenuation.
        // Gain is validated into [0, 1]; >= 1 mirrors the model's identity branch.
        let decoder = self.vae.decoder();
        let state = if self.incremental_streaming_refusal().is_none() {
            SessionState::Incremental(Box::new(IncrementalState {
                cache: decoder.empty_cache(1, &self.device),
                held: None,
                rendered_amp_frames: 0,
            }))
        } else {
            SessionState::Recompute {
                values: Vec::new(),
                accumulated_frames: 0,
                emitted_samples: 0,
            }
        };
        // Sessions outlive the codec while sharing its immutable weights.
        VaeStreamSession {
            vae: Arc::clone(&self.vae),
            device: self.device.clone(),
            rate: self.rate,
            layout: self.layout,
            latent_dim: self.latent_dim,
            hop: self.hop,
            block_frames: self.block_frames,
            state,
            #[cfg(test)]
            fault: None,
        }
    }
}

/// A VAE push rejected before decoder state changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum VaePushRefusal {
    /// The stream accepts exactly its configured block size.
    #[error("VAE stream push carried {} latent frame(s), expected {}", .actual.get(), .expected.get())]
    BlockFrames {
        /// Configured latent frames per push.
        expected: Frames,
        /// Supplied latent frames.
        actual: Frames,
    },
    /// Each frame must match the model's latent width.
    #[error("VAE stream latent width {actual}, expected {expected} ({frames} frames)")]
    LatentWidth {
        /// Supplied frame count, retained for shape diagnostics.
        frames: usize,
        /// Model latent width.
        expected: usize,
        /// Supplied latent width.
        actual: usize,
    },
    /// This session has no frame-conditioning input capability.
    #[error("streaming decode for frame-conditioned VAE checkpoints is not implemented")]
    FrameConditioning,
}

impl From<VaePushRefusal> for Error {
    fn from(reason: VaePushRefusal) -> Self {
        match reason {
            VaePushRefusal::BlockFrames { .. } => Self::validation(reason),
            VaePushRefusal::LatentWidth {
                frames,
                expected,
                actual,
            } => Self::shape(vec![frames, expected], vec![frames, actual]),
            VaePushRefusal::FrameConditioning => Self::Unsupported(reason.to_string()),
        }
    }
}

/// An exclusively owned VAE stream, with strategy fixed at open.
///
/// The pure-carrier path uses branded decoder caches and retains one amplitude
/// frame for interpolation. [`NoiseBandSynth::forward_from`](helena_model::NoiseBandSynth::forward_from)
/// anchors noise at the absolute rendered sample count. Fine detail, energy
/// envelopes, or attenuated carrier gain require recomputing the latent prefix
/// via [`Vae::decode`]: retained history grows with duration, and total work is
/// quadratic in fixed-size blocks. Neither path imposes a resource budget.
///
/// # Failure and ownership
///
/// Block length, latent width, and frame conditioning are checked in that order
/// before mutation. [`PushOutcome::Refused`] returns unchanged ownership.
/// Execution errors may follow cache, history, or emission-cursor updates;
/// [`PushOutcome::Failed`] drops the session and returns no PCM or recovery tail.
///
/// `finish` consumes even when rendering fails. Drop releases state without
/// rendering the tail. Calls are synchronous, with no cancellation point,
/// request identifier, or delivery acknowledgment.
///
/// # Emission
///
/// Each push supplies `m = block * total_upsample` amplitude frames, each
/// spanning `hop` PCM frames. The first push emits `(m - 1) * hop`, later pushes
/// emit `m * hop`, and finish emits `hop` (zero before any accepted push).
/// The first push may therefore succeed with empty PCM. Holding the final
/// amplitude frame until its successor arrives preserves offline interpolation;
/// finish renders it alone using the offline held-last branch.
pub struct VaeStreamSession {
    vae: Arc<Vae>,
    device: burn::tensor::Device,
    rate: SampleRate,
    layout: ChannelLayout,
    latent_dim: usize,
    hop: usize,
    block_frames: Frames,
    state: SessionState,
    #[cfg(test)]
    fault: Option<StreamFault>,
}

struct IncrementalState {
    /// Rolling conv memory branded to the codec's decoder.
    cache: DecoderCache,
    /// Last amplitude frame, held until its interpolation successor arrives.
    held: Option<BurnTensor<3>>,
    /// The next render starts at `rendered_amp_frames * hop` samples.
    rendered_amp_frames: usize,
}

/// Decode strategy, fixed at open.
enum SessionState {
    /// Allocate once at open to keep the consuming push path small.
    Incremental(Box<IncrementalState>),
    /// Prefix recomputation for unconditioned auxiliary-strata configs.
    Recompute {
        /// Accumulated latent values, row-major `[accumulated_frames, dim]`.
        values: Vec<f32>,
        accumulated_frames: usize,
        /// Interleaved audio samples already emitted.
        emitted_samples: usize,
    },
}

impl VaeStreamSession {
    /// Whether the session uses incremental caches instead of retained latents.
    pub fn is_incremental(&self) -> bool {
        matches!(self.state, SessionState::Incremental(_))
    }

    fn preflight(&self, seq: &FrameSeq) -> Result<(), VaePushRefusal> {
        let block_frames = Frames(seq.frames() as u64);
        if block_frames != self.block_frames {
            return Err(VaePushRefusal::BlockFrames {
                expected: self.block_frames,
                actual: block_frames,
            });
        }
        if seq.dim() != self.latent_dim {
            return Err(VaePushRefusal::LatentWidth {
                frames: seq.frames(),
                expected: self.latent_dim,
                actual: seq.dim(),
            });
        }
        if !self.vae.conditioning().is_disabled() {
            return Err(VaePushRefusal::FrameConditioning);
        }
        Ok(())
    }

    // Only the consuming entry point can return ownership after execution.
    fn execute(&mut self, seq: &FrameSeq) -> Result<PcmBlock> {
        #[cfg(test)]
        let fault = self.fault;
        let Self {
            vae,
            device,
            rate,
            layout,
            latent_dim,
            hop,
            state,
            ..
        } = self;
        match state {
            SessionState::Incremental(incremental) => {
                let IncrementalState {
                    cache,
                    held,
                    rendered_amp_frames,
                } = incremental.as_mut();
                // Cache advancement precedes fallible PCM collection.
                let z = upload_frame_seq(seq, device);
                let new_amps = vae.decoder().forward_streaming(cache, z)?.into_amplitudes();
                // Prepend the held frame so the previous tail gains its true
                // interpolation successor.
                let full = match held.take() {
                    Some(prev) => BurnTensor::cat(vec![prev, new_amps], 2),
                    None => new_amps,
                };
                let frames = full.dims()[2];
                *held = Some(full.clone().narrow(2, frames - 1, 1));
                let renderable = frames - 1;
                if renderable == 0 {
                    // A one-frame first push has nothing renderable yet.
                    return Ok(PcmBlock::new(Pcm::new(*rate, *layout, Vec::new())?));
                }
                let synth = vae.synth();
                let audio = synth
                    .forward_from(synth.band_amplitudes(full)?, *rendered_amp_frames * *hop)?
                    .narrow(2, 0, renderable * *hop);
                *rendered_amp_frames += renderable;
                #[cfg(test)]
                StreamFault::check(fault, StreamFault::PcmCollection)?;
                Ok(PcmBlock::new(interleave_pcm(audio, *rate, *layout)?))
            }
            SessionState::Recompute {
                values,
                accumulated_frames,
                emitted_samples,
            } => {
                values.extend_from_slice(seq.values());
                *accumulated_frames += seq.frames();
                #[cfg(test)]
                StreamFault::check(fault, StreamFault::PrefixDecode)?;
                let pcm = decode_prefix(
                    vae,
                    device,
                    *rate,
                    *layout,
                    *latent_dim,
                    values,
                    *accumulated_frames,
                )?;
                // All but the trailing amplitude frame (`hop` PCM frames) is
                // final; the tail still awaits its interpolation successor.
                let end =
                    (pcm.frames().saturating_sub(*hop) * layout.channels()).max(*emitted_samples);
                let slice = pcm.samples()[*emitted_samples..end].to_vec();
                *emitted_samples = end;
                Ok(PcmBlock::new(Pcm::new(*rate, *layout, slice)?))
            }
        }
    }
}

impl StreamSession<Continuous> for VaeStreamSession {
    type Refusal = VaePushRefusal;

    fn push(mut self, block: &LatentBlock<Continuous>) -> PushOutcome<Self, Self::Refusal> {
        let seq = block.repr();
        if let Err(reason) = self.preflight(seq) {
            return PushOutcome::Refused {
                session: self,
                reason,
            };
        }
        match self.execute(seq) {
            Ok(pcm) => PushOutcome::Emitted { session: self, pcm },
            Err(cause) => PushOutcome::Failed { cause },
        }
    }

    fn finish(self) -> Result<PcmBlock> {
        #[cfg(test)]
        let fault = self.fault;
        let Self {
            vae,
            device,
            rate,
            layout,
            latent_dim,
            hop,
            state,
            ..
        } = self;
        match state {
            SessionState::Incremental(incremental) => match incremental.held {
                Some(last) => {
                    // The offline held-last branch uses these same operands.
                    let synth = vae.synth();
                    let audio = synth.forward_from(
                        synth.band_amplitudes(last)?,
                        incremental.rendered_amp_frames * hop,
                    )?;
                    #[cfg(test)]
                    StreamFault::check(fault, StreamFault::PcmCollection)?;
                    Ok(PcmBlock::new(interleave_pcm(audio, rate, layout)?))
                }
                // A stream that never received a block drains to an empty tail.
                None => Ok(PcmBlock::new(Pcm::new(rate, layout, Vec::new())?)),
            },
            SessionState::Recompute {
                values,
                accumulated_frames,
                emitted_samples,
            } => {
                if accumulated_frames == 0 {
                    return Ok(PcmBlock::new(Pcm::new(rate, layout, Vec::new())?));
                }
                #[cfg(test)]
                StreamFault::check(fault, StreamFault::PrefixDecode)?;
                let pcm = decode_prefix(
                    &vae,
                    &device,
                    rate,
                    layout,
                    latent_dim,
                    &values,
                    accumulated_frames,
                )?;
                // The held-back tail: everything past the emission cursor,
                // including the offline held-last final frame.
                let end = pcm.samples().len();
                let slice = pcm.samples()[emitted_samples.min(end)..end].to_vec();
                Ok(PcmBlock::new(Pcm::new(rate, layout, slice)?))
            }
        }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum StreamFault {
    PcmCollection,
    PrefixDecode,
}

#[cfg(test)]
impl StreamFault {
    fn check(injected: Option<Self>, site: Self) -> Result<()> {
        if injected == Some(site) {
            return Err(Error::validation(format!(
                "injected stream failure at {site:?}"
            )));
        }
        Ok(())
    }
}

#[cfg(test)]
impl VaeStreamSession {
    pub(crate) fn inject_failure(&mut self, fault: StreamFault) {
        self.fault = Some(fault);
    }
}

/// Causality preserves prefix amplitudes; full decode preserves phase anchoring.
fn decode_prefix(
    vae: &Vae,
    device: &burn::tensor::Device,
    rate: SampleRate,
    layout: ChannelLayout,
    latent_dim: usize,
    values: &[f32],
    frames: usize,
) -> Result<Pcm> {
    let seq = FrameSeq::new(frames, latent_dim, values.to_vec())?;
    let z = upload_frame_seq(&seq, device);
    interleave_pcm(vae.decode(z)?, rate, layout)
}

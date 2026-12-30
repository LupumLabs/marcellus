use std::num::NonZeroUsize;

use helena::{AudioDecoder, Continuous, Error, Latent, Pcm, Result};

/// Decoder-side features held fixed while probing generated latent controls.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum GeneratedDecodeConditioning {
    /// Generated controls are ordinary latent-only decoder inputs.
    LatentOnly,
    /// Hold every frame-energy feature at a constant RMS value.
    FrameEnergyConstant(FrameEnergyConstantConditioning),
}

/// Validated constant frame-energy conditioning for generated controls.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FrameEnergyConstantConditioning {
    channels: usize,
    value: f32,
}

impl FrameEnergyConstantConditioning {
    /// Build constant frame-energy conditioning.
    pub fn new(channels: usize, value: f32) -> Result<Self> {
        if channels == 0 {
            return Err(Error::validation(
                "generated frame_energy conditioning needs positive channels",
            ));
        }
        if !value.is_finite() || value < 0.0 {
            return Err(Error::validation(
                "generated frame_energy conditioning value must be finite and non-negative",
            ));
        }
        Ok(Self { channels, value })
    }

    /// Frame-energy feature count.
    pub fn channels(self) -> usize {
        self.channels
    }

    /// Constant RMS value assigned to every frame-energy feature.
    pub fn value(self) -> f32 {
        self.value
    }
}

impl GeneratedDecodeConditioning {
    /// Latent-only generated-control decoding.
    pub const fn latent_only() -> Self {
        Self::LatentOnly
    }

    /// Constant frame-energy generated-control decoding.
    pub fn frame_energy_constant(channels: usize, value: f32) -> Result<Self> {
        FrameEnergyConstantConditioning::new(channels, value).map(Self::FrameEnergyConstant)
    }
}

/// Capability for codecs that can expose the VAE encoder's analytic KL signal.
pub trait EncoderKlSampler {
    /// Mean KL per original latent coordinate for `pcm`.
    fn mean_kl_by_latent_dim(&self, pcm: &Pcm) -> Result<Vec<f64>>;
}

/// Codec capability for decoding same-shaped continuous latents in one call.
pub trait BatchedAudioCodec: AudioDecoder<Continuous> {
    /// Decode a batch of same-shaped latents, preserving input order.
    fn decode_batch(&self, latents: &[Latent<Continuous>]) -> Result<Vec<Pcm>>;

    /// Decode generated control latents with an explicit side-channel policy.
    fn decode_generated_batch(
        &self,
        latents: &[Latent<Continuous>],
        conditioning: GeneratedDecodeConditioning,
    ) -> Result<Vec<Pcm>> {
        match conditioning {
            GeneratedDecodeConditioning::LatentOnly => self.decode_batch(latents),
            GeneratedDecodeConditioning::FrameEnergyConstant(_) => Err(Error::Unsupported(
                "this codec does not accept generated frame-energy conditioning".into(),
            )),
        }
    }

    /// Decode one generated control latent.
    fn decode_generated(
        &self,
        latent: &Latent<Continuous>,
        conditioning: GeneratedDecodeConditioning,
    ) -> Result<Pcm> {
        let mut waveforms =
            self.decode_generated_batch(std::slice::from_ref(latent), conditioning)?;
        if waveforms.len() != 1 {
            return Err(Error::validation(format!(
                "generated decode returned {} waveform(s), expected 1",
                waveforms.len()
            )));
        }
        Ok(waveforms.remove(0))
    }
}

/// Acceptance runtime choices that do not change metric definitions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SynthAcceptanceRuntime {
    decode_batch_size: NonZeroUsize,
}

impl SynthAcceptanceRuntime {
    /// Preserve the original single-latent decode path.
    pub fn single() -> Self {
        Self {
            decode_batch_size: NonZeroUsize::new(1).expect("1 is non-zero"),
        }
    }

    /// Build a runtime config.
    pub fn new(decode_batch_size: NonZeroUsize) -> Self {
        Self { decode_batch_size }
    }

    /// Maximum same-shaped latents per non-timed decode call.
    pub fn decode_batch_size(&self) -> NonZeroUsize {
        self.decode_batch_size
    }
}

impl Default for SynthAcceptanceRuntime {
    fn default() -> Self {
        Self::single()
    }
}

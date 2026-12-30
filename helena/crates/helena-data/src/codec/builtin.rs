use helena::config::{AudioCodecSpec, reject_unknown_extra};
use helena::{
    AudioDecoder, AudioEncoder, Clocked, Continuous, Error, KindTag, Latent, Pcm, Result,
    SampleRate, TimeBase,
};

use super::pcm::PcmCodec;
use super::settings::{optional_layout, require_latent_kind, required_nonzero_u32};

/// The built-in audio codecs helena can construct from a config `kind`.
///
/// The registry is a closed enum for first-party codecs. The
/// [`AudioCodec`](helena::AudioCodec) contract — blanket-implemented for any
/// [`AudioEncoder`] + [`AudioDecoder`] over one kind — remains the open seam for
/// external or future neural backends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuiltinCodec {
    /// `"pcm"`: the perfect-reconstruction analytic baseline.
    Pcm(PcmCodec),
}

impl BuiltinCodec {
    const KINDS: &'static [&'static str] = &["pcm"];

    /// Construct a built-in codec from its validated
    /// [`AudioCodecSpec`](helena::config::AudioCodecSpec) and the experiment
    /// sample rate.
    ///
    /// The `sample_rate` is a validated [`SampleRate`] (nonzero by
    /// construction), so the old zero-rate rejection is gone. An `extra` key the
    /// resolved `kind` does not recognize is rejected at the trust boundary
    /// (see [`reject_unknown_extra`]), and the declared latent kind is checked
    /// against the codec's actual output kind so a config cannot claim a flavor
    /// its codec does not produce.
    pub fn from_config(config: &AudioCodecSpec, sample_rate: SampleRate) -> Result<Self> {
        let kind = config.kind();
        match kind {
            "pcm" => {
                reject_unknown_extra(
                    "audio_codec",
                    kind,
                    config.extra(),
                    &["frame_size", "channels"],
                )?;
                require_latent_kind(config, KindTag::Continuous)?;
                let frame_size = required_nonzero_u32(config.extra(), "frame_size")?;
                let layout = optional_layout(config.extra(), "channels")?;
                Ok(Self::Pcm(PcmCodec::new(sample_rate, layout, frame_size)))
            }
            other => Err(Error::Unsupported(format!(
                "audio_codec.type {other:?} (known: {:?})",
                Self::KINDS
            ))),
        }
    }

    /// The canonical config `kind` string for this codec.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Pcm(_) => "pcm",
        }
    }

    /// Latent rows emitted (and decoded) per second of audio.
    ///
    /// The codec contract a generator must match: a clip of `d` seconds is a
    /// `[round(d × latent_frame_rate), latent_dim]` latent. The
    /// `train`/`generate` boundary reads it to size the latent canvas, since the
    /// codec, not the checkpoint, defines the target frame rate (PRD §13.2).
    /// This is the [`TimeBase`]'s exact frames-per-second projected to `f32`.
    pub fn latent_frame_rate(&self) -> f32 {
        match self {
            Self::Pcm(c) => c.time_base().frames_per_second() as f32,
        }
    }

    /// Width of one continuous latent frame (the per-row latent dimension).
    ///
    /// The other half of the codec contract: the generator emits frames of this
    /// width for [`AudioDecoder::decode`] to invert. At generation time there
    /// are no encoded target sidecars to read it from, so the codec is the
    /// source of truth for the resolved `latent_dim`.
    pub fn latent_dim(&self) -> usize {
        match self {
            Self::Pcm(c) => c.row_width(),
        }
    }
}

impl Clocked for BuiltinCodec {
    fn time_base(&self) -> TimeBase {
        match self {
            Self::Pcm(c) => c.time_base(),
        }
    }
}

impl AudioEncoder<Continuous> for BuiltinCodec {
    fn encode(&self, pcm: &Pcm) -> Result<Latent<Continuous>> {
        match self {
            Self::Pcm(c) => c.encode(pcm),
        }
    }
}

impl AudioDecoder<Continuous> for BuiltinCodec {
    fn decode(&self, latent: &Latent<Continuous>) -> Result<Pcm> {
        match self {
            Self::Pcm(c) => c.decode(latent),
        }
    }
}

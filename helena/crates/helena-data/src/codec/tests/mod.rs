use std::num::NonZeroU32;

use helena::config::AudioCodecSpec;
use helena::{
    AudioDecoder, AudioEncoder, ChannelLayout, Clocked, Continuous, Error, ExperimentSpec,
    FrameSeq, Latent, Pcm, RawExperimentConfig, SampleRate,
};

use super::*;

fn rate(hz: u32) -> SampleRate {
    SampleRate::try_from(hz).unwrap()
}

fn layout(channels: u16) -> ChannelLayout {
    ChannelLayout::from_channels(channels as usize).unwrap()
}

fn frame_size(n: u32) -> NonZeroU32 {
    NonZeroU32::new(n).unwrap()
}

/// A 16 kHz codec over `channels` interleaved channels, `frame_size`
/// per-channel frames per row.
fn codec(channels: u16, frame: u32) -> PcmCodec {
    PcmCodec::new(rate(16_000), layout(channels), frame_size(frame))
}

/// Interleaved `f32` PCM at 16 kHz over `channels`.
fn pcm(channels: u16, samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(16_000), layout(channels), samples).unwrap()
}

/// Resolve a full experiment config whose `audio_codec` section is `value` (at
/// `sample_rate` Hz) and borrow the validated spec, which carries the codec
/// section reachable via [`ExperimentSpec::audio_codec`].
fn resolved_config(value: serde_json::Value, sample_rate: u32) -> ExperimentSpec {
    let config = serde_json::json!({
        "project": "p",
        "experiment_name": "e",
        "sample_rate": sample_rate,
        "clip_duration_seconds": 1.0,
        "source_data": { "type": "tabular", "path": "src" },
        "target_audio": { "path": "audio" },
        "data_encoder": { "type": "vector", "latent_dim": 4 },
        "audio_codec": value,
        "conditional_generator": { "type": "identity" },
        "training": { "batch_size": 1, "learning_rate": 1.0e-3, "max_steps": 1 }
    });
    let raw: RawExperimentConfig =
        serde_json::from_value(config).expect("valid experiment config shape");
    raw.resolve().expect("config resolves")
}

/// The validated [`AudioCodecSpec`] from resolving a config with `value` as its
/// `audio_codec` section.
fn codec_spec(value: serde_json::Value, sample_rate: u32) -> AudioCodecSpec {
    resolved_config(value, sample_rate).audio_codec().clone()
}

mod config;
mod laws;
mod pcm;
mod properties;

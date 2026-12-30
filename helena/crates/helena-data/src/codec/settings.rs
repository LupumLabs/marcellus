use std::num::NonZeroU32;

use helena::config::AudioCodecSpec;
use helena::{ChannelLayout, Error, KindTag, Metadata, Result};

/// Require the spec's declared latent kind to match the codec's actual output.
pub(super) fn require_latent_kind(config: &AudioCodecSpec, expected: KindTag) -> Result<()> {
    if config.latent_kind() != expected {
        return Err(Error::validation(format!(
            "audio_codec.latent_type {} does not match the {:?} codec's output kind {expected}",
            config.latent_kind(),
            config.kind()
        )));
    }
    Ok(())
}

/// Read a required positive integer `extra` setting as a [`NonZeroU32`].
pub(super) fn required_nonzero_u32(extra: &Metadata, key: &str) -> Result<NonZeroU32> {
    let value = extra
        .get(key)
        .ok_or_else(|| Error::validation(format!("audio_codec.{key} is required")))?;
    let n = value
        .as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .ok_or_else(|| {
            Error::validation(format!(
                "audio_codec.{key} must be an integer in 1..={}",
                u32::MAX
            ))
        })?;
    NonZeroU32::new(n)
        .ok_or_else(|| Error::validation(format!("audio_codec.{key} must be greater than zero")))
}

/// Read an optional channel-count `extra` setting into a [`ChannelLayout`],
/// defaulting to [`ChannelLayout::Mono`].
///
/// The closed layout is the confinement: PRD FR-014 scopes helena to mono and
/// stereo, so a count outside `{1, 2}` is rejected here rather than admitted as
/// a wider interleaving.
pub(super) fn optional_layout(extra: &Metadata, key: &str) -> Result<ChannelLayout> {
    let Some(value) = extra.get(key) else {
        return Ok(ChannelLayout::Mono);
    };
    let n = value
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| {
            Error::validation(format!("audio_codec.{key} must be a positive integer"))
        })?;
    ChannelLayout::from_channels(n)
}

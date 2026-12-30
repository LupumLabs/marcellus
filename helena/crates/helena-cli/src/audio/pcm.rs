use std::path::Path;

use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};

pub(super) fn pcm_from_parts(
    path: &Path,
    sample_rate: u32,
    channels: u16,
    samples: Vec<f32>,
) -> Result<Pcm> {
    let rate = SampleRate::try_from(sample_rate).map_err(|_| {
        Error::Unsupported(format!("{} declares a zero sample rate", path.display()))
    })?;
    let layout = ChannelLayout::from_channels(channels as usize).map_err(|_| {
        Error::Unsupported(format!(
            "{} has {channels} channel(s); only mono or stereo is supported",
            path.display()
        ))
    })?;
    Pcm::new(rate, layout, samples)
}

pub(super) fn pcm16_to_f32(sample: i16) -> f32 {
    if sample == i16::MIN {
        -1.0
    } else {
        f32::from(sample) / f32::from(i16::MAX)
    }
}

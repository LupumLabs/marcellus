use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};
use helena_train::WaveformBatch;

pub(super) fn concatenate_waveform_batches(windows: &[WaveformBatch]) -> Result<WaveformBatch> {
    let first = windows
        .first()
        .ok_or_else(|| Error::validation("cannot concatenate zero waveform windows"))?;
    let channels = first.channels();
    let capacity = windows.iter().try_fold(0usize, |acc, window| {
        if window.channels() != channels {
            return Err(Error::validation(format!(
                "waveform-overfit cannot concatenate windows with different channel counts: \
                 first has {channels}, another has {}",
                window.channels()
            )));
        }
        acc.checked_add(window.samples().len()).ok_or_else(|| {
            Error::validation("waveform-overfit concatenated target overflows usize")
        })
    })?;
    let mut samples = Vec::with_capacity(capacity);
    for window in windows {
        samples.extend_from_slice(window.samples());
    }
    WaveformBatch::new(channels, samples)
}

pub(in crate::commands::waveform_overfit) fn pcm_from_batch(
    batch: &WaveformBatch,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let layout = ChannelLayout::from_channels(usize::from(batch.channels()))?;
    Pcm::new(sample_rate, layout, batch.samples().to_vec())
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{Error, SampleRate};

    use super::*;

    fn batch(channels: u16, samples: Vec<f32>) -> WaveformBatch {
        WaveformBatch::new(channels, samples).unwrap()
    }

    fn rate() -> SampleRate {
        SampleRate::new(NonZeroU32::new(16_000).unwrap())
    }

    #[test]
    fn concatenate_rejects_mismatched_channel_counts() {
        let err = concatenate_waveform_batches(&[batch(1, vec![0.0]), batch(2, vec![0.0, 0.0])])
            .unwrap_err();

        assert!(matches!(err, Error::Validation(_)));
    }

    #[test]
    fn pcm_projection_preserves_batch_shape() {
        let pcm = pcm_from_batch(&batch(2, vec![0.0, 1.0, 2.0, 3.0]), rate()).unwrap();

        assert_eq!(pcm.channels(), 2);
        assert_eq!(pcm.frames(), 2);
    }
}

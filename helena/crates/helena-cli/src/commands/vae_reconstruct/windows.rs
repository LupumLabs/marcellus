use std::num::NonZeroUsize;

use helena::{ChannelLayout, Pcm, Result, SampleRate};
use helena_train::WaveformBatch;

pub(super) fn pcm_from_batch(sample_rate: SampleRate, batch: &WaveformBatch) -> Result<Pcm> {
    let layout = ChannelLayout::from_channels(batch.channels() as usize)?;
    Pcm::new(sample_rate, layout, batch.samples().to_vec())
}

pub(super) fn reconstruction_window_limit(
    max_windows: Option<NonZeroUsize>,
    limit: NonZeroUsize,
) -> NonZeroUsize {
    max_windows.unwrap_or(limit)
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroUsize;

    use helena::SampleRate;
    use helena_train::WaveformBatch;

    use super::{pcm_from_batch, reconstruction_window_limit};

    fn nonzero(value: usize) -> NonZeroUsize {
        NonZeroUsize::new(value).unwrap()
    }

    #[test]
    fn reconstruction_window_limit_defaults_to_export_limit() {
        assert_eq!(reconstruction_window_limit(None, nonzero(3)).get(), 3);
        assert_eq!(
            reconstruction_window_limit(Some(nonzero(8)), nonzero(3)).get(),
            8
        );
    }

    #[test]
    fn pcm_from_batch_preserves_interleaved_samples() {
        let batch = WaveformBatch::new(2, vec![0.0, 0.25, 0.5, 0.75]).unwrap();
        let pcm = pcm_from_batch(SampleRate::try_from(48_000).unwrap(), &batch).unwrap();

        assert_eq!(pcm.channels(), 2);
        assert_eq!(pcm.frames(), 2);
        assert_eq!(pcm.samples(), &[0.0, 0.25, 0.5, 0.75]);
    }
}

use std::num::NonZeroUsize;

use helena::{Error, Pcm, Result, SampleRate};
use helena_train::WaveformBatch;

use crate::commands::vae_audio_inputs::AudioInputDigest;

use super::windows::pcm_from_batch;

pub(in crate::commands) use loading::{VaeWaveformDataSpec, load_vae_waveform_data};

mod loading;

#[derive(Debug)]
pub(in crate::commands) struct VaeWaveformData {
    batches: Vec<WaveformBatch>,
    digests: Vec<AudioInputDigest>,
}

impl VaeWaveformData {
    fn new(
        batches: Vec<WaveformBatch>,
        digests: Vec<AudioInputDigest>,
        command: &str,
    ) -> Result<Self> {
        if batches.is_empty() {
            return Err(Error::validation(format!(
                "{command} assembled no waveform windows; increase target_audio.segmentation.window_seconds coverage or provide longer audio"
            )));
        }
        Ok(Self { batches, digests })
    }

    pub(in crate::commands) fn originals(
        &self,
        sample_rate: SampleRate,
        limit: NonZeroUsize,
    ) -> Result<Vec<Pcm>> {
        self.batches
            .iter()
            .take(limit.get().min(self.batches.len()))
            .map(|batch| pcm_from_batch(sample_rate, batch))
            .collect()
    }

    pub(in crate::commands) fn windows(&self) -> usize {
        self.batches.len()
    }

    pub(in crate::commands) fn audio_files(&self) -> usize {
        self.digests.len()
    }

    pub(in crate::commands) fn digests(&self) -> &[AudioInputDigest] {
        &self.digests
    }
}

#[cfg(test)]
mod tests;

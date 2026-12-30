use std::num::NonZeroUsize;

use helena::{Error, ExperimentSpec, Result};
use helena_train::WaveformBatch;
use helena_train::dataset::{
    WaveformBatchConfig, WaveformBatchSelection, assemble_waveform_batches_selected,
};

use crate::commands::ActiveRankArgs;
use crate::commands::vae_audio_inputs::{
    AudioInputDigest, VaeAudioInputSpec, read_vae_audio_inputs,
};

#[derive(Debug)]
pub(super) struct ActiveRankData {
    batches: Vec<WaveformBatch>,
    digests: Vec<AudioInputDigest>,
}

impl ActiveRankData {
    fn new(batches: Vec<WaveformBatch>, digests: Vec<AudioInputDigest>) -> Result<Self> {
        if batches.is_empty() {
            return Err(Error::validation(
                "active-rank assembled no waveform windows; increase target_audio.segmentation.window_seconds coverage or provide longer audio",
            ));
        }
        Ok(Self { batches, digests })
    }

    pub(super) fn batches(&self) -> &[WaveformBatch] {
        &self.batches
    }

    pub(super) fn windows(&self) -> usize {
        self.batches.len()
    }

    pub(super) fn digests(&self) -> &[AudioInputDigest] {
        &self.digests
    }
}

pub(super) fn load_active_rank_data(
    args: &ActiveRankArgs,
    spec: &ExperimentSpec,
    total_stride: NonZeroUsize,
) -> Result<ActiveRankData> {
    let batch_config = active_rank_batch_config(spec, total_stride)?;
    let inputs = read_vae_audio_inputs(
        VaeAudioInputSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: args.max_windows,
            command: "active-rank",
            paired_audio_purpose: "analysis",
        },
        spec,
        &batch_config,
    )?;
    let batches = assemble_waveform_batches_selected(
        &inputs.manifest,
        &batch_config,
        inputs.waveforms,
        WaveformBatchSelection::from_max_windows(args.max_windows),
    )?;
    ActiveRankData::new(batches, inputs.digests)
}

fn active_rank_batch_config(
    spec: &ExperimentSpec,
    total_stride: NonZeroUsize,
) -> Result<WaveformBatchConfig> {
    let segmentation = spec.target_audio().segmentation();
    WaveformBatchConfig::new(
        spec.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
        total_stride,
        total_stride,
    )
}

#[cfg(test)]
mod tests;

use std::num::NonZeroUsize;

use helena::{Error, ExperimentSpec, Result};
use helena_train::WaveformBatch;
use helena_train::dataset::{
    WaveformBatchConfig, WaveformBatchSelection, assemble_waveform_batches_selected,
};

use crate::commands::TrainVaeArgs;
use crate::commands::vae_audio_inputs::{
    AudioInputDigest, VaeAudioInputSpec, read_vae_audio_inputs,
};

use super::config::VaeRunConfig;

#[derive(Debug)]
pub(super) struct TrainVaeData {
    batches: Vec<WaveformBatch>,
    digests: Vec<AudioInputDigest>,
}

impl TrainVaeData {
    fn new(batches: Vec<WaveformBatch>, digests: Vec<AudioInputDigest>) -> Result<Self> {
        if batches.is_empty() {
            return Err(Error::validation(
                "VAE training assembled no waveform windows; increase target_audio.segmentation.window_seconds \
                 coverage or provide longer audio",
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

    pub(super) fn audio_files(&self) -> usize {
        self.digests.len()
    }
}

pub(super) fn load_train_vae_data(
    args: &TrainVaeArgs,
    spec: &ExperimentSpec,
    run: &VaeRunConfig,
    max_windows: Option<NonZeroUsize>,
) -> Result<TrainVaeData> {
    let batch_config = train_vae_batch_config(spec, run)?;
    let inputs = read_vae_audio_inputs(
        VaeAudioInputSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows,
            command: "train-vae",
            paired_audio_purpose: "training",
        },
        spec,
        &batch_config,
    )?;
    let batches = assemble_waveform_batches_selected(
        &inputs.manifest,
        &batch_config,
        inputs.waveforms,
        WaveformBatchSelection::from_max_windows(max_windows),
    )?;
    TrainVaeData::new(batches, inputs.digests)
}

pub(in crate::commands) fn train_vae_batch_config(
    spec: &ExperimentSpec,
    run: &VaeRunConfig,
) -> Result<WaveformBatchConfig> {
    let segmentation = spec.target_audio().segmentation();
    WaveformBatchConfig::new(
        spec.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
        NonZeroUsize::new(run.vae.encoder.total_stride())
            .expect("validated encoder has positive total stride"),
        NonZeroUsize::new(run.max_window()).expect("validated resolutions are non-empty"),
    )
}

#[cfg(test)]
mod tests;

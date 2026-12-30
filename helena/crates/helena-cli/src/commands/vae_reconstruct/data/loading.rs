use std::num::NonZeroUsize;

use helena::{ExperimentSpec, Result};
use helena_train::dataset::{
    WaveformBatchConfig, WaveformBatchSelection, assemble_waveform_batches_selected,
};

use crate::commands::vae_audio_inputs::{VaeAudioInputSpec, read_vae_audio_inputs};

use super::VaeWaveformData;

pub(in crate::commands) struct VaeWaveformDataSpec<'a> {
    pub config_path: &'a std::path::Path,
    pub manifest: Option<&'a std::path::Path>,
    pub root: Option<&'a std::path::Path>,
    pub audio: &'a [std::path::PathBuf],
    pub max_windows: NonZeroUsize,
    pub command: &'static str,
    pub purpose: &'static str,
}

pub(in crate::commands) fn load_vae_waveform_data(
    data: VaeWaveformDataSpec<'_>,
    spec: &ExperimentSpec,
    total_stride: NonZeroUsize,
) -> Result<VaeWaveformData> {
    let batch_config = reconstruct_batch_config(spec, total_stride)?;
    let inputs = read_vae_audio_inputs(
        VaeAudioInputSpec {
            config_path: data.config_path,
            manifest: data.manifest,
            root: data.root,
            audio: data.audio,
            max_windows: Some(data.max_windows),
            command: data.command,
            paired_audio_purpose: data.purpose,
        },
        spec,
        &batch_config,
    )?;
    let batches = assemble_waveform_batches_selected(
        &inputs.manifest,
        &batch_config,
        inputs.waveforms,
        WaveformBatchSelection::Bounded(data.max_windows),
    )?;
    VaeWaveformData::new(batches, inputs.digests, data.command)
}

fn reconstruct_batch_config(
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

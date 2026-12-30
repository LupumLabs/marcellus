use std::num::NonZeroUsize;

use helena::{Error, ExperimentSpec, Result};
use helena_model::VaeCheckpointMeta;
use helena_train::WaveformBatch;
use helena_train::dataset::{
    WaveformBatchConfig, WaveformBatchSelection, WaveformFrameRegions,
    assemble_waveform_batches_in_regions, assemble_waveform_batches_selected,
};

use crate::commands::vae_audio_inputs::{
    AudioInputDigest, VaeAudioInputSpec, read_vae_audio_inputs,
};

pub(in crate::commands) struct ResidualProbeDataSpec<'a> {
    pub(in crate::commands) config_path: &'a std::path::Path,
    pub(in crate::commands) manifest: Option<&'a std::path::Path>,
    pub(in crate::commands) root: Option<&'a std::path::Path>,
    pub(in crate::commands) audio: &'a [std::path::PathBuf],
    pub(in crate::commands) max_windows: NonZeroUsize,
    pub(in crate::commands) command: &'static str,
    pub(in crate::commands) purpose: &'static str,
    pub(in crate::commands) regions: Option<&'a WaveformFrameRegions>,
}

pub(in crate::commands) struct ResidualProbeData {
    batches: Vec<WaveformBatch>,
    digests: Vec<AudioInputDigest>,
    source_frames: Vec<usize>,
}

impl ResidualProbeData {
    pub(in crate::commands) fn load(
        spec: ResidualProbeDataSpec<'_>,
        experiment: &ExperimentSpec,
        source: &VaeCheckpointMeta,
        min_samples: usize,
    ) -> Result<Self> {
        let batch_config = batch_config(experiment, source, min_samples)?;
        let inputs = read_vae_audio_inputs(
            VaeAudioInputSpec {
                config_path: spec.config_path,
                manifest: spec.manifest,
                root: spec.root,
                audio: spec.audio,
                max_windows: spec.regions.is_none().then_some(spec.max_windows),
                command: spec.command,
                paired_audio_purpose: spec.purpose,
            },
            experiment,
            &batch_config,
        )?;
        let source_frames = inputs
            .waveforms
            .iter()
            .map(|waveform| {
                helena_data::audio::resampled_frame_count(
                    waveform.pcm.frames(),
                    waveform.pcm.rate(),
                    batch_config.sample_rate(),
                )
            })
            .collect::<Result<Vec<_>>>()?;
        let batches = match spec.regions {
            Some(regions) => assemble_waveform_batches_in_regions(
                &inputs.manifest,
                &batch_config,
                inputs.waveforms,
                regions,
                spec.max_windows,
            )?,
            None => assemble_waveform_batches_selected(
                &inputs.manifest,
                &batch_config,
                inputs.waveforms,
                WaveformBatchSelection::Bounded(spec.max_windows),
            )?,
        };
        if batches.is_empty() {
            return Err(Error::validation(
                "residual-probe training assembled no waveform windows",
            ));
        }
        Ok(Self {
            batches,
            digests: inputs.digests,
            source_frames,
        })
    }

    pub(in crate::commands) fn batches(&self) -> &[WaveformBatch] {
        &self.batches
    }

    pub(in crate::commands) fn windows(&self) -> usize {
        self.batches.len()
    }

    pub(in crate::commands) fn digests(&self) -> &[AudioInputDigest] {
        &self.digests
    }

    pub(in crate::commands) fn source_frames(&self) -> &[usize] {
        &self.source_frames
    }
}

fn batch_config(
    experiment: &ExperimentSpec,
    source: &VaeCheckpointMeta,
    min_samples: usize,
) -> Result<WaveformBatchConfig> {
    let segmentation = experiment.target_audio().segmentation();
    WaveformBatchConfig::new(
        experiment.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
        NonZeroUsize::new(source.config.encoder.total_stride())
            .expect("validated source VAE has a positive encoder stride"),
        NonZeroUsize::new(min_samples)
            .ok_or_else(|| Error::validation("residual-probe minimum sample count is zero"))?,
    )
}

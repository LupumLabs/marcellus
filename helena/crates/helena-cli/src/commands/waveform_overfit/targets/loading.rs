use std::num::NonZeroUsize;

use helena::{ExperimentSpec, Result};
use helena_train::dataset::WaveformBatchConfig;

use crate::commands::WaveformOverfitArgs;
use crate::commands::vae_audio_inputs::{
    AudioInputDigest, VaeAudioInputSpec, read_vae_audio_inputs,
};

use super::{WaveformOverfitTargetSpec, WaveformOverfitTargets};

pub(in crate::commands::waveform_overfit) struct LoadedWaveformOverfitTargets {
    digests: Vec<AudioInputDigest>,
    targets: WaveformOverfitTargets,
}

impl LoadedWaveformOverfitTargets {
    pub(in crate::commands::waveform_overfit) fn digests(&self) -> &[AudioInputDigest] {
        &self.digests
    }

    pub(in crate::commands::waveform_overfit) fn targets(&self) -> &WaveformOverfitTargets {
        &self.targets
    }
}

pub(in crate::commands::waveform_overfit) fn load_waveform_overfit_targets(
    args: &WaveformOverfitArgs,
    spec: &ExperimentSpec,
    selection_limit: Option<NonZeroUsize>,
) -> Result<LoadedWaveformOverfitTargets> {
    let segmentation = spec.target_audio().segmentation();
    let batch_config = WaveformBatchConfig::new(
        spec.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
        NonZeroUsize::new(1).expect("1 is non-zero"),
        NonZeroUsize::new(1).expect("1 is non-zero"),
    )?;
    let inputs = read_vae_audio_inputs(
        VaeAudioInputSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: selection_limit,
            command: "waveform-overfit",
            paired_audio_purpose: "overfit training",
        },
        spec,
        &batch_config,
    )?;
    let targets = WaveformOverfitTargets::assemble(WaveformOverfitTargetSpec {
        manifest: &inputs.manifest,
        batch_config: &batch_config,
        waveforms: inputs.waveforms,
        selection_limit,
        max_windows: args.max_windows,
        heldout_windows: args.heldout_windows,
        normalize_target_rms: args.normalize_target_rms,
        sample_rate: spec.sample_rate(),
    })?;

    Ok(LoadedWaveformOverfitTargets {
        digests: inputs.digests,
        targets,
    })
}

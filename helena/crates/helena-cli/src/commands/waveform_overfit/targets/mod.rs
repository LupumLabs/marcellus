use std::num::NonZeroUsize;

use helena::{Manifest, Pcm, Result, SampleRate};
use helena_train::WaveformBatch;
use helena_train::dataset::{
    TargetWaveform, WaveformBatchConfig, WaveformBatchSelection, assemble_waveform_batches_selected,
};

use crate::reports::WaveformOverfitTargetNormalizationReport;

use super::normalization::WaveformTargetNormalization;

pub(in crate::commands::waveform_overfit) use batches::pcm_from_batch;
pub(super) use loading::load_waveform_overfit_targets;

use batches::concatenate_waveform_batches;
use windows::SelectedWaveformWindows;

mod batches;
mod loading;
#[cfg(test)]
mod tests;
mod windows;

struct WaveformOverfitTargetSpec<'a> {
    pub(super) manifest: &'a Manifest,
    pub(super) batch_config: &'a WaveformBatchConfig,
    pub(super) waveforms: Vec<TargetWaveform>,
    pub(super) selection_limit: Option<NonZeroUsize>,
    pub(super) max_windows: Option<NonZeroUsize>,
    pub(super) heldout_windows: Option<NonZeroUsize>,
    pub(super) normalize_target_rms: Option<f32>,
    pub(super) sample_rate: SampleRate,
}

pub(super) struct WaveformOverfitTargets {
    windows: SelectedWaveformWindows,
    target_batch: WaveformBatch,
    heldout_target_batch: Option<WaveformBatch>,
    training_target: Pcm,
    target_normalization: WaveformTargetNormalization,
}

impl WaveformOverfitTargets {
    fn assemble(spec: WaveformOverfitTargetSpec<'_>) -> Result<Self> {
        let windows = assemble_waveform_batches_selected(
            spec.manifest,
            spec.batch_config,
            spec.waveforms,
            WaveformBatchSelection::from_max_windows(spec.selection_limit),
        )?;
        let windows =
            SelectedWaveformWindows::new(windows, spec.max_windows, spec.heldout_windows)?;
        let target_batch = concatenate_waveform_batches(windows.train())?;
        let heldout_target_batch = if windows.heldout().is_empty() {
            None
        } else {
            Some(concatenate_waveform_batches(windows.heldout())?)
        };
        let target_normalization =
            WaveformTargetNormalization::new(spec.normalize_target_rms, &target_batch)?;
        let target_batch = target_normalization.apply_to_batch(target_batch)?;
        let heldout_target_batch = heldout_target_batch
            .map(|batch| target_normalization.apply_to_batch(batch))
            .transpose()?;
        let training_target = pcm_from_batch(&target_batch, spec.sample_rate)?;

        Ok(Self {
            windows,
            target_batch,
            heldout_target_batch,
            training_target,
            target_normalization,
        })
    }

    pub(super) fn train_windows(&self) -> &[WaveformBatch] {
        self.windows.train()
    }

    pub(super) fn heldout_windows(&self) -> &[WaveformBatch] {
        self.windows.heldout()
    }

    pub(super) fn selected_windows(&self) -> &[WaveformBatch] {
        self.windows.selected()
    }

    pub(super) fn target_batch(&self) -> &WaveformBatch {
        &self.target_batch
    }

    pub(super) fn heldout_target_batch(&self) -> Option<&WaveformBatch> {
        self.heldout_target_batch.as_ref()
    }

    pub(super) fn training_target(&self) -> &Pcm {
        &self.training_target
    }

    pub(super) fn target_normalization_report(
        &self,
    ) -> Option<&WaveformOverfitTargetNormalizationReport> {
        self.target_normalization.report()
    }
}

use std::io::Write;

use helena::{Error, Result};
use helena_train::WaveformMlpSampling;

use crate::commands::shared::load_spec;
use crate::commands::{WaveformOverfitArgs, WaveformOverfitCoordinateMode};

const LOG_EVERY: u64 = 100;

mod auto_decoder;
mod coordinates;
mod mlp;
mod normalization;
mod output;
mod progress;
mod report;
mod targets;

use auto_decoder::{WaveformAutoDecoderOverfitCommand, waveform_auto_decoder_overfit};
use coordinates::{WaveformOverfitModePlan, WaveformSourceTimeline, waveform_overfit_window_limit};
use mlp::{WaveformMlpOverfitCommand, waveform_mlp_overfit};
use targets::load_waveform_overfit_targets;

/// Train a coordinate-conditioned direct waveform MLP and export its reconstruction.
pub(super) fn waveform_overfit(args: WaveformOverfitArgs, stdout: &mut impl Write) -> Result<()> {
    let spec = load_spec(&args.config)?;
    if spec.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not supported for waveform-overfit; the command \
             concatenates selected windows into one target, so set batch_size = 1",
            spec.training().batch_size().get()
        )));
    }

    let backend = helena_train::WaveformTrainingBackend::from(args.backend);
    helena_train::validate_waveform_training_backend(backend)?;
    let selection_limit = waveform_overfit_window_limit(
        args.max_windows,
        args.heldout_windows,
        args.coordinate_mode,
    )?;

    let loaded_targets = load_waveform_overfit_targets(&args, &spec, selection_limit)?;
    let targets = loaded_targets.targets();
    let sampling = args
        .train_frames_per_step
        .map(WaveformMlpSampling::frames_per_step)
        .unwrap_or_else(WaveformMlpSampling::full);
    let train_frames_per_step =
        sampling.effective_frames_per_step(targets.target_batch().frames())?;
    let coordinate_plan = WaveformOverfitModePlan::new(&args)?;
    let source_timeline = match coordinate_plan.coordinate_mode() {
        WaveformOverfitCoordinateMode::Global | WaveformOverfitCoordinateMode::Local => None,
        WaveformOverfitCoordinateMode::LocalGlobal => {
            Some(WaveformSourceTimeline::new(targets.selected_windows())?)
        }
    };

    let mlp_plan = match coordinate_plan {
        WaveformOverfitModePlan::Mlp(plan) => plan,
        WaveformOverfitModePlan::AutoDecoder(plan) => {
            return waveform_auto_decoder_overfit(
                WaveformAutoDecoderOverfitCommand {
                    args,
                    spec: &spec,
                    input_digests: loaded_targets.digests(),
                    targets,
                    backend,
                    sampling,
                    train_frames_per_step,
                    coordinate_plan: plan,
                    source_timeline: source_timeline.as_ref(),
                },
                stdout,
            );
        }
    };

    waveform_mlp_overfit(
        WaveformMlpOverfitCommand {
            args: &args,
            spec: &spec,
            input_digests: loaded_targets.digests(),
            targets,
            backend,
            sampling,
            train_frames_per_step,
            coordinate_plan: mlp_plan,
            source_timeline: source_timeline.as_ref(),
        },
        stdout,
    )
}

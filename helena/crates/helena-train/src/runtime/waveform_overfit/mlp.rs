use burn::tensor::Device;
use helena::{Error, Result};

use crate::trainer::{NoTrainProgress, TrainProgress, Trainer};
use crate::waveform::{WaveformMlpTarget, WaveformMlpTrainingPolicy};

use super::render::render_waveform_mlp;
use super::spec::{WaveformMlpOverfit, WaveformMlpOverfitSpec};

/// Train a direct coordinate-MLP waveform overfit probe.
pub fn train_waveform_mlp_overfit(spec: WaveformMlpOverfitSpec<'_>) -> Result<WaveformMlpOverfit> {
    train_waveform_mlp_overfit_with_progress(spec, &NoTrainProgress)
}

/// Train a direct coordinate-MLP waveform overfit probe with progress callbacks.
pub fn train_waveform_mlp_overfit_with_progress(
    spec: WaveformMlpOverfitSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<WaveformMlpOverfit> {
    let device = spec.backend.device()?;
    train_waveform_mlp_overfit_on(spec, progress, device)
}

fn train_waveform_mlp_overfit_on(
    spec: WaveformMlpOverfitSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<WaveformMlpOverfit> {
    device.seed(spec.seed);

    let channels = usize::from(spec.target.channels());
    if spec.trainer.channels != channels {
        return Err(Error::validation(format!(
            "waveform_mlp trainer channels {} must match target channels {channels}",
            spec.trainer.channels
        )));
    }
    let target = match spec.frame_context {
        Some(frame_context) => {
            WaveformMlpTarget::new_with_frame_context(spec.target, channels, frame_context.clone())?
        }
        None => WaveformMlpTarget::new(spec.target, channels)?,
    };
    spec.sampling.effective_frames_per_step(target.frames())?;
    let mut trainer = spec.trainer.init_with_policy(
        &device,
        WaveformMlpTrainingPolicy::new(spec.sampling, spec.seed),
    )?;
    let metrics = Trainer::new(spec.max_steps, spec.log_every).run_with_progress(
        &mut trainer,
        std::slice::from_ref(&target),
        spec.run_id,
        progress,
    )?;
    let reconstruction =
        render_waveform_mlp(&trainer, spec.target, spec.frame_context, spec.sample_rate)?;
    let evaluations = spec
        .evaluations
        .iter()
        .map(|evaluation| {
            render_waveform_mlp(
                &trainer,
                evaluation.target,
                evaluation.frame_context,
                spec.sample_rate,
            )
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(WaveformMlpOverfit {
        metrics,
        reconstruction,
        evaluations,
    })
}

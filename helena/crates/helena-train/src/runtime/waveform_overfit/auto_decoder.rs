use burn::tensor::Device;
use helena::{Error, Result};

use crate::trainer::{NoTrainProgress, TrainProgress, Trainer};
use crate::waveform::{
    WaveformAutoDecoderTarget, WaveformMlpTrainingPolicy, init_waveform_latent_fit_trainer,
};

use super::render::{
    render_waveform_auto_decoder, render_waveform_auto_decoder_permuted_latents,
    render_waveform_auto_decoder_zero_latents, render_waveform_latent_fit,
};
use super::spec::{
    WaveformAutoDecoderLatentAudits, WaveformAutoDecoderLatentFitAudit, WaveformAutoDecoderOverfit,
    WaveformAutoDecoderOverfitSpec,
};

/// Train a direct waveform auto-decoder probe.
pub fn train_waveform_auto_decoder_overfit(
    spec: WaveformAutoDecoderOverfitSpec<'_>,
) -> Result<WaveformAutoDecoderOverfit> {
    train_waveform_auto_decoder_overfit_with_progress(spec, &NoTrainProgress)
}

/// Train a direct waveform auto-decoder probe with progress callbacks.
pub fn train_waveform_auto_decoder_overfit_with_progress(
    spec: WaveformAutoDecoderOverfitSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<WaveformAutoDecoderOverfit> {
    let device = spec.backend.device()?;
    train_waveform_auto_decoder_overfit_on(spec, progress, device)
}

fn train_waveform_auto_decoder_overfit_on(
    spec: WaveformAutoDecoderOverfitSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<WaveformAutoDecoderOverfit> {
    device.seed(spec.seed);

    let channels = usize::from(spec.target.channels());
    if spec.trainer.channels != channels {
        return Err(Error::validation(format!(
            "waveform_auto_decoder trainer channels {} must match target channels {channels}",
            spec.trainer.channels
        )));
    }
    if spec.trainer.latent_count != spec.frame_context.latent_count() {
        return Err(Error::validation(format!(
            "waveform_auto_decoder trainer latent_count {} must match frame-context latent_count {}",
            spec.trainer.latent_count,
            spec.frame_context.latent_count()
        )));
    }
    let target = WaveformAutoDecoderTarget::new(spec.target, channels, spec.frame_context.clone())?;
    spec.sampling.effective_frames_per_step(target.frames())?;
    let mut trainer = spec.trainer.init_with_policy(
        &device,
        WaveformMlpTrainingPolicy::new(spec.sampling, spec.seed),
    )?;
    let metrics = Trainer::new(spec.max_steps, spec.log_every).run_with_progress(
        &mut trainer,
        std::slice::from_ref(&target),
        spec.run_id.as_str(),
        progress,
    )?;
    let reconstruction =
        render_waveform_auto_decoder(&trainer, spec.target, spec.frame_context, spec.sample_rate)?;
    let zero_latents = render_waveform_auto_decoder_zero_latents(
        trainer.model(),
        spec.target,
        spec.frame_context,
        spec.sample_rate,
    )?;
    let permuted_latents = if spec.frame_context.latent_count() > 1 {
        Some(render_waveform_auto_decoder_permuted_latents(
            trainer.model(),
            spec.target,
            spec.frame_context,
            spec.sample_rate,
        )?)
    } else {
        None
    };
    let train_latent_fit = if let Some(train_latent_fit_steps) = spec.train_latent_fit_steps {
        let mut latent_fit = init_waveform_latent_fit_trainer(
            trainer.model().decoder(),
            spec.frame_context.latent_count(),
            spec.trainer.latent_init_scale,
            spec.trainer.learning_rate,
            spec.sampling,
            spec.seed ^ 0x7a1a_0000_7a1a_0000,
            &device,
        )?;
        let fit_run_id = format!("{}-train-latent-fit", spec.run_id);
        let fit_metrics = Trainer::new(train_latent_fit_steps, spec.log_every).run_with_progress(
            &mut latent_fit,
            std::slice::from_ref(&target),
            fit_run_id.as_str(),
            progress,
        )?;
        Some(WaveformAutoDecoderLatentFitAudit {
            metrics: fit_metrics,
            reconstruction: render_waveform_latent_fit(
                &latent_fit,
                spec.target,
                spec.frame_context,
                spec.sample_rate,
            )?,
        })
    } else {
        None
    };

    let mut evaluations = Vec::with_capacity(spec.evaluations.len());
    let mut evaluation_fit_metrics = Vec::with_capacity(spec.evaluations.len());
    for (index, evaluation) in spec.evaluations.iter().enumerate() {
        let target = WaveformAutoDecoderTarget::new(
            evaluation.target,
            channels,
            evaluation.frame_context.clone(),
        )?;
        spec.sampling.effective_frames_per_step(target.frames())?;
        let mut latent_fit = init_waveform_latent_fit_trainer(
            trainer.model().decoder(),
            evaluation.frame_context.latent_count(),
            spec.trainer.latent_init_scale,
            spec.trainer.learning_rate,
            spec.sampling,
            spec.seed ^ (index as u64).wrapping_add(1),
            &device,
        )?;
        let fit_run_id = format!("{}-latent-fit-{index}", spec.run_id);
        let fit_metrics = Trainer::new(spec.latent_fit_steps, spec.log_every).run_with_progress(
            &mut latent_fit,
            std::slice::from_ref(&target),
            fit_run_id.as_str(),
            progress,
        )?;
        evaluations.push(render_waveform_latent_fit(
            &latent_fit,
            evaluation.target,
            evaluation.frame_context,
            spec.sample_rate,
        )?);
        evaluation_fit_metrics.push(fit_metrics);
    }

    Ok(WaveformAutoDecoderOverfit {
        metrics,
        reconstruction,
        evaluations,
        evaluation_fit_metrics,
        latent_audits: WaveformAutoDecoderLatentAudits {
            zero_latents,
            permuted_latents,
            train_latent_fit,
        },
    })
}

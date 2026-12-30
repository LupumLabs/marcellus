use std::fs;
use std::io::Write;
use std::num::NonZeroU64;

use helena::Result;
use helena_train::{
    CheckpointSchedule, VaeReconstructionSpec, VaeResumeSpec, VaeTrainSpec, VaeTrainerConfig,
};

use crate::commands::TrainVaeArgs;
use crate::commands::shared::{load_spec, write_json};

const LOG_EVERY: u64 = 100;
mod config;
mod controls;
mod data;
mod progress;
mod report;
mod resume;

use config::{load_vae_run_config, vae_recipe_hash};
pub(in crate::commands) use config::{load_vae_run_config_bytes, vae_recipe_hash_from_reports};
use controls::TrainVaeControls;
use data::load_train_vae_data;
pub(in crate::commands) use data::train_vae_batch_config;
use progress::StderrTrainVaeProgress;
use report::{TrainVaeReportInputs, build_train_vae_report};
use resume::resolve_resume;

/// Train the self-supervised causal VAE over decoded target audio.
pub(super) fn train_vae(args: TrainVaeArgs, stdout: &mut impl Write) -> Result<()> {
    let spec = load_spec(&args.config)?;
    let run = load_vae_run_config(&args.vae_config)?;
    run.validate_against(&spec)?;
    let diagnostics = run.step_diagnostics()?;
    let resume = resolve_resume(&args)?;

    let max_steps = spec.training().max_steps();
    let controls = TrainVaeControls::resolve(&args, max_steps, spec.training().batch_size())?;
    let backend = controls.backend();

    let resolutions = run.resolution_pairs()?;
    let data = load_train_vae_data(&args, &spec, &run, controls.max_windows())?;

    let recipe = vae_recipe_hash(
        &spec,
        &run,
        data.digests(),
        controls.max_windows(),
        resume.as_ref().map(|resume| resume.recipe()),
    )?;
    let config_hash = spec.config_fingerprint()?.to_string();
    let checkpoints = CheckpointSchedule::new(&args.out, controls.checkpoint_every(), recipe)?
        .with_best_epoch_mean_loss();
    fs::create_dir_all(&args.out)?;

    let log_every = NonZeroU64::new(LOG_EVERY).expect("LOG_EVERY is non-zero");
    let progress = StderrTrainVaeProgress::new(max_steps.get(), backend.as_str());
    let metrics = helena_train::train_vae_with_progress(
        VaeTrainSpec {
            config: &run.vae,
            data: data.batches(),
            trainer: VaeTrainerConfig::new()
                .with_learning_rate(spec.training().learning_rate())
                .with_lr_schedule(run.lr_schedule)
                .with_logvar_clamp(run.logvar_clamp),
            beta: run.beta,
            beta_schedule: run.beta_schedule,
            latent_spread: run.latent_spread,
            free_bits: run.free_bits,
            reconstruction: VaeReconstructionSpec::new(
                &resolutions,
                run.waveform_l1_loss()?,
                run.complex_stft_loss()?,
                run.fine_detail_waveform_l1_loss()?,
            )
            .with_frame_energy_variation(run.frame_energy_variation_loss()?),
            smoothness: run.smoothness_spec(),
            diagnostics,
            max_steps,
            log_every,
            step_timing_warmup_steps: controls.timing_warmup_steps(),
            seed: spec.training().seed(),
            backend,
            checkpoints,
            resume_from: resume.as_ref().map(|resume| VaeResumeSpec {
                checkpoint_dir: resume.checkpoint_dir(),
                recipe: resume.recipe(),
            }),
            run_id: spec.experiment_name().to_owned(),
        },
        &progress,
    )?;

    let report = build_train_vae_report(
        TrainVaeReportInputs {
            args: &args,
            experiment: &spec,
            run: &run,
            controls,
            data: &data,
            resume: resume.as_ref(),
            backend,
            max_steps,
            config_hash,
            recipe: &recipe,
        },
        metrics,
    );
    write_json(stdout, &report)
}

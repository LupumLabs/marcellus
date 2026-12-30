use std::io::Write;
use std::num::NonZeroUsize;
use std::time::Instant;

use helena::{Error, Result};
use helena_model::VaeCheckpointMeta;
use helena_train::{
    ActiveRankConfig, VaeActiveRankRuntime, VaeActiveRankSpec,
    analyze_trained_vae_active_rank_with_runtime_and_progress, validate_vae_inference_backend,
};

use crate::commands::ActiveRankArgs;
use crate::commands::shared::{
    load_spec, parse_recipe_fingerprint, write_json, write_json_artifact,
};

mod data;
mod progress;
mod report;

use data::load_active_rank_data;
use progress::StderrActiveRankProgress;
use report::{ActiveRankCliReportInputs, build_active_rank_cli_report};

/// Produce the checkpoint-bound active-rank artifact consumed by synth acceptance.
pub(super) fn active_rank(args: ActiveRankArgs, stdout: &mut impl Write) -> Result<()> {
    let command_started = Instant::now();
    let spec = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = VaeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.config.validate()?;
    if checkpoint_meta.config.synth.sample_rate != spec.sample_rate().get() {
        return Err(Error::validation(format!(
            "VAE checkpoint sample_rate {} must match experiment sample_rate {}",
            checkpoint_meta.config.synth.sample_rate,
            spec.sample_rate().get()
        )));
    }

    let energy_fraction = args
        .energy_fraction
        .unwrap_or_else(|| ActiveRankConfig::standard().energy_fraction());
    let active_rank_config = ActiveRankConfig::new(energy_fraction)?;
    let runtime = VaeActiveRankRuntime::new(args.backend.into(), args.batch_size);
    validate_vae_inference_backend(runtime.backend())?;
    let total_stride = NonZeroUsize::new(checkpoint_meta.config.encoder.total_stride())
        .expect("validated VAE encoder has positive total stride");
    let setup_seconds = command_started.elapsed().as_secs_f64();

    let input_started = Instant::now();
    let data = load_active_rank_data(&args, &spec, total_stride)?;
    let input_seconds = input_started.elapsed().as_secs_f64();

    let progress = StderrActiveRankProgress::new(
        data.windows(),
        args.backend.as_str(),
        runtime.batch_size().get(),
    );
    let report = analyze_trained_vae_active_rank_with_runtime_and_progress(
        VaeActiveRankSpec {
            checkpoint_dir: &args.checkpoint,
            recipe: &recipe,
            data: data.batches(),
            config: active_rank_config,
        },
        runtime,
        &progress,
    )?;
    let analysis_timings = progress.completed_timings()?;

    let artifact_started = Instant::now();
    write_json_artifact(&args.out, &report)?;
    let artifact_write_seconds = artifact_started.elapsed().as_secs_f64();

    let cli_report = build_active_rank_cli_report(ActiveRankCliReportInputs {
        args: &args,
        experiment: &spec,
        checkpoint_meta: &checkpoint_meta,
        runtime,
        data: &data,
        active_rank: &report,
        setup_seconds,
        input_seconds,
        analysis_timings,
        artifact_write_seconds,
        total_seconds: command_started.elapsed().as_secs_f64(),
    })?;
    write_json(stdout, &cli_report)
}

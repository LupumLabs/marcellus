use std::io::Write;

use helena::diffusion::GuidanceSchedule;
use helena::{ClipDuration, Error, GenerationParams, Result};
use helena_data::read_source_batch;
use helena_infer::GenerationPipeline;
use helena_train::{BuiltinGenerator, GenerateSpec, load_trained_generator};

use crate::commands::DiversityArgs;
use crate::commands::shared::{ResolvedContext, SeedGrid, resolve_bootstrap, write_json};

mod controls;
mod measurement;
mod report;

use controls::DiversityControls;
use measurement::{DiversityMeasurementSpec, measure_diversity};
use report::{DiversityReportSpec, diversity_report};

/// Score a trained generator's seed-diversity over a per-item condition grid.
///
/// The diversity axis of the objective bakeoff, the companion to `evaluate`'s
/// decoded-audio faithfulness axis. It reuses the same reload + pipeline boundary
/// ([`load_trained_generator`] owns the backend and verifies the recipe fingerprint),
/// then draws each manifest item's conditioning under a fixed [`Seed`] grid and scores
/// the grid in *latent space* (no reference audio): per-item [`sample_dispersion`] (the
/// mean-collapse probe) plus the pooled [`GenerationDiagnostics`] decomposition into
/// within-condition sampler diversity and between-condition controllability.
pub(super) fn diversity(args: DiversityArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    if ctx.manifest.items().is_empty() {
        return Err(Error::validation("manifest has no items to evaluate"));
    }

    let controls = DiversityControls::resolve(&args)?;

    // Resolve the bootstrap up front so an invalid --confidence fails before any
    // generation work, not after.
    let (bootstrap, bootstrap_report) = resolve_bootstrap(
        args.bootstrap_resamples,
        args.confidence,
        args.bootstrap_seed,
    )?;

    let time_base = ctx.time_base();
    let latent_hz = time_base.frames_per_second() as f32;
    let latent_dim = ctx.codec.latent_dim();
    let cond_dim = ctx.cond_dim();

    // Resolve the same recipe the run trained so the reload rebuilds an
    // identically-shaped skeleton for the saved weights.
    let recipe = BuiltinGenerator::from_config(
        ctx.spec.generator(),
        latent_dim,
        cond_dim,
        ctx.spec.training(),
    )?;
    let generator = load_trained_generator(GenerateSpec {
        generator: &recipe,
        checkpoint_dir: &args.checkpoint,
        recipe: &ctx.recipe_fingerprint,
        time_base,
        steps: controls.steps(),
        guidance: GuidanceSchedule::Constant,
    })?;
    let pipeline = GenerationPipeline::new(ctx.encoder, generator, ctx.codec);

    let source = read_source_batch(&ctx.manifest, &ctx.root)?;

    let seeds = SeedGrid::new(args.base_seed, controls.seed_count())?;
    let duration = ClipDuration::new(args.duration.unwrap_or(ctx.spec.clip_duration_seconds()))?;
    let params = GenerationParams {
        duration,
        seed: seeds.base_policy(ctx.spec.generation().temperature()),
        guidance: ctx.spec.generation().guidance(),
    };
    let measurements = measure_diversity(
        &pipeline,
        &source,
        DiversityMeasurementSpec {
            items: ctx.manifest.items(),
            cond_dim,
            seeds: &seeds,
            bootstrap: &bootstrap,
        },
        &params,
    )?;

    let report = diversity_report(DiversityReportSpec {
        project: ctx.spec.project().to_owned(),
        experiment_name: ctx.spec.experiment_name().to_owned(),
        generator_kind: recipe.kind(),
        latent_dim,
        cond_dim,
        latent_hz,
        controls,
        duration,
        seeds: seeds.values().collect(),
        checkpoint: &args.checkpoint,
        config_hash: ctx.config_fingerprint.to_string(),
        measurements,
        bootstrap: bootstrap_report,
    });
    write_json(stdout, &report)
}

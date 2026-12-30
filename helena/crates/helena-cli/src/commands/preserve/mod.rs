use std::io::Write;

use helena::Result;
use helena::diffusion::GuidanceSchedule;
use helena_data::read_source_batch;
use helena_infer::GenerationPipeline;
use helena_train::{BuiltinGenerator, GenerateSpec, load_trained_generator};

use crate::commands::PreserveArgs;
use crate::commands::shared::{ResolvedContext, write_json};

mod generation;
mod latent;
mod limits;
mod measurement;
mod report;

use generation::{preserve_generation_params, preserve_steps};
use limits::{PreserveControlDim, PreserveItemCount, PreserveNeighbors};
use measurement::{PreservationMeasurementSpec, measure_preservation};
use report::{PreserveReportSpec, preserve_report};

/// Score whether a trained generator's output preserves structure from the source
/// data (PRD §16.1 Q2, §16.2 / §15.4 data preservation).
///
/// The structure-preservation axis of the objective bakeoff, the companion to
/// `evaluate` (decoded-audio faithfulness), `diversity` (seed diversity), and `sweep`
/// (controllability). It reuses the same reload boundary ([`load_trained_generator`]
/// owns the backend and verifies the recipe fingerprint), generates one latent per
/// manifest item under a *shared* seed, and scores two reads entirely in latent space
/// (no decode, no reference): a [`CorrelationPreservation`] of one chosen `z_global`
/// dimension against the generated latent's mean, and a [`NeighborhoodPreservation`]
/// `k`-NN overlap between the conditioning and generated-latent spaces.
pub(super) fn preserve(args: PreserveArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    let item_count = PreserveItemCount::new(ctx.manifest.items().len())?;

    let time_base = ctx.time_base();
    let latent_hz = time_base.frames_per_second() as f32;
    let latent_dim = ctx.codec.latent_dim();
    let cond_dim = ctx.cond_dim();

    let control_dim = PreserveControlDim::new(args.control_dim, cond_dim)?;
    let neighbors = PreserveNeighbors::resolve(args.neighbors, item_count)?;

    // Resolve the same recipe the run trained so the reload rebuilds an
    // identically-shaped skeleton for the saved weights.
    let recipe = BuiltinGenerator::from_config(
        ctx.spec.generator(),
        latent_dim,
        cond_dim,
        ctx.spec.training(),
    )?;
    let steps = preserve_steps(&args);

    let generator = load_trained_generator(GenerateSpec {
        generator: &recipe,
        checkpoint_dir: &args.checkpoint,
        recipe: &ctx.recipe_fingerprint,
        time_base,
        steps,
        guidance: GuidanceSchedule::Constant,
    })?;
    let pipeline = GenerationPipeline::new(ctx.encoder, generator, ctx.codec);

    let source = read_source_batch(&ctx.manifest, &ctx.root)?;
    let params = preserve_generation_params(&args, &ctx.spec)?;
    let measurement_spec = PreservationMeasurementSpec {
        item_count,
        control_dim,
        neighbors,
        cond_dim,
        latent_dim,
    };
    let measurements = measure_preservation(&pipeline, &source, measurement_spec, &params)?;

    let report = preserve_report(PreserveReportSpec {
        project: ctx.spec.project().to_owned(),
        experiment_name: ctx.spec.experiment_name().to_owned(),
        generator_kind: recipe.kind(),
        latent_dim,
        cond_dim,
        latent_hz,
        steps,
        params: &params,
        seed: args.seed,
        control_dim,
        item_count,
        checkpoint: &args.checkpoint,
        config_hash: ctx.config_fingerprint.to_string(),
        measurements: &measurements,
    });
    write_json(stdout, &report)
}

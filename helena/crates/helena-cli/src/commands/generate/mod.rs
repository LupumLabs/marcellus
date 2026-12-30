use std::io::Write;

use helena::{ClipDuration, Error, GenerationParams, Result};
use helena_data::read_source_batch;
use helena_infer::GenerationPipeline;
use helena_train::{BuiltinGenerator, GenerateSpec, load_trained_generator};

use crate::commands::GenerateArgs;
use crate::commands::shared::{ResolvedContext, path_string, write_json};

mod controls;
mod export;
mod report;

use controls::GenerateControls;
pub(in crate::commands) use controls::resolve_seed_policy;
use export::{GenerateExportSpec, export_generated_items};
use report::{GenerateReportSpec, generate_report};

/// Generate audio for each manifest item with a trained generator.
///
/// The codec owns the latent canvas, so generated reports derive `latent_hz` and
/// `latent_dim` from the runtime codec rather than encoded target sidecars.
pub(super) fn generate(args: GenerateArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    if ctx.manifest.items().is_empty() {
        return Err(Error::validation("manifest has no items to generate from"));
    }

    let time_base = ctx.time_base();
    let latent_hz = time_base.frames_per_second() as f32;
    let latent_dim = ctx.codec.latent_dim();
    let cond_dim = ctx.cond_dim();

    let recipe = BuiltinGenerator::from_config(
        ctx.spec.generator(),
        latent_dim,
        cond_dim,
        ctx.spec.training(),
    )?;
    let controls = GenerateControls::resolve(
        &args,
        ctx.spec.generation().guidance(),
        ctx.spec.generation().temperature(),
        recipe.kind(),
    )?;

    let generator = load_trained_generator(GenerateSpec {
        generator: &recipe,
        checkpoint_dir: &args.checkpoint,
        recipe: &ctx.recipe_fingerprint,
        time_base,
        steps: controls.steps(),
        guidance: controls.guidance_schedule(),
    })?;
    let pipeline = GenerationPipeline::new(ctx.encoder, generator, ctx.codec);

    let source = read_source_batch(&ctx.manifest, &ctx.root)?;
    let duration = ClipDuration::new(args.duration.unwrap_or(ctx.spec.clip_duration_seconds()))?;
    let params = GenerationParams {
        duration,
        seed: controls.seed_policy(),
        guidance: controls.guidance_scale(),
    };

    let checkpoint = path_string(&args.checkpoint);
    let project = ctx.spec.project().to_owned();
    let run_id = ctx.spec.experiment_name().to_owned();
    let outputs = export_generated_items(
        &pipeline,
        &source,
        ctx.manifest.items(),
        &params,
        GenerateExportSpec {
            out_dir: &args.out,
            project: &project,
            run_id: &run_id,
            checkpoint: &checkpoint,
            config: ctx.config_fingerprint,
            guidance_schedule: controls.guidance_schedule(),
            cond_dim,
        },
    )?;

    let report = generate_report(GenerateReportSpec {
        project,
        experiment_name: run_id,
        generator_kind: recipe.kind(),
        latent_dim,
        cond_dim,
        latent_hz,
        controls,
        duration,
        checkpoint,
        output_dir: &args.out,
        config_hash: ctx.config_fingerprint.to_string(),
        outputs,
    });
    write_json(stdout, &report)
}

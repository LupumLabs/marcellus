use std::io::Write;

use helena::diffusion::GuidanceSchedule;
use helena::{ClipDuration, Error, GenerationParams, Result, SourceBatch};
use helena_data::read_source_batch;
use helena_infer::GenerationPipeline;
use helena_train::{BuiltinGenerator, GenerateSpec, load_trained_generator};

use crate::commands::EvaluateArgs;
use crate::commands::shared::{ResolvedContext, conditioning_width, resolve_bootstrap, write_json};

mod aggregate;
mod controls;
mod item;
mod report;
mod spectral;

use aggregate::EvaluateAggregateAccumulator;
use controls::EvaluateControls;
use item::{load_reference_audio, score_evaluated_item};
use report::{EvaluateReportSpec, evaluate_report};

/// Score a trained generator's decoded audio against the reference targets.
///
/// The scoring half of `train -> generate -> evaluate`: it reuses `generate`'s reload +
/// pipeline boundary ([`load_trained_generator`] owns the backend and verifies the
/// recipe fingerprint), generates a clip per manifest item, and measures it against
/// that item's reference audio. Two metric families, both host-side and deterministic:
/// time-domain quality ([`WaveformQuality`] + [`noise_floor`], the dependency-free
/// `EVAL-2` arm) and the MR-STFT generated-vs-reference distance ([`SpectralDistance`]
/// over the shared [`SpectralLadder`], the `helena-dsp`/`helena-eval` FFT arm). These
/// are the decoded-audio axes of the objective bakeoff.
pub(super) fn evaluate(args: EvaluateArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    if ctx.manifest.items().is_empty() {
        return Err(Error::validation("manifest has no items to evaluate"));
    }
    let controls = EvaluateControls::resolve(&args, ctx.spec.generation().temperature())?;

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
    // Resolve the bootstrap up front so an invalid --confidence fails before any
    // generation work, not after.
    let (bootstrap, bootstrap_report) = resolve_bootstrap(
        args.bootstrap_resamples,
        args.confidence,
        args.bootstrap_seed,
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

    // Read sources once, then reject an encoder whose z_global width disagrees
    // with the declared cond_dim before generating anything.
    let source = read_source_batch(&ctx.manifest, &ctx.root)?;
    if let Some(actual) = conditioning_width(&pipeline.encode(&source)?)
        && actual != cond_dim
    {
        return Err(Error::shape(vec![cond_dim], vec![actual]));
    }

    let duration = ClipDuration::new(args.duration.unwrap_or(ctx.spec.clip_duration_seconds()))?;
    let params = GenerationParams {
        duration,
        seed: controls.seed_policy(),
        guidance: ctx.spec.generation().guidance(),
    };

    let mut outputs = Vec::with_capacity(ctx.manifest.items().len());
    let mut aggregate = EvaluateAggregateAccumulator::standard();

    for (item_index, item) in ctx.manifest.items().iter().enumerate() {
        let reference = load_reference_audio(item, &ctx.root, ctx.spec.sample_rate())?;

        // One source item at a time: the generator consumes a single clip-level
        // conditioning row (per-item, like `generate`).
        let single = SourceBatch::new(vec![source.items()[item_index].clone()]);
        let generated = pipeline.generate(&single, &params)?;

        outputs.push(score_evaluated_item(
            item.id(),
            &reference,
            &generated,
            controls.noise_window(),
            &mut aggregate,
        )?);
    }

    let aggregate = aggregate.finish(&bootstrap)?;

    let report = evaluate_report(EvaluateReportSpec {
        project: ctx.spec.project().to_owned(),
        experiment_name: ctx.spec.experiment_name().to_owned(),
        generator_kind: recipe.kind(),
        latent_dim,
        cond_dim,
        latent_hz,
        controls,
        duration,
        checkpoint: &args.checkpoint,
        config_hash: ctx.config_fingerprint.to_string(),
        aggregate,
        outputs,
        bootstrap: bootstrap_report,
    });
    write_json(stdout, &report)
}

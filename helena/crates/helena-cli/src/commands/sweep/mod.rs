use std::io::Write;

use helena::diffusion::GuidanceSchedule;
use helena::eval::sweep_response;
use helena::{ClipDuration, Clocked, GenerationParams, Result};
use helena_data::BuiltinCodec;
use helena_train::{BuiltinGenerator, GenerateSpec, load_trained_generator};

use crate::commands::SweepArgs;
use crate::commands::shared::{SeedGrid, load_spec, write_json};

mod controls;
mod report;
mod synthetic;

use controls::SweepControls;
use report::{SweepReportSpec, sweep_report};
use synthetic::synthetic_sweep;

/// Score a trained generator's controllability response to editing one conditioning
/// dimension low->high.
///
/// The ordered-sweep axis of controllability ([`sweep_response`]), the companion to
/// `diversity`'s unordered between-condition spread. It resolves the config (no
/// manifest: the sweep synthesizes its own conditioning), reloads the checkpoint
/// ([`load_trained_generator`] owns the backend and verifies the recipe fingerprint),
/// then draws a *synthetic* `z_global` sweep (one chosen dimension stepped from
/// `--low` to `--high`, every other dimension held at zero) and scores it in *latent
/// space* (no reference, no decode).
pub(super) fn sweep(args: SweepArgs, stdout: &mut impl Write) -> Result<()> {
    let spec = load_spec(&args.config)?;

    // The codec sizes the latent canvas the generator emits; the sweep scores those
    // latents directly and never decodes, but the canvas shape must still be right.
    let codec = BuiltinCodec::from_config(spec.audio_codec(), spec.sample_rate())?;
    let time_base = codec.time_base();
    let latent_hz = time_base.frames_per_second() as f32;
    let latent_dim = codec.latent_dim();
    let cond_dim = spec.data_encoder().latent_dim().get();

    let controls = SweepControls::resolve(&args, cond_dim)?;

    // The generator was trained against this config; rebuilding the recipe so the
    // reload restores an identically-shaped skeleton. No encoder is resolved: the
    // sweep synthesizes its own conditioning rather than encoding dataset items.
    let recipe =
        BuiltinGenerator::from_config(spec.generator(), latent_dim, cond_dim, spec.training())?;
    let recipe_fingerprint = spec.recipe_fingerprint()?;
    let generator = load_trained_generator(GenerateSpec {
        generator: &recipe,
        checkpoint_dir: &args.checkpoint,
        recipe: &recipe_fingerprint,
        time_base,
        steps: controls.sampler_steps(),
        guidance: GuidanceSchedule::Constant,
    })?;

    let seeds = SeedGrid::new(args.base_seed, controls.seed_count())?;

    let sweep = synthetic_sweep(
        cond_dim,
        controls.axis(),
        controls.range(),
        controls.sweep_steps(),
    )?;
    let duration = ClipDuration::new(args.duration.unwrap_or(spec.clip_duration_seconds()))?;
    let params = GenerationParams {
        duration,
        seed: seeds.base_policy(spec.generation().temperature()),
        guidance: spec.generation().guidance(),
    };

    let curve = sweep_response(&generator, &sweep, seeds.as_slice(), &params)?;

    let report = sweep_report(SweepReportSpec {
        project: spec.project().to_owned(),
        experiment_name: spec.experiment_name().to_owned(),
        generator_kind: recipe.kind(),
        latent_dim,
        cond_dim,
        latent_hz,
        controls,
        duration,
        seeds: seeds.values().collect(),
        checkpoint: &args.checkpoint,
        config_hash: spec.config_fingerprint()?.to_string(),
        response: &curve,
    });
    write_json(stdout, &report)
}

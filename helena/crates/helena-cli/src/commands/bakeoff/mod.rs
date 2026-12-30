use std::io::Write;

use helena::{ClipDuration, Error, GenerationParams, Result};
use helena_train::{BakeoffSpec, BuiltinGenerator, run_bakeoff};

use crate::commands::BakeoffArgs;
use crate::commands::shared::{ResolvedContext, resolve_bootstrap, write_json};

mod controls;
mod report;
mod targets;

use controls::BakeoffControls;
use report::{BakeoffReportInputs, build_bakeoff_report};
use targets::bakeoff_targets;

/// Run the objective bakeoff's two decision metrics over a trained diffusion prior.
pub(super) fn bakeoff(args: BakeoffArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;

    if ctx.manifest.items().is_empty() {
        return Err(Error::validation("manifest has no items for the bakeoff"));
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
    if recipe.kind() == "mlp" {
        return Err(Error::Unsupported(format!(
            "the bakeoff requires a diffusion generator (diffusion or diffusion_mlp); the \
             checkpoint recipe is {:?}, which has no SNR-indexed denoiser to drive",
            recipe.kind()
        )));
    }

    let controls = BakeoffControls::resolve(&args)?;
    let targets = bakeoff_targets(&ctx, cond_dim)?;

    let duration = ClipDuration::new(args.duration.unwrap_or(ctx.spec.clip_duration_seconds()))?;
    let params = GenerationParams {
        duration,
        seed: controls
            .seeds
            .base_policy(ctx.spec.generation().temperature()),
        guidance: ctx.spec.generation().guidance(),
    };

    let (bootstrap, bootstrap_report) = resolve_bootstrap(
        args.bootstrap_resamples,
        args.confidence,
        args.bootstrap_seed,
    )?;

    let outcome = run_bakeoff(BakeoffSpec {
        generator: &recipe,
        checkpoint_dir: &args.checkpoint,
        recipe: &ctx.recipe_fingerprint,
        time_base,
        batches: &targets.item_batches,
        gammas: &controls.gammas,
        bins: controls.bins,
        snr_seed: args.snr_seed,
        conditions: &targets.conditions,
        seeds: controls.seeds.as_slice(),
        params: &params,
        step_budgets: &controls.step_budgets,
        reference_steps: controls.reference_steps,
        bootstrap,
    })?;

    let report = build_bakeoff_report(BakeoffReportInputs {
        args: &args,
        ctx: &ctx,
        recipe: &recipe,
        controls,
        targets: &targets,
        outcome,
        latent_dim,
        cond_dim,
        latent_hz,
        duration_seconds: duration.seconds(),
        bootstrap: bootstrap_report,
    });
    write_json(stdout, &report)
}

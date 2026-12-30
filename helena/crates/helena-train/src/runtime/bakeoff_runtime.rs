use std::num::NonZeroUsize;
use std::path::Path;

use helena::eval::{ClusterBootstrap, ConfidenceInterval, PerSnrLossCurve, StepGapCurve};
use helena::{Conditioning, Error, GenerationParams, RecipeFingerprint, Result, Seed, TimeBase};
use helena_model::{Denoiser, MlpDenoiserConfig, UNetDenoiserConfig};

use crate::bakeoff::{DiffusionPrior, few_step_gap_curve, per_snr_loss_curve};
use crate::checkpoint::load_diffusion_prior;
use crate::generator::BuiltinGenerator;
use crate::trainer::TrainBatch;

/// A reload-and-drive of a trained diffusion prior for the objective bakeoff.
///
/// The bakeoff reads a *prior* (the raw denoiser), not a boxed sampler: the per-SNR
/// arm drives the denoiser directly across the SNR range and the few-step arm sweeps
/// the step budget itself, so neither fits the per-call [`GenerationParams`] surface
/// of a [`LatentGenerator<Continuous>`](helena::LatentGenerator). This spec carries
/// both arms' inputs; the `"mlp"` baseline has no SNR-indexed denoiser and is
/// rejected by [`run_bakeoff`].
pub struct BakeoffSpec<'a> {
    /// The resolved recipe (the same [`BuiltinGenerator`] the run trained).
    pub generator: &'a BuiltinGenerator,
    /// Checkpoint directory written by [`super::train`].
    pub checkpoint_dir: &'a Path,
    /// Expected recipe fingerprint, verified before any weights load (as
    /// [`super::GenerateSpec`]).
    pub recipe: &'a RecipeFingerprint,
    /// The codec latent clock (sample rate over stride); sizes the few-step sampler's canvas.
    pub time_base: TimeBase,
    /// Per-SNR arm: windowed targets grouped by conditioning item. `batches[i]` holds
    /// item `i`'s per-window target latents (one per segmentation window), all sharing
    /// that item's conditioning, so the uncertainty bootstrap clusters by item rather
    /// than by window (see [`per_snr_loss_curve`]).
    pub batches: &'a [Vec<TrainBatch>],
    /// Signal-variance points the per-SNR curve is binned over (should span `[0, 1]`).
    pub gammas: &'a [f32],
    /// Equal-width signal-variance bins of the per-SNR curve.
    pub bins: NonZeroUsize,
    /// Seed for the per-SNR Gaussian noise stream (one `eps` per batch).
    pub snr_seed: u64,
    /// Few-step arm: per-item clip conditioning.
    pub conditions: &'a [Conditioning],
    /// Few-step seed grid drawn per condition.
    pub seeds: &'a [Seed],
    /// Per-cell sampler draw knobs; `temperature` must be positive (see
    /// [`few_step_gap_curve`]). The per-cell seed is overridden from `seeds`.
    pub params: &'a GenerationParams,
    /// Candidate few-step budgets, each strictly less than `reference_steps`.
    pub step_budgets: &'a [NonZeroUsize],
    /// The converged many-step anchor the candidate gaps are measured against.
    pub reference_steps: NonZeroUsize,
    /// Clustered bootstrap applied to both reads, so every reported number carries a
    /// confidence interval read against item-to-item sampling noise (`EVAL-8`).
    pub bootstrap: ClusterBootstrap,
}

/// The two objective-bakeoff decision curves over one reloaded prior, each with the
/// clustered-bootstrap uncertainty of its reported numbers (`EVAL-8`).
pub struct BakeoffOutcome {
    /// Clean-target loss binned by signal variance (the H1 discriminator).
    pub per_snr: PerSnrLossCurve,
    /// Per-bin confidence interval of the binned loss (parallel to
    /// [`PerSnrLossCurve::bins`]; `None` for an empty bin).
    pub per_snr_intervals: Vec<Option<ConfidenceInterval>>,
    /// Few-step gap to the many-step reference at matched seeds.
    pub few_step: StepGapCurve,
    /// Per-budget confidence interval of the gap, paired with its budget and ordered to
    /// match [`StepGapCurve::gaps`].
    pub few_step_intervals: Vec<(NonZeroUsize, ConfidenceInterval)>,
}

/// Reload `spec.generator`'s prior and run both objective-bakeoff decision metrics.
///
/// The bakeoff counterpart to [`super::load_trained_generator`]: it dispatches the
/// recipe to the matching prior reloader ([`load_diffusion_prior`], which verifies
/// the recipe hash and dims), then drives the harness. The `"mlp"` baseline is
/// rejected up front: it is a point estimator with no SNR-indexed denoiser to
/// drive, so neither arm is defined for it.
pub fn run_bakeoff(spec: BakeoffSpec<'_>) -> Result<BakeoffOutcome> {
    let device = helena_model::cpu_device();
    match spec.generator {
        BuiltinGenerator::Mlp(_) => Err(Error::Unsupported(
            "the \"mlp\" baseline has no SNR-indexed denoiser to drive; the objective \
             bakeoff requires a diffusion generator (diffusion or diffusion_mlp)"
                .into(),
        )),
        BuiltinGenerator::Diffusion { backbone, .. } => {
            // A hand-built recipe may carry a backbone the resolver never
            // validated; fail closed before denoiser construction.
            backbone.validate()?;
            let (_, prior) = load_diffusion_prior::<UNetDenoiserConfig>(
                spec.checkpoint_dir,
                backbone,
                spec.recipe,
                spec.time_base,
                &device,
            )?;
            bakeoff_over_prior(&prior, &spec)
        }
        BuiltinGenerator::DiffusionMlp(config) => {
            let denoiser = MlpDenoiserConfig {
                latent_dim: config.latent_dim,
                cond_dim: config.cond_dim,
                time_dim: config.time_dim,
                hidden_dim: config.hidden_dim,
            };
            let (_, prior) = load_diffusion_prior::<MlpDenoiserConfig>(
                spec.checkpoint_dir,
                &denoiser,
                spec.recipe,
                spec.time_base,
                &device,
            )?;
            bakeoff_over_prior(&prior, &spec)
        }
    }
}

fn bakeoff_over_prior<D>(
    prior: &DiffusionPrior<D>,
    spec: &BakeoffSpec<'_>,
) -> Result<BakeoffOutcome>
where
    D: Denoiser + Clone,
{
    let (per_snr, per_snr_intervals) = per_snr_loss_curve::<D>(
        prior,
        spec.batches,
        spec.gammas,
        spec.bins,
        spec.snr_seed,
        &spec.bootstrap,
    )?;
    let (few_step, few_step_intervals) = few_step_gap_curve::<D>(
        prior,
        spec.conditions,
        spec.seeds,
        spec.params,
        spec.step_budgets,
        spec.reference_steps,
        &spec.bootstrap,
    )?;
    Ok(BakeoffOutcome {
        per_snr,
        per_snr_intervals,
        few_step,
        few_step_intervals,
    })
}

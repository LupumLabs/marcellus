//! The objective-bakeoff decision harness: drive a trained diffusion prior to
//! produce the two reads (roadmap EVAL-6; PRD §16.4;
//! `docs/lit-review/objective-design-scarce-data-latent-diffusion-prior.md`) that
//! make the A/B/C arm comparison decisive.
//!
//! [`helena::eval`] owns the *folds* ([`PerSnrLossCurve`], [`StepGapCurve`]): they
//! are total, deterministic, and Burn-free, so they score pre-computed
//! observations. This module is the *driving* half those folds cannot be. It
//! marshals a trained [`Denoiser`] across the device boundary to produce the
//! [`CleanTargetLoss`] set, and builds [`DiffusionGenerator`]s at varying step
//! budgets to produce the grids. Both are diffusion- and Burn-specific (the per-SNR
//! drive needs the raw denoiser; the step budget is a generator-construction
//! property, not a per-call [`GenerationParams`] field), which is exactly why they
//! live here and not in the backend-free core. The `helena bakeoff` CLI command is
//! the consumer; the integration test `tests/bakeoff_decision.rs` is the other.

use std::num::NonZeroUsize;

use burn::tensor::{Device, FloatDType, Tensor as BurnTensor, TensorData};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rand_distr::StandardNormal;

use helena::diffusion::{CosineSchedule, NoiseLevel};
use helena::eval::{
    CleanTargetLoss, ClusterBootstrap, ConfidenceInterval, PerSnrLossCurve, StepGapCurve,
    generate_grid, grid_cell_distances,
};
use helena::{
    Conditioning as CoreConditioning, Continuous, Error, GenerationParams, Latent, LatentNorm,
    Result, Seed, Tensor, TimeBase,
};
use helena_model::denoiser::validate_velocity;
use helena_model::{
    Conditioning, Denoiser, DiffusionGenerator, TemporalSource, clip_conditioning, temporal_source,
};

use crate::trainer::TrainBatch;

/// Upper bound on a per-SNR step's host/device buffers, mirroring the sampler's
/// (`sampler::generator`): a pathological target cannot drive an unbounded allocation.
const MAX_STEP_ELEMENTS: usize = 64 << 20;

/// A reloaded diffusion prior ready for the bakeoff harness to drive.
///
/// Bundles the trained [`Denoiser`] with the inputs a [`DiffusionGenerator`] is
/// built from (target normalization, noise schedule, latent rate). Both decision
/// metrics read off one of these: [`per_snr_loss_curve`] drives the denoiser
/// directly across the SNR range, and [`few_step_gap_curve`] builds samplers from it
/// at varying step budgets. The generic is the concrete denoiser type, so the
/// `Denoiser` relationship is enforced where a prior is consumed, not stored.
pub struct DiffusionPrior<D> {
    /// The trained v-prediction backbone.
    pub denoiser: D,
    /// Fitted target-space normalization (the space the denoiser trained in).
    pub normalization: LatentNorm,
    /// The noise schedule the prior trained under.
    pub schedule: CosineSchedule,
    /// The latent clock (sample rate over stride); sizes the sampler's latent canvas.
    pub time_base: TimeBase,
}

/// Drive a trained v-prediction denoiser across the SNR range and bin the
/// recovered-`x0` loss by signal variance (the scarce-data brief's H1 discriminator).
///
/// Requires an F32 inference device. Each velocity must preserve the input
/// shape, dtype and execution context.
///
/// `items` is grouped by *conditioning item*: `items[i]` holds item `i`'s windowed
/// targets (a clip segmented per `target_audio.segmentation`), all sharing that item's
/// conditioning. For each window's `(window, gamma)`: standardize the target into the
/// denoiser's trained space, diffuse it with a seeded Gaussian `eps` to `x_t`, predict
/// `v_hat`, recover `x0_hat`, and score one [`CleanTargetLoss`]. A single `eps` is
/// drawn per window (seeded by `seed`) and reused across `gammas`, so the curve is
/// reproducible and each gamma traces the same noise realization at a different SNR.
///
/// `gammas` should span `[0, 1]` so every bin of the returned [`PerSnrLossCurve`]
/// populates; the structural reads are eps-independent (at `gamma == 1` the noise
/// coefficient is zero, so the recovered `x0` is the input and the top bin's loss is
/// exactly zero regardless of `eps` or the velocity). An identity `prior`
/// normalization makes the curve reflect the objective alone.
///
/// This scores a *v-prediction* denoiser: it recovers `x0` from the predicted
/// velocity ([`CleanTargetLoss::from_velocity`]). An x0-prediction head (the
/// bakeoff's Arm C, `GEN-12`) emits the clean signal directly, so scoring it on the
/// same ruler needs the prediction parameterization threaded through
/// [`DiffusionPrior`] and a `from_estimate` branch here. The core fold is already
/// head-agnostic ([`CleanTargetLoss`] exposes both constructors); this driver is not
/// yet, by design, since the x0 head does not exist while Arm C stays gated.
///
/// Alongside the curve it returns one clustered-bootstrap [`ConfidenceInterval`] per
/// bin (parallel to [`PerSnrLossCurve::bins`], `None` for empty bins): the bootstrap
/// clusters by *conditioning item*, so all of a multi-window item's losses form one
/// cluster and the interval reads the bin mean against item-to-item, not
/// window-to-window, sampling noise ([`PerSnrLossCurve::bin_intervals`]).
pub fn per_snr_loss_curve<D>(
    prior: &DiffusionPrior<D>,
    items: &[Vec<TrainBatch>],
    gammas: &[f32],
    bins: NonZeroUsize,
    seed: u64,
    bootstrap: &ClusterBootstrap,
) -> Result<(PerSnrLossCurve, Vec<Option<ConfidenceInterval>>)>
where
    D: Denoiser,
{
    if items.is_empty() {
        return Err(Error::validation(
            "per-SNR curve needs at least one conditioning item",
        ));
    }
    if gammas.is_empty() {
        return Err(Error::validation("per-SNR curve needs at least one gamma"));
    }
    let (latent_dim, cond_dim, time_dim) = prior.denoiser.dims();
    // The prior's normalization must match the denoiser it was fitted with, or a
    // standardized target forwards at the wrong width (mirror DiffusionGenerator::new).
    // With this and `standardize`'s own width check, a target's width equals latent_dim.
    if prior.normalization.dim() != latent_dim {
        return Err(Error::shape(
            vec![latent_dim],
            vec![prior.normalization.dim()],
        ));
    }
    let step_width = latent_dim
        .checked_add(cond_dim)
        .and_then(|x| x.checked_add(time_dim))
        .ok_or_else(|| {
            Error::validation("denoiser dimensions (latent + cond + time) overflow usize")
        })?;
    prior.denoiser.validate_architecture()?;
    let device = prior.denoiser.device();
    if device.is_autodiff() || device.settings().float_dtype != FloatDType::F32 {
        return Err(Error::validation(
            "per-SNR evaluation requires an F32 device without autodiff",
        ));
    }
    prior.denoiser.validate_parameters(&device)?;
    crate::runtime::lock_f32_defaults(&device, "per-SNR evaluation")?;
    let mut rng = StdRng::seed_from_u64(seed);
    // One inner vector per conditioning item, concatenating every window's per-gamma
    // losses: the curve pools them and the bootstrap clusters by them. A clip that
    // segments into several windows is therefore one cluster, so correlated windows
    // cannot masquerade as independent conditioning items in the uncertainty.
    let mut losses_by_item = Vec::with_capacity(items.len());
    for (i, windows) in items.iter().enumerate() {
        if windows.is_empty() {
            return Err(Error::validation(format!(
                "per-SNR conditioning item {i} has no windows"
            )));
        }
        let mut item_losses = Vec::with_capacity(windows.len() * gammas.len());
        for batch in windows {
            // Score in the standardized space the denoiser trained in. The target is a
            // `Latent<Continuous>`: continuous by type and finite by `FrameSeq`
            // construction, so there is no token case to reject and no NaN scan needed.
            // `standardize` returns a `FrameSeq`; view it as the host `Tensor` the noise
            // level and the loss fold operate on.
            let x0 = prior
                .normalization
                .standardize(batch.target.repr())?
                .to_tensor();
            let frames = x0.shape()[0];
            if frames == 0 {
                return Err(Error::validation("per-SNR target has zero frames"));
            }
            if frames
                .checked_mul(step_width)
                .is_none_or(|n| n > MAX_STEP_ELEMENTS)
            {
                return Err(Error::validation(format!(
                    "per-SNR step input ({frames} x {step_width}) exceeds the maximum \
                     of {MAX_STEP_ELEMENTS} elements"
                )));
            }
            let cond = clip_conditioning(&batch.conditioning, cond_dim)?;
            // Marshal temporal cross-attention exactly as the sampler and trainer do, so
            // a cross-attention prior is scored with its z_temporal, not silently without.
            let temporal = resolve_temporal(&prior.denoiser, &batch.conditioning, frames)?;
            let eps = standard_normal(&mut rng, x0.shape())?;
            for &gamma in gammas {
                let level = NoiseLevel::from_signal_variance(gamma)?;
                let x_t = level.diffuse(&x0, &eps)?;
                let v_hat = predict_velocity(
                    &prior.denoiser,
                    &device,
                    &x_t,
                    level,
                    &cond,
                    temporal.as_ref(),
                )?;
                item_losses.push(CleanTargetLoss::from_velocity(level, &x_t, &v_hat, &x0)?);
            }
        }
        losses_by_item.push(item_losses);
    }
    // Pooling is order-independent, so the curve over the flattened losses is identical
    // however items group them; the grouping only carries cluster identity into the CI.
    let curve = PerSnrLossCurve::measure(&losses_by_item.concat(), bins)?;
    let intervals = PerSnrLossCurve::bin_intervals(&losses_by_item, bins, bootstrap)?;
    Ok((curve, intervals))
}

/// Build diffusion samplers at each candidate step budget plus a many-step
/// reference, draw a condition-by-seed grid from each, and score the few-step gap.
///
/// The denoiser is cloned per budget (a sampler owns its denoiser). `params` sets
/// the per-cell draw save the seed, which [`generate_grid`] overrides per cell.
/// `params.temperature` must be positive: at `temperature == 0` the sampler's initial
/// canvas is the zero vector for *every* seed (`initial_noise`), so the grid collapses
/// to one degenerate, non-stochastic trajectory and the gap would reflect that single
/// path rather than the seed-averaged few-step behavior this metric reports. It is
/// rejected up front, the way the per-SNR drive rejects a non-finite target, so a
/// degenerate measurement cannot masquerade as a result. At a fixed seed every chain
/// shares an initial-noise canvas (sized by the clip, not the step count), so the
/// returned [`StepGapCurve`] over `step_budgets` against the `reference_steps` anchor
/// isolates integration error.
///
/// Alongside the curve it returns one clustered-bootstrap [`ConfidenceInterval`] per
/// budget (paired with its budget, ascending to match [`StepGapCurve::gaps`]): each
/// condition is a cluster and its per-seed distances to the reference are the
/// observations ([`grid_cell_distances`]), so the gap is read against
/// condition-to-condition sampling noise.
pub fn few_step_gap_curve<D>(
    prior: &DiffusionPrior<D>,
    conditions: &[CoreConditioning],
    seeds: &[Seed],
    params: &GenerationParams,
    step_budgets: &[NonZeroUsize],
    reference_steps: NonZeroUsize,
    bootstrap: &ClusterBootstrap,
) -> Result<(StepGapCurve, Vec<(NonZeroUsize, ConfidenceInterval)>)>
where
    D: Denoiser + Clone,
{
    if conditions.is_empty() {
        return Err(Error::validation(
            "few-step gap needs at least one condition",
        ));
    }
    if seeds.is_empty() {
        return Err(Error::validation("few-step gap needs at least one seed"));
    }
    if step_budgets.is_empty() {
        return Err(Error::validation(
            "few-step gap needs at least one step budget",
        ));
    }
    // The reference is the converged anchor every candidate is measured against, so each
    // candidate must take strictly fewer steps. A budget == reference_steps reruns the
    // reference under identical seeds (a trivial zero gap that masquerades as
    // convergence); a budget > reference_steps inverts the comparison entirely.
    if let Some(&bad) = step_budgets.iter().find(|&&s| s >= reference_steps) {
        return Err(Error::validation(format!(
            "few-step budget {bad} must be strictly less than the reference \
             {reference_steps}; the reference is the converged anchor"
        )));
    }
    // A deterministic (temperature-free) policy zeroes the sampler's initial canvas for
    // every seed, so the grid collapses to one trajectory; the gap would then measure a
    // single non-stochastic path, not the seed-averaged few-step behavior. Require a
    // temperature-bearing policy (`SeedPolicy::Seeded`/`Entropy`, both strictly positive
    // by construction), the way the sampler's own temperature check does.
    if params.seed.temperature().is_none() {
        return Err(Error::validation(
            "few-step gap needs a positive-temperature seed policy so seeds diverge",
        ));
    }
    let grid_at = |steps: NonZeroUsize| -> Result<Vec<Vec<Latent<Continuous>>>> {
        let generator = DiffusionGenerator::<D>::new(
            prior.denoiser.clone(),
            prior.normalization.clone(),
            prior.schedule,
            prior.time_base,
            steps,
        )?;
        generate_grid(&generator, conditions, seeds, params)
    };
    let reference = grid_at(reference_steps)?;
    let mut candidate_grids = Vec::with_capacity(step_budgets.len());
    for &steps in step_budgets {
        candidate_grids.push((steps, grid_at(steps)?));
    }
    let candidates: Vec<(NonZeroUsize, &[Vec<Latent<Continuous>>])> = candidate_grids
        .iter()
        .map(|(steps, grid)| (*steps, grid.as_slice()))
        .collect();
    // `measure` validates alignment and duplicate budgets and sorts by budget; do it
    // first so a malformed sweep fails before any bootstrap work.
    let curve = StepGapCurve::measure(reference_steps, &reference, &candidates)?;
    let mut intervals = Vec::with_capacity(candidate_grids.len());
    for (steps, grid) in &candidate_grids {
        // Per-condition clusters of per-seed distances to the reference. The gap is
        // their pooled (per-cell) mean, so the pooled-mean bootstrap brackets that exact
        // number; like the per-SNR arm, the clustering reads it against condition-to-
        // condition noise. Seed budgets are equal across conditions, so this coincides
        // with the equal-weight statistic, but `measure_pooled` keeps it centered on the
        // pooled gap unconditionally.
        let clusters = grid_cell_distances(&reference, grid)?;
        intervals.push((*steps, bootstrap.measure_pooled(&clusters)?));
    }
    intervals.sort_by_key(|(steps, _)| *steps);
    Ok((curve, intervals))
}

/// Resolve and validate a batch's temporal cross-attention sequence against the
/// backbone, mirroring the sampler's conditioning path (`sampler::generator`):
/// extract `z_temporal` when the backbone cross-attends, reject it when the backbone
/// cannot consume it (never silently drop conditioning), and bound the attention
/// workload. `frames` is the query-canvas length the budget check uses.
fn resolve_temporal<D>(
    denoiser: &D,
    conditioning: &CoreConditioning,
    frames: usize,
) -> Result<Option<TemporalSource>>
where
    D: Denoiser,
{
    let temporal = match denoiser.temporal_dim() {
        Some(dim) => temporal_source(conditioning, dim)?,
        None if conditioning.temporal().is_some() => {
            return Err(Error::Unsupported(
                "z_temporal was provided but this backbone has no cross-attention".into(),
            ));
        }
        None => None,
    };
    if let Some(t) = &temporal {
        denoiser.check_attention_budget(frames, t.steps())?;
    }
    Ok(temporal)
}

/// Predict `v_hat` for `x_t` at `level`, marshalling host tensors across the device
/// boundary. `cond` is the `[cond_dim]` clip vector, broadcast across `x_t`'s frames;
/// `temporal`, when present, is attached for cross-attention (the shape the sampler
/// and trainer also feed).
fn predict_velocity<D>(
    denoiser: &D,
    device: &Device,
    x_t: &Tensor,
    level: NoiseLevel,
    cond: &[f32],
    temporal: Option<&TemporalSource>,
) -> Result<Tensor>
where
    D: Denoiser,
{
    let &[frames, latent_dim] = x_t.shape() else {
        return Err(Error::validation(
            "per-SNR denoiser input must have shape [frames, latent_dim]",
        ));
    };
    let expected = [frames, latent_dim];
    let cond_rows: Vec<f32> = (0..frames).flat_map(|_| cond.iter().copied()).collect();
    let cond_dev =
        BurnTensor::<2>::from_data(TensorData::new(cond_rows, [frames, cond.len()]), device);
    let x_dev = BurnTensor::<2>::from_data(TensorData::new(x_t.data().to_vec(), expected), device);
    let mut conditioning = Conditioning::clip(cond_dev);
    if let Some(t) = temporal {
        conditioning = conditioning.with_temporal(t.to_device(device));
    }
    let v_dev = denoiser.forward(x_dev, level, conditioning)?;
    validate_velocity(&v_dev, expected, device)?;
    let data = v_dev
        .try_into_data()
        .map_err(|e| Error::validation(format!("per-SNR velocity readback failed: {e}")))?
        .try_into_vec::<f32>()
        .map_err(|e| Error::validation(format!("per-SNR velocity conversion failed: {e}")))?;
    Tensor::new(expected, data)
}

/// A host tensor of i.i.d. standard-normal values shaped to `shape`.
fn standard_normal(rng: &mut StdRng, shape: &[usize]) -> Result<Tensor> {
    let n: usize = shape.iter().product();
    let values: Vec<f32> = (0..n)
        .map(|_| rng.sample::<f32, _>(StandardNormal))
        .collect();
    Tensor::new(shape.to_vec(), values)
}

#[cfg(test)]
mod tests;

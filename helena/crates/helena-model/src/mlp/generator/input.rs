use burn::tensor::Device;
use burn::tensor::{Tensor, TensorData};

use helena::{Conditioning, Error, GuidanceScale, Result, SeedPolicy};

use crate::denoiser::TemporalConditioning;

/// Upper bound on latent frames per `generate`.
const MAX_LATENT_FRAMES: usize = 1 << 20;

/// Upper bound on the host input allocation.
const MAX_INPUT_ELEMENTS: usize = 64 << 20;

/// Upper bound on a temporal conditioning sequence's host buffer.
const MAX_TEMPORAL_ELEMENTS: usize = 16 << 20;

/// Build `[frames, cond.len() + 1]`: repeated conditioning plus normalized time.
pub fn time_conditioned_input(cond: &[f32], frames: usize) -> Result<Vec<f32>> {
    let row = cond.len() + 1;
    if frames == 0 {
        return Err(Error::validation(
            "conditioned input requires at least one frame",
        ));
    }
    let capacity = frames
        .checked_mul(row)
        .filter(|&n| n <= MAX_INPUT_ELEMENTS)
        .ok_or_else(|| {
            Error::validation(format!(
                "conditioned input ({frames} x {row}) exceeds the maximum of \
                 {MAX_INPUT_ELEMENTS} elements"
            ))
        })?;
    let mut input = Vec::with_capacity(capacity);
    for frame in 0..frames {
        input.extend_from_slice(cond);
        input.push(frame as f32 / frames as f32);
    }
    Ok(input)
}

/// Extract and validate one clip's `z_global` conditioning vector from the typed
/// [`Conditioning`] slot.
///
/// The [`GlobalLatent`](helena::GlobalLatent) slot is rank-2 `[items, dim]` by
/// construction (finiteness and `dim ≥ 1` are its invariants), so this only
/// checks single-item generation and the width, not rank or NaNs.
pub fn conditioning_vector(c: &Conditioning, cond_dim: usize) -> Result<Vec<f32>> {
    let z = c
        .global()
        .ok_or_else(|| Error::validation("conditioning requires z_global"))?;
    if z.items() != 1 {
        return Err(Error::Unsupported(format!(
            "batch generation: z_global has {} items; process one at a time",
            z.items()
        )));
    }
    if z.dim() != cond_dim {
        return Err(Error::shape(vec![1, cond_dim], vec![1, z.dim()]));
    }
    Ok(z.tensor().data()[..cond_dim].to_vec())
}

/// Clip-level conditioning for a backbone whose clip width is `cond_dim`.
///
/// `cond_dim == 0` means the backbone takes no clip channel (any conditioning
/// rides the temporal cross-attention path): the result is empty, and a present
/// `z_global` is rejected rather than silently ignored. Otherwise this defers to
/// [`conditioning_vector`], which requires `z_global`. Use this at backbones that
/// support a `cond_dim == 0` configuration; `conditioning_vector` stays the
/// strict extractor for clip-only backbones.
pub fn clip_conditioning(c: &Conditioning, cond_dim: usize) -> Result<Vec<f32>> {
    if cond_dim == 0 {
        if c.global().is_some() {
            return Err(Error::Unsupported(
                "z_global was provided but this backbone takes no clip conditioning (cond_dim == 0)"
                    .into(),
            ));
        }
        return Ok(Vec::new());
    }
    conditioning_vector(c, cond_dim)
}

/// One clip's temporal conditioning sequence, validated against a backbone's
/// expected source-step width and ready for device transfer.
pub struct TemporalSource {
    features: Vec<f32>,
    steps: usize,
    source_dim: usize,
    mask: Option<Vec<f32>>,
}

impl TemporalSource {
    /// Number of source steps the backbone will attend over.
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// Project onto `device` as the denoiser's [`TemporalConditioning`] input. The
    /// per-step boolean mask is converted to a `0.0/1.0` float mask here — the
    /// device edge — matching the `TemporalConditioning` contract (nonzero = valid).
    pub fn to_device(&self, device: &Device) -> TemporalConditioning {
        let features = Tensor::<2>::from_data(
            TensorData::new(self.features.clone(), [self.steps, self.source_dim]),
            device,
        );
        let mask = self
            .mask
            .as_ref()
            .map(|m| Tensor::<1>::from_data(TensorData::new(m.clone(), [self.steps]), device));
        TemporalConditioning { features, mask }
    }
}

/// Extract and validate one clip's `z_temporal` sequence for a backbone whose
/// cross-attention expects `source_dim`-wide steps.
///
/// Returns `Ok(None)` when no temporal sequence is present, so a clip-level-only
/// dataset drives a cross-attention backbone unconditionally on that axis. The
/// typed [`TemporalLatent`](helena::TemporalLatent) slot carries its own
/// `[steps, channels]` rank, finiteness, and (per-step boolean) mask invariants —
/// the mask length is tied to `steps` at construction — so this only checks the
/// width, the step-count budget, and that at least one step is unmasked.
pub fn temporal_source(c: &Conditioning, source_dim: usize) -> Result<Option<TemporalSource>> {
    let Some(z) = c.temporal() else {
        return Ok(None);
    };
    let steps = z.steps();
    let width = z.channels();
    if width != source_dim {
        return Err(Error::shape(vec![steps, source_dim], vec![steps, width]));
    }
    if steps == 0 {
        return Err(Error::validation("z_temporal must have at least one step"));
    }
    if steps
        .checked_mul(source_dim)
        .is_none_or(|n| n > MAX_TEMPORAL_ELEMENTS)
    {
        return Err(Error::validation(format!(
            "z_temporal ({steps} x {source_dim}) exceeds the maximum of \
             {MAX_TEMPORAL_ELEMENTS} elements"
        )));
    }
    let features = z.features().data()[..steps * source_dim].to_vec();

    // The mask is a per-step `Vec<bool>` on the core type, length-tied to `steps`;
    // convert to a float mask here at the host edge (device conversion happens in
    // `TemporalSource::to_device`). At least one step must remain valid.
    let mask = match z.mask() {
        None => None,
        Some(m) => {
            let steps_mask = m.steps();
            if !steps_mask.iter().any(|&valid| valid) {
                return Err(Error::validation(
                    "conditioning mask excludes every step; at least one must be valid",
                ));
            }
            Some(
                steps_mask
                    .iter()
                    .map(|&valid| if valid { 1.0 } else { 0.0 })
                    .collect(),
            )
        }
    };

    Ok(Some(TemporalSource {
        features,
        steps,
        source_dim,
        mask,
    }))
}

/// Number of latent frames for a clip [`duration`](helena::ClipDuration) in
/// seconds at `latent_hz`. Duration is a validated positive-finite newtype at the
/// boundary, so only the derived frame count needs guarding here.
pub(crate) fn frame_count(duration_seconds: f32, latent_hz: f32) -> Result<usize> {
    if !latent_hz.is_finite() || latent_hz <= 0.0 {
        return Err(Error::validation(format!(
            "latent_hz must be finite and positive, got {latent_hz}"
        )));
    }
    let frames = (f64::from(duration_seconds) * f64::from(latent_hz)).round();
    if frames > MAX_LATENT_FRAMES as f64 {
        return Err(Error::validation(format!(
            "requested {frames} latent frames exceeds the maximum of {MAX_LATENT_FRAMES}"
        )));
    }
    Ok((frames as usize).max(1))
}

/// The `(seed, temperature)` a [`SeedPolicy`] resolves to for the stochastic
/// generation head, matching the old `(Option<u64>, f32)` semantics exactly:
///
/// * [`SeedPolicy::Deterministic`] ⇒ `(None, 0.0)` — a zero-temperature canvas
///   with no RNG draw (the deterministic, replayable baseline).
/// * [`SeedPolicy::Seeded`] ⇒ `(Some(seed), temperature)` — a seeded `StdRng`
///   scaled by the temperature.
/// * [`SeedPolicy::Entropy`] ⇒ `(None, temperature)` — OS entropy, scaled by the
///   temperature.
///
/// `(None, 0.0)` and `(None, temperature)` are distinguished by the temperature:
/// the noise samplers treat temperature `0.0` as the deterministic zero canvas
/// regardless of seed, so the deterministic policy never draws entropy.
pub(crate) fn seed_and_temperature(seed: &SeedPolicy) -> (Option<u64>, f32) {
    match seed {
        SeedPolicy::Deterministic => (None, 0.0),
        SeedPolicy::Seeded { seed, temperature } => (Some(seed.0), temperature.get()),
        SeedPolicy::Entropy { temperature } => (None, temperature.get()),
    }
}

/// The guidance scale as a plain `f32` from the validated [`GuidanceScale`] newtype
/// (finite, non-negative by construction).
pub(crate) fn guidance_scale(guidance: GuidanceScale) -> f32 {
    guidance.get()
}

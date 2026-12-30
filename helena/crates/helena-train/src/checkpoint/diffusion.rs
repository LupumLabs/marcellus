use std::io::Write as _;
use std::num::NonZeroUsize;
use std::path::Path;

use burn::module::{Module, ModuleVisitor, Param};
use burn::tensor::{DType, Device, FloatDType, Tensor};
use helena::diffusion::{CosineSchedule, GuidanceSchedule};
use helena::{
    Error, LatentNorm, RecipeFingerprint, Result, SchemaVersion, SidecarEnvelope, TimeBase,
};
use helena_model::checkpoint::stage_weights;
use helena_model::weights::load_denoiser_weights;
use helena_model::{CheckpointMeta, Denoiser, DenoiserConfig};
use serde::{Deserialize, Serialize};

use crate::bakeoff::DiffusionPrior;

/// Filename of the diffusion metadata sidecar inside a checkpoint directory.
pub const DIFFUSION_META_FILE: &str = "diffusion-checkpoint.json";

/// Schema version stamped on diffusion checkpoint sidecars. `2` under the
/// refoundation, matching the model crate's [`SIDECAR_SCHEMA`](helena_model::SIDECAR_SCHEMA):
/// pre-refoundation sidecars (unversioned, positional weights, bare hash string) are
/// explicitly *not* loadable — [`SidecarEnvelope::decode_slice`] names a version
/// mismatch as an error rather than back-filling defaults.
pub const DIFFUSION_SIDECAR_SCHEMA: SchemaVersion = SchemaVersion(2);

/// Metadata describing one saved diffusion checkpoint.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DiffusionCheckpointMeta {
    /// Run/step/recipe-fingerprint provenance and the weights-blob filename.
    pub provenance: CheckpointMeta,
    /// Recorded denoiser widths. The latent/cond/time split is not recoverable
    /// from the raw input width alone.
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub time_dim: usize,
    /// Fitted target-space transform.
    pub normalization: LatentNorm,
    /// Noise schedule used by the prior.
    pub schedule: CosineSchedule,
}

impl DiffusionCheckpointMeta {
    /// Save denoiser weights and publish the diffusion sidecar last.
    ///
    /// The commit ordering is load-bearing (A6/A7): the keyed weights blob is fully
    /// staged and fsynced via [`stage_weights`] and committed *before* the versioned
    /// sidecar that names it is written, so a reader that sees the sidecar always
    /// finds a complete blob beside it. `denoiser` is any Burn [`Module`], the keyed
    /// [`weights`](helena_model::weights) format checks exact coverage on reload (the
    /// old `PlainWeights` marker is gone).
    pub fn save_denoiser<D>(
        dir: impl AsRef<Path>,
        denoiser: &D,
        normalization: &LatentNorm,
        schedule: CosineSchedule,
        run_id: impl Into<String>,
        step: u64,
        recipe: RecipeFingerprint,
    ) -> Result<Self>
    where
        D: Denoiser + Module,
    {
        let (latent_dim, cond_dim, time_dim) = denoiser.dims();
        if normalization.dim() != latent_dim {
            return Err(Error::shape(vec![latent_dim], vec![normalization.dim()]));
        }
        denoiser.validate_for_save()?;
        let dir = dir.as_ref();
        std::fs::create_dir_all(dir)?;
        let weights_file = stage_weights(dir, denoiser, step)?;
        let provenance = CheckpointMeta::new(run_id, step, recipe, weights_file)?;
        let meta = Self {
            provenance,
            latent_dim,
            cond_dim,
            time_dim,
            normalization: normalization.clone(),
            schedule,
        };
        meta.save(dir.join(DIFFUSION_META_FILE))?;
        Ok(meta)
    }

    /// Atomically write this sidecar in its versioned [`SidecarEnvelope`],
    /// through the rim's one durability vocabulary ([`helena_io::write_atomic`]).
    pub fn save(&self, path: impl AsRef<Path>) -> Result<()> {
        let bytes = SidecarEnvelope::encode(DIFFUSION_SIDECAR_SCHEMA, self)?;
        helena_io::write_atomic(path, |file| file.write_all(&bytes))
            .map_err(|e| Error::Checkpoint(format!("diffusion sidecar write failed: {e}")))
    }

    /// Load the diffusion sidecar from a checkpoint directory, demanding
    /// `DIFFUSION_SIDECAR_SCHEMA`.
    ///
    /// A pre-refoundation sidecar (unversioned, or a different schema) is rejected
    /// with [`Error::Checkpoint`] rather than back-filled. The read is *bounded* at
    /// [`MAX_SIDECAR_BYTES`](helena_model::MAX_SIDECAR_BYTES): a file past the cap is
    /// refused at the reload trust boundary before its payload is allocated (the same
    /// guard the model crate's sidecars use).
    pub fn load_from_dir(dir: impl AsRef<Path>) -> Result<Self> {
        let path = dir.as_ref().join(DIFFUSION_META_FILE);
        let bytes = helena_io::read_bounded(&path, helena_model::MAX_SIDECAR_BYTES)
            .map_err(|e| Error::Checkpoint(format!("diffusion sidecar read failed: {e}")))?;
        SidecarEnvelope::decode_slice(&bytes, DIFFUSION_SIDECAR_SCHEMA)
    }
}

// Denoiser::device can materialize the first weight. Inspect each lazy
// destination instead, including late leaves on a different autodiff context.
struct Destinations<'a> {
    device: &'a Device,
    compatible: bool,
}

impl ModuleVisitor for Destinations<'_> {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        self.compatible &= helena_model::same_execution_device(&param.lazy_device(), self.device);
    }
}

fn validate_denoiser_placement(denoiser: &(impl Denoiser + Module), device: &Device) -> Result<()> {
    if !helena_model::same_execution_device(&denoiser.device(), device) {
        return Err(Error::validation(
            "diffusion denoiser does not match the requested device or autodiff mode",
        ));
    }
    helena_model::validate_module_placement(denoiser, device, DType::F32)?;
    // The config also owns frozen tensors outside Burn's parameter visitor.
    denoiser.validate_parameters(device)
}

/// Rehydrate the trained prior (denoiser + normalization + schedule + latent clock)
/// from a checkpoint directory on the requested F32 execution device.
///
/// `expected_recipe` is verified against the checkpoint provenance before any
/// weights load (A6). The recorded `(latent, cond, time)` dims and the loaded
/// weights only catch architecture changes that alter tensor shapes; the recipe
/// check is what rejects shape-invariant mismatches such as `attn_heads` or
/// `norm_groups` that would otherwise rebuild a silently-divergent skeleton.
///
/// This is the half [`load_diffusion_generator`] and the objective bakeoff share:
/// the sampler wraps the returned [`DiffusionPrior`] with the inference-time `steps`
/// and `guidance` knobs, while the bakeoff drives the raw denoiser across the SNR
/// range and sweeps the step budget itself. The latent [`TimeBase`] is recorded on
/// the prior but only validated where a sampler consumes it (the per-SNR drive does
/// not need it).
pub fn load_diffusion_prior<C>(
    dir: impl AsRef<Path>,
    config: &C,
    expected_recipe: &RecipeFingerprint,
    time_base: TimeBase,
    device: &Device,
) -> Result<(DiffusionCheckpointMeta, DiffusionPrior<C::Denoiser>)>
where
    C: DenoiserConfig,
{
    let dir = dir.as_ref();
    let meta = DiffusionCheckpointMeta::load_from_dir(dir)?;
    meta.provenance.verify_recipe(expected_recipe)?;

    let recorded = (meta.latent_dim, meta.cond_dim, meta.time_dim);
    let requested = config.dims();
    if recorded != requested {
        return Err(Error::Checkpoint(format!(
            "denoiser dims in config (latent {}, cond {}, time {}) do not match the \
             checkpoint (latent {}, cond {}, time {})",
            requested.0, requested.1, requested.2, recorded.0, recorded.1, recorded.2
        )));
    }

    let weights = meta.provenance.resolve_weights(dir)?;
    if device.settings().float_dtype != FloatDType::F32 {
        return Err(Error::validation(
            "diffusion prior reload requires an F32 device",
        ));
    }
    let skeleton = config.build_denoiser(device);
    skeleton.validate_architecture()?;
    let mut destinations = Destinations {
        device,
        compatible: true,
    };
    skeleton.visit(&mut destinations);
    if !destinations.compatible {
        return Err(Error::validation(
            "diffusion parameter does not match the requested device or autodiff mode",
        ));
    }
    let denoiser = load_denoiser_weights(skeleton, &weights)?;
    // Full validation can materialize parameters. Defer it until the bounded
    // payload and the entire keyed inventory have been checked.
    validate_denoiser_placement(&denoiser, device)?;
    crate::runtime::lock_f32_defaults(device, "diffusion prior reload")?;
    let prior = DiffusionPrior {
        denoiser,
        normalization: meta.normalization.clone(),
        schedule: meta.schedule,
        time_base,
    };
    Ok((meta, prior))
}

/// Rehydrate a diffusion generator from a checkpoint directory.
///
/// Reloads the prior via [`load_diffusion_prior`] (which owns the recipe and dims
/// checks), then wraps it in a sampler with the inference-time knobs.
///
/// `steps` and `guidance` are inference-time knobs, deliberately *not* part of the
/// verified recipe: they shape sampling, not the trained weights, so varying them
/// must never reject a checkpoint (the `steps` precedent the schedule mirrors).
pub fn load_diffusion_generator<C>(
    dir: impl AsRef<Path>,
    config: &C,
    expected_recipe: &RecipeFingerprint,
    time_base: TimeBase,
    steps: NonZeroUsize,
    guidance: GuidanceSchedule,
    device: &Device,
) -> Result<(
    DiffusionCheckpointMeta,
    helena_model::DiffusionGenerator<C::Denoiser>,
)>
where
    C: DenoiserConfig,
{
    let (meta, prior) = load_diffusion_prior::<C>(dir, config, expected_recipe, time_base, device)?;
    let generator = helena_model::DiffusionGenerator::new(
        prior.denoiser,
        prior.normalization,
        prior.schedule,
        prior.time_base,
        steps,
    )?
    .with_guidance(guidance);
    Ok((meta, generator))
}

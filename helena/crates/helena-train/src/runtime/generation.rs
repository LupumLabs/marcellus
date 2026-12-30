use std::num::NonZeroUsize;
use std::path::Path;

use helena::diffusion::GuidanceSchedule;
use helena::{Continuous, LatentGenerator, RecipeFingerprint, Result, TimeBase};
use helena_model::{MlpDenoiserConfig, MlpGeneratorConfig, UNetDenoiserConfig};

use crate::checkpoint::{load_diffusion_generator, load_generator};
use crate::generator::BuiltinGenerator;

/// A reload of a trained generator for inference on the default CPU backend.
pub struct GenerateSpec<'a> {
    /// The resolved recipe (the same [`BuiltinGenerator`] the run trained),
    /// re-resolved from config to rebuild the skeleton the weights load into.
    pub generator: &'a BuiltinGenerator,
    /// Checkpoint directory written by [`super::train`].
    pub checkpoint_dir: &'a Path,
    /// Expected recipe hash (the training-determining config fields), verified
    /// against the checkpoint's recorded recipe hash before any weights load
    /// (`REPRO-7`, GEN-14). Inference-only `generation.*` knobs are excluded, so
    /// changing them never rejects a checkpoint; the full-config provenance hash
    /// belongs to the generation artifact, not this gate.
    pub recipe: &'a RecipeFingerprint,
    /// The codec latent clock (sample rate over stride); sizes the diffusion
    /// sampler's latent canvas and the baseline generator's frame count.
    pub time_base: TimeBase,
    /// Diffusion sampler step budget. Ignored by the `"mlp"` baseline, which does
    /// not iterate.
    pub steps: NonZeroUsize,
    /// Classifier-free guidance schedule applied over the sampling chain. An
    /// inference-time knob like [`steps`](Self::steps): sourced outside the
    /// verified recipe hash, so changing it never rejects a checkpoint. Ignored by
    /// the `"mlp"` baseline. Defaults to [`GuidanceSchedule::Constant`] (the run's
    /// `guidance_scale` at every level, the pre-scheduling behavior).
    pub guidance: GuidanceSchedule,
}

/// Reload `spec.generator` from its checkpoint into a ready generator.
///
/// The inverse of [`super::train`]: it dispatches the recipe to the matching
/// config-hash-verified reloader and boxes the result, so the concrete inference
/// backend stays inside this crate.
///
/// - `"mlp"` -> [`load_generator`] (the L2 baseline);
/// - `"diffusion"` -> [`load_diffusion_generator`] over the U-Net backbone;
/// - `"diffusion_mlp"` -> [`load_diffusion_generator`] over the MLP denoiser.
///
/// The skeleton is rebuilt from the same resolved config the run trained, so the
/// saved weights load into an identically-shaped model; the `recipe_hash` check
/// (and, on the diffusion paths, the recorded `(latent, cond, time)` dims) rejects
/// a checkpoint produced by a different config before any weights are read.
pub fn load_trained_generator(
    spec: GenerateSpec<'_>,
) -> Result<Box<dyn LatentGenerator<Continuous>>> {
    let device = helena_model::cpu_device();
    match spec.generator {
        BuiltinGenerator::Mlp(config) => {
            let config = MlpGeneratorConfig {
                cond_dim: config.cond_dim,
                hidden_dim: config.hidden_dim,
                latent_dim: config.latent_dim,
                time_base: spec.time_base,
            };
            let (_, generator) =
                load_generator(spec.checkpoint_dir, &config, spec.recipe, &device)?;
            Ok(Box::new(generator))
        }
        BuiltinGenerator::Diffusion { backbone, .. } => {
            // A hand-built recipe may carry a backbone the resolver never
            // validated; fail closed before model init.
            backbone.validate()?;
            let (_, generator) = load_diffusion_generator::<UNetDenoiserConfig>(
                spec.checkpoint_dir,
                backbone,
                spec.recipe,
                spec.time_base,
                spec.steps,
                spec.guidance,
                &device,
            )?;
            Ok(Box::new(generator))
        }
        BuiltinGenerator::DiffusionMlp(config) => {
            let denoiser = MlpDenoiserConfig {
                latent_dim: config.latent_dim,
                cond_dim: config.cond_dim,
                time_dim: config.time_dim,
                hidden_dim: config.hidden_dim,
            };
            let (_, generator) = load_diffusion_generator::<MlpDenoiserConfig>(
                spec.checkpoint_dir,
                &denoiser,
                spec.recipe,
                spec.time_base,
                spec.steps,
                spec.guidance,
                &device,
            )?;
            Ok(Box::new(generator))
        }
    }
}

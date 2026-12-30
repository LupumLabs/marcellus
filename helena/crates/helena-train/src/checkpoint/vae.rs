use std::path::Path;

use helena::{Error, RecipeFingerprint, Result};
use helena_model::checkpoint::stage_weights_content_addressed;
use helena_model::{
    CheckpointMeta, VAE_META_FILE, VaeBetaSchedule, VaeCheckpointMeta, VaeConfig, VaeFreeBits,
    VaeLatentSpread, VaeLogvarClamp, VaeParams,
};

pub(crate) struct VaeCheckpointSaveSpec<'a> {
    pub(crate) config: &'a VaeConfig,
    pub(crate) beta: f64,
    pub(crate) beta_schedule: VaeBetaSchedule,
    pub(crate) latent_spread: Option<VaeLatentSpread>,
    pub(crate) free_bits: Option<VaeFreeBits>,
    pub(crate) logvar_clamp: Option<VaeLogvarClamp>,
    pub(crate) run_id: &'a str,
    pub(crate) step: u64,
    pub(crate) recipe: &'a RecipeFingerprint,
}

pub(crate) fn save_vae_params(
    dir: impl AsRef<Path>,
    params: &VaeParams,
    spec: VaeCheckpointSaveSpec<'_>,
) -> Result<VaeCheckpointMeta> {
    spec.config.validate()?;
    if !spec.beta.is_finite() || spec.beta < 0.0 {
        return Err(Error::validation(format!(
            "VAE checkpoint beta must be finite and non-negative, got {}",
            spec.beta
        )));
    }
    let dir = dir.as_ref();
    std::fs::create_dir_all(dir)?;
    let weights_file = stage_weights_content_addressed(dir, params, spec.step, "vae-weights")?;
    let provenance = CheckpointMeta::new(spec.run_id, spec.step, *spec.recipe, weights_file)?;
    let meta = VaeCheckpointMeta {
        provenance,
        config: spec.config.clone(),
        beta: spec.beta,
        beta_schedule: spec.beta_schedule,
        latent_spread: spec.latent_spread,
        free_bits: spec.free_bits,
        logvar_clamp: spec.logvar_clamp,
    };
    meta.save(dir.join(VAE_META_FILE))?;
    Ok(meta)
}

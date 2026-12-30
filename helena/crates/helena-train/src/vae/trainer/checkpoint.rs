use std::path::Path;

use burn::module::Module;
use helena::{RecipeFingerprint, Result};

use crate::checkpoint::{CheckpointMeta, VaeCheckpointSaveSpec, save_vae_params};
use crate::trainer::SaveCheckpoint;

use super::VaeTrainer;

impl SaveCheckpoint for VaeTrainer {
    /// Persist the trained encoder + decoder (the inference-backend projection) alongside
    /// the backbone [`VaeConfig`](helena_model::VaeConfig) and KL schedule provenance.
    /// The gradient-free synth is rebuilt from `config.synth` and its seed on reload, so
    /// the blob holds only learned weights. Returns the shared provenance record
    /// ([`SaveCheckpoint`]'s contract); [`load_vae`](crate::checkpoint::load_vae)
    /// reassembles a validated [`Vae`](helena_model::Vae).
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<CheckpointMeta> {
        let meta = save_vae_params(
            dir,
            &self.params().valid(),
            VaeCheckpointSaveSpec {
                config: &self.config,
                beta: self.objective.beta(),
                beta_schedule: self.beta_schedule,
                latent_spread: self.objective.latent_spread(),
                free_bits: self.objective.free_bits(),
                logvar_clamp: self.logvar_clamp,
                run_id,
                step: self.steps_completed.max(step),
                recipe,
            },
        )?;
        Ok(meta.provenance)
    }
}

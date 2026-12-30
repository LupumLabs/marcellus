use helena::{Error, Result};
use helena_model::VaeCheckpointMeta;
use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ActiveRankCheckpointArtifact {
    run_id: String,
    step: u64,
    recipe_hash: String,
}

impl ActiveRankCheckpointArtifact {
    pub(super) fn matches(self, expected: &VaeCheckpointMeta) -> Result<()> {
        let provenance = &expected.provenance;
        // Checkpoints carry a typed recipe fingerprint; artifacts store its display string.
        let checkpoint_recipe = provenance.recipe.to_string();
        if self.recipe_hash != checkpoint_recipe {
            return Err(Error::validation(format!(
                "active-rank artifact recipe hash {} does not match checkpoint recipe hash {}",
                self.recipe_hash, checkpoint_recipe
            )));
        }
        if self.step != provenance.step {
            return Err(Error::validation(format!(
                "active-rank artifact checkpoint step {} does not match checkpoint step {}",
                self.step, provenance.step
            )));
        }
        if self.run_id != provenance.run_id {
            return Err(Error::validation(format!(
                "active-rank artifact run_id {:?} does not match checkpoint run_id {:?}",
                self.run_id, provenance.run_id
            )));
        }
        Ok(())
    }
}

use std::fs;
use std::path::Path;

use helena::Result;
use helena_infer::{ActiveLatentParts, LatentControlSurface};
use helena_model::VaeCheckpointMeta;

use crate::commands::shared::parse_config_bytes;

use artifact::ActiveRankArtifact;

mod artifact;
mod checkpoint;
mod validation;

#[derive(Debug)]
pub(super) struct LoadedActiveRank {
    pub(super) active: ActiveLatentParts,
    pub(super) surface: LatentControlSurface,
}

pub(super) fn load_checkpoint_bound_active_rank(
    path: &Path,
    expected: &VaeCheckpointMeta,
) -> Result<LoadedActiveRank> {
    let artifact = load_active_rank_artifact(path)?;
    let (active, surface) = artifact.into_parts(expected)?;
    Ok(LoadedActiveRank { active, surface })
}

fn load_active_rank_artifact(path: &Path) -> Result<ActiveRankArtifact> {
    let bytes = fs::read(path)?;
    parse_config_bytes(path, &bytes, "active-rank artifact")
}

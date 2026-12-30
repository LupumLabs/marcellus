use std::path::{Path, PathBuf};

use helena::{Error, RecipeFingerprint, Result};
use helena_model::VaeCheckpointMeta;

use crate::commands::TrainVaeArgs;
use crate::commands::shared::{parse_recipe_fingerprint, path_string};
use crate::reports::VaeResumeReport;

#[derive(Clone, Debug)]
pub(super) struct ResolvedVaeResume {
    checkpoint_dir: PathBuf,
    recipe: RecipeFingerprint,
    meta: VaeCheckpointMeta,
}

impl ResolvedVaeResume {
    pub(super) fn checkpoint_dir(&self) -> &Path {
        &self.checkpoint_dir
    }

    pub(super) fn recipe(&self) -> &RecipeFingerprint {
        &self.recipe
    }
}

impl From<&ResolvedVaeResume> for VaeResumeReport {
    fn from(resume: &ResolvedVaeResume) -> Self {
        Self {
            checkpoint_dir: path_string(&resume.checkpoint_dir),
            recipe_hash: resume.recipe.to_string(),
            checkpoint_run_id: resume.meta.provenance.run_id.clone(),
            checkpoint_step: resume.meta.provenance.step,
            weights_file: resume.meta.provenance.weights_file.display().to_string(),
        }
    }
}

pub(super) fn resolve_resume(args: &TrainVaeArgs) -> Result<Option<ResolvedVaeResume>> {
    match (&args.resume_from, &args.resume_recipe_hash) {
        (None, None) => Ok(None),
        (Some(_), None) => Err(Error::validation(
            "--resume-from requires --resume-recipe-hash so checkpoint identity is explicit",
        )),
        (None, Some(_)) => Err(Error::validation(
            "--resume-recipe-hash requires --resume-from",
        )),
        (Some(checkpoint_dir), Some(recipe_hash)) => {
            let recipe = parse_recipe_fingerprint(recipe_hash)?;
            let meta = VaeCheckpointMeta::load_from_dir(checkpoint_dir)?;
            meta.provenance.verify_recipe(&recipe)?;
            Ok(Some(ResolvedVaeResume {
                checkpoint_dir: checkpoint_dir.clone(),
                recipe,
                meta,
            }))
        }
    }
}

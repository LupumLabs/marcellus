use std::path::Path;

use burn::tensor::Device;
use helena::{RecipeFingerprint, Result};
use helena_model::{CheckpointMeta, MlpGenerator, MlpGeneratorConfig};

/// Rehydrate a baseline MLP generator from a checkpoint directory.
///
/// `expected_recipe` is verified against the checkpoint provenance before any
/// weights load (A6), so a config that differs from the one that produced the
/// checkpoint — including in ways that do not change tensor shapes — fails closed
/// rather than rebuilding a mismatched skeleton.
pub fn load_generator(
    dir: impl AsRef<Path>,
    config: &MlpGeneratorConfig,
    expected_recipe: &RecipeFingerprint,
    device: &Device,
) -> Result<(CheckpointMeta, MlpGenerator)> {
    let dir = dir.as_ref();
    let meta = CheckpointMeta::load_from_dir(dir)?;
    meta.verify_recipe(expected_recipe)?;
    let weights = meta.resolve_weights(dir)?;
    let generator = config.load_generator(&weights, device)?;
    Ok((meta, generator))
}

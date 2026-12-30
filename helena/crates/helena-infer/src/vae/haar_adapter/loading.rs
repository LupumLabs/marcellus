use std::path::Path;

use helena::{Error, RecipeFingerprint, Result};
use helena_model::{
    HaarDetailAdapterCheckpointMeta, load_haar_detail_adapter_with_weights_fingerprint,
    load_haar_detail_probe_with_weights_fingerprint, load_vae_with_weights_fingerprint,
};

use super::HaarDetailAdapterEvaluator;
use crate::vae::VaeInferenceRuntime;

/// Reload the complete adapter composition after authenticating every weight blob.
pub fn load_trained_haar_detail_adapter_evaluator_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    source_checkpoint_dir: impl AsRef<Path>,
    teacher_checkpoint_dir: impl AsRef<Path>,
    runtime: VaeInferenceRuntime,
) -> Result<(HaarDetailAdapterCheckpointMeta, HaarDetailAdapterEvaluator)> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let source_checkpoint_dir = source_checkpoint_dir.as_ref();
    let teacher_checkpoint_dir = teacher_checkpoint_dir.as_ref();
    let preflight = HaarDetailAdapterCheckpointMeta::load_from_dir(checkpoint_dir)?;
    preflight.provenance.verify_recipe(expected_recipe)?;
    preflight
        .source
        .verify_checkpoints(source_checkpoint_dir, teacher_checkpoint_dir)?;

    let device = runtime.device()?;
    let source_recipe = preflight.source.probe().source.vae().provenance.recipe;
    let teacher_recipe = preflight.source.probe().provenance.recipe;
    let (vae_meta, vae, vae_weights) =
        load_vae_with_weights_fingerprint(source_checkpoint_dir, &source_recipe, &device)?;
    let (teacher_meta, teacher, teacher_weights) = load_haar_detail_probe_with_weights_fingerprint(
        teacher_checkpoint_dir,
        &teacher_recipe,
        &device,
    )?;
    preflight.source.verify_loaded_sources(
        &vae_meta,
        vae_weights,
        &teacher_meta,
        teacher_weights,
    )?;
    let (meta, adapter, adapter_weights) = load_haar_detail_adapter_with_weights_fingerprint(
        checkpoint_dir,
        expected_recipe,
        &device,
    )?;
    if serde_json::to_value(&meta)? != serde_json::to_value(&preflight)? {
        return Err(Error::Checkpoint(
            "Haar detail adapter metadata changed during reload".to_owned(),
        ));
    }
    let expected_adapter_weights = meta.provenance.weights_fingerprint(checkpoint_dir)?;
    if adapter_weights != expected_adapter_weights {
        return Err(Error::Checkpoint(
            "Haar detail adapter weights changed during reload".to_owned(),
        ));
    }
    let (teacher, decoder) = teacher.into_parts();
    let evaluator = HaarDetailAdapterEvaluator::new(&meta, vae, adapter, teacher, decoder, device)?;
    Ok((meta, evaluator))
}

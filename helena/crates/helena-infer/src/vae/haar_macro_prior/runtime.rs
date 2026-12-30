use std::path::Path;

use helena::{Error, RecipeFingerprint, Result};
use helena_model::{HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig, load_haar_macro_prior};

use super::super::VaeInferenceRuntime;
use super::HaarMacroPriorCodec;

/// Reload a prior and every authenticated checkpoint in its source chain.
pub fn load_trained_haar_macro_prior_codec_with_runtime(
    checkpoint_dir: impl AsRef<Path>,
    expected_recipe: &RecipeFingerprint,
    expected_config: HaarMacroPriorConfig,
    attention_checkpoint_dir: impl AsRef<Path>,
    teacher_checkpoint_dir: impl AsRef<Path>,
    source_checkpoint_dir: impl AsRef<Path>,
    runtime: VaeInferenceRuntime,
) -> Result<(HaarMacroPriorCheckpointMeta, HaarMacroPriorCodec)> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let attention_checkpoint_dir = attention_checkpoint_dir.as_ref();
    let teacher_checkpoint_dir = teacher_checkpoint_dir.as_ref();
    let source_checkpoint_dir = source_checkpoint_dir.as_ref();
    let preflight = HaarMacroPriorCheckpointMeta::load_from_dir(checkpoint_dir)?;
    preflight.provenance.verify_recipe(expected_recipe)?;
    if preflight.config != expected_config {
        return Err(Error::Checkpoint(format!(
            "macro prior checkpoint topology {:?} does not match expected {:?}",
            preflight.config.topology(),
            expected_config.topology()
        )));
    }
    preflight
        .source
        .verify_checkpoint(attention_checkpoint_dir)?;
    preflight
        .source
        .attention()
        .source
        .verify_checkpoint(teacher_checkpoint_dir)?;
    preflight
        .source
        .attention()
        .source
        .probe()
        .verify_source_checkpoint(source_checkpoint_dir)?;
    let device = runtime.device()?;
    let teacher = preflight
        .source
        .attention()
        .source
        .load_teacher(teacher_checkpoint_dir, &device)?;
    let context = preflight
        .source
        .load_context(attention_checkpoint_dir, &device)?;
    let (meta, prior) = load_haar_macro_prior(
        checkpoint_dir,
        expected_recipe,
        &preflight.source,
        expected_config,
        &device,
    )?;
    if serde_json::to_value(&meta)? != serde_json::to_value(&preflight)? {
        return Err(Error::Checkpoint(
            "macro prior metadata changed during evaluator startup".to_owned(),
        ));
    }
    let codec = HaarMacroPriorCodec::new(&meta, context, prior, teacher)?;
    Ok((meta, codec))
}

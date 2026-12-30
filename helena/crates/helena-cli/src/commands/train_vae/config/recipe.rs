use std::num::NonZeroUsize;

use helena::{ExperimentSpec, RecipeFingerprint, Result};
use serde::Serialize;

use crate::commands::shared::recipe_fingerprint_of;
use crate::commands::vae_audio_inputs::AudioInputDigest;
use crate::reports::AudioInputDigestReport;

use super::VaeRunConfig;

/// Training-determining VAE projection, excluding generation-only config.
#[derive(Debug, Serialize)]
struct VaeRecipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    batch_size: usize,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    vae_run: &'a VaeRunConfig,
    audio: Vec<AudioRecipeInput<'a>>,
    resume_from: Option<String>,
    max_windows: Option<usize>,
}

#[derive(Debug, Serialize)]
struct AudioRecipeInput<'a> {
    sha256: &'a str,
}

trait RecipeAudioInput {
    fn sha256(&self) -> &str;
}

impl RecipeAudioInput for AudioInputDigest {
    fn sha256(&self) -> &str {
        self.sha256()
    }
}

impl RecipeAudioInput for AudioInputDigestReport {
    fn sha256(&self) -> &str {
        &self.sha256
    }
}

pub(in crate::commands::train_vae) fn vae_recipe_hash(
    spec: &ExperimentSpec,
    run: &VaeRunConfig,
    audio: &[AudioInputDigest],
    max_windows: Option<NonZeroUsize>,
    resume_recipe: Option<&RecipeFingerprint>,
) -> Result<RecipeFingerprint> {
    vae_recipe_hash_with_audio(spec, run, audio, max_windows, resume_recipe)
}

pub(in crate::commands) fn vae_recipe_hash_from_reports(
    spec: &ExperimentSpec,
    run: &VaeRunConfig,
    audio: &[AudioInputDigestReport],
    max_windows: Option<NonZeroUsize>,
) -> Result<RecipeFingerprint> {
    vae_recipe_hash_with_audio(spec, run, audio, max_windows, None)
}

fn vae_recipe_hash_with_audio<A: RecipeAudioInput>(
    spec: &ExperimentSpec,
    run: &VaeRunConfig,
    audio: &[A],
    max_windows: Option<NonZeroUsize>,
    resume_recipe: Option<&RecipeFingerprint>,
) -> Result<RecipeFingerprint> {
    let segmentation = spec.target_audio().segmentation();
    let audio = audio
        .iter()
        .map(|input| AudioRecipeInput {
            sha256: input.sha256(),
        })
        .collect();
    let recipe = VaeRecipe {
        project: spec.project(),
        experiment_name: spec.experiment_name(),
        sample_rate: spec.sample_rate().get(),
        window_seconds: segmentation.window_seconds(),
        overlap_seconds: segmentation.overlap_seconds(),
        batch_size: spec.training().batch_size().get(),
        learning_rate: spec.training().learning_rate(),
        max_steps: spec.training().max_steps().get(),
        seed: spec.training().seed(),
        vae_run: run,
        audio,
        resume_from: resume_recipe.map(|recipe| recipe.to_string()),
        max_windows: max_windows.map(NonZeroUsize::get),
    };
    recipe_fingerprint_of(&recipe)
}

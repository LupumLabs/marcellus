use std::num::NonZeroUsize;

use helena::{ExperimentSpec, Fingerprint, RecipeFingerprint, Result};
use helena_model::VaeCheckpointMeta;
use serde::Serialize;

use crate::commands::shared::recipe_fingerprint_of;
use crate::commands::vae_audio_inputs::AudioInputDigest;

use super::config::ResidualProbeRunConfig;

#[derive(Serialize)]
struct ResidualProbeRecipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    probe: &'a ResidualProbeRunConfig,
    source_vae: &'a VaeCheckpointMeta,
    source_weights: Fingerprint,
    audio: Vec<AudioRecipeInput<'a>>,
    max_windows: usize,
}

#[derive(Serialize)]
struct AudioRecipeInput<'a> {
    sha256: &'a str,
}

pub(super) struct ResidualProbeRecipeSpec<'a> {
    pub(super) experiment: &'a ExperimentSpec,
    pub(super) probe: &'a ResidualProbeRunConfig,
    pub(super) source_vae: &'a VaeCheckpointMeta,
    pub(super) source_weights: Fingerprint,
    pub(super) audio: &'a [AudioInputDigest],
    pub(super) max_windows: NonZeroUsize,
}

pub(super) fn residual_probe_recipe(
    spec: ResidualProbeRecipeSpec<'_>,
) -> Result<RecipeFingerprint> {
    let segmentation = spec.experiment.target_audio().segmentation();
    recipe_fingerprint_of(&ResidualProbeRecipe {
        project: spec.experiment.project(),
        experiment_name: spec.experiment.experiment_name(),
        sample_rate: spec.experiment.sample_rate().get(),
        window_seconds: segmentation.window_seconds(),
        overlap_seconds: segmentation.overlap_seconds(),
        learning_rate: spec.experiment.training().learning_rate(),
        max_steps: spec.experiment.training().max_steps().get(),
        seed: spec.experiment.training().seed(),
        probe: spec.probe,
        source_vae: spec.source_vae,
        source_weights: spec.source_weights,
        audio: spec
            .audio
            .iter()
            .map(|input| AudioRecipeInput {
                sha256: input.sha256(),
            })
            .collect(),
        max_windows: spec.max_windows.get(),
    })
}

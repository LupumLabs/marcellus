use helena::{ExperimentSpec, Fingerprint, RecipeFingerprint, Result};
use helena_model::{
    CheckpointMeta, HaarDetailAdapterConfig, HaarDetailAdapterSource,
    HaarDetailProbeCheckpointMeta, HaarDetailProbeConfig, HaarDetailProbeObjectiveProfile,
    HaarDetailProbeSource, HaarMacroAttentionConfig, HaarMacroAttentionSource,
    HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile, HaarMacroPriorSource,
};
use helena_train::{HaarMacroAttentionTrainerConfig, HaarMacroPriorTrainerConfig};
use serde::Serialize;

use super::HaarDetailFrameSplit;
use crate::commands::args::HaarMacroPriorLearningContract;
use crate::commands::shared::recipe_fingerprint_of;

#[derive(Serialize)]
struct HaarDetailRecipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    topology: HaarDetailProbeConfig,
    source_vae: &'a helena_model::VaeCheckpointMeta,
    source_weights: Fingerprint,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

#[derive(Serialize)]
struct HaarDetailRecipeWithObjective<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    topology: HaarDetailProbeConfig,
    objective: HaarDetailProbeObjectiveProfile,
    source_vae: &'a helena_model::VaeCheckpointMeta,
    source_weights: Fingerprint,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

#[derive(Serialize)]
struct HaarDetailProbeCheckpointMetaV2<'a> {
    provenance: &'a CheckpointMeta,
    config: HaarDetailProbeConfig,
    normalization: &'a helena_dsp::HaarNormalization,
    source: &'a HaarDetailProbeSource,
}

impl<'a> From<&'a HaarDetailProbeCheckpointMeta> for HaarDetailProbeCheckpointMetaV2<'a> {
    fn from(value: &'a HaarDetailProbeCheckpointMeta) -> Self {
        Self {
            provenance: &value.provenance,
            config: value.config,
            normalization: &value.normalization,
            source: &value.source,
        }
    }
}

#[derive(Serialize)]
struct HaarDetailAdapterSourceV2<'a> {
    probe: HaarDetailProbeCheckpointMetaV2<'a>,
    probe_weights: Fingerprint,
}

impl<'a> From<&'a HaarDetailAdapterSource> for HaarDetailAdapterSourceV2<'a> {
    fn from(value: &'a HaarDetailAdapterSource) -> Self {
        Self {
            probe: value.probe().into(),
            probe_weights: value.probe_weights(),
        }
    }
}

#[derive(Serialize)]
struct HaarDetailAdapterRecipeV2<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    topology: HaarDetailAdapterConfig,
    source: HaarDetailAdapterSourceV2<'a>,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

#[derive(Serialize)]
struct HaarDetailAdapterRecipeV3<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    learning_rate: f64,
    max_steps: u64,
    seed: u64,
    topology: HaarDetailAdapterConfig,
    source: &'a HaarDetailAdapterSource,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

#[derive(Serialize)]
struct HaarMacroAttentionRecipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    max_steps: u64,
    seed: u64,
    topology: HaarMacroAttentionConfig,
    trainer: HaarMacroAttentionTrainerConfig,
    source: &'a HaarMacroAttentionSource,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

#[derive(Serialize)]
struct HaarMacroPriorRecipe<'a> {
    project: &'a str,
    experiment_name: &'a str,
    sample_rate: u32,
    window_seconds: f32,
    overlap_seconds: f32,
    max_steps: u64,
    seed: u64,
    topology: HaarMacroPriorConfig,
    #[serde(skip_serializing_if = "Option::is_none")]
    objective: Option<HaarMacroPriorObjectiveProfile>,
    #[serde(skip_serializing_if = "Option::is_none")]
    innovation_draw_policy: Option<helena_model::HaarMacroInnovationDrawPolicy>,
    trainer: HaarMacroPriorTrainerConfig,
    source: &'a HaarMacroPriorSource,
    target_tokens: usize,
    frame_split: &'a HaarDetailFrameSplit,
    frame_split_fingerprint: Fingerprint,
    max_windows: usize,
}

impl HaarDetailFrameSplit {
    pub(in crate::commands) fn recipe(
        &self,
        experiment: &ExperimentSpec,
        source: &HaarDetailProbeSource,
        max_windows: usize,
        topology: HaarDetailProbeConfig,
        objective: HaarDetailProbeObjectiveProfile,
    ) -> Result<RecipeFingerprint> {
        let segmentation = experiment.target_audio().segmentation();
        let frame_split_fingerprint = self.fingerprint()?;
        match (topology, objective) {
            (topology, HaarDetailProbeObjectiveProfile::NormalizedL1)
                if topology == HaarDetailProbeConfig::two_channel_v1() =>
            {
                recipe_fingerprint_of(&HaarDetailRecipe {
                    project: experiment.project(),
                    experiment_name: experiment.experiment_name(),
                    sample_rate: experiment.sample_rate().get(),
                    window_seconds: segmentation.window_seconds(),
                    overlap_seconds: segmentation.overlap_seconds(),
                    learning_rate: experiment.training().learning_rate(),
                    max_steps: experiment.training().max_steps().get(),
                    seed: experiment.training().seed(),
                    topology,
                    source_vae: source.vae(),
                    source_weights: source.weights(),
                    frame_split: self,
                    frame_split_fingerprint,
                    max_windows,
                })
            }
            (_, _) => recipe_fingerprint_of(&HaarDetailRecipeWithObjective {
                project: experiment.project(),
                experiment_name: experiment.experiment_name(),
                sample_rate: experiment.sample_rate().get(),
                window_seconds: segmentation.window_seconds(),
                overlap_seconds: segmentation.overlap_seconds(),
                learning_rate: experiment.training().learning_rate(),
                max_steps: experiment.training().max_steps().get(),
                seed: experiment.training().seed(),
                topology,
                objective,
                source_vae: source.vae(),
                source_weights: source.weights(),
                frame_split: self,
                frame_split_fingerprint,
                max_windows,
            }),
        }
    }

    pub(in crate::commands) fn adapter_recipe(
        &self,
        experiment: &ExperimentSpec,
        topology: HaarDetailAdapterConfig,
        source: &HaarDetailAdapterSource,
        max_windows: usize,
    ) -> Result<RecipeFingerprint> {
        let segmentation = experiment.target_audio().segmentation();
        let frame_split_fingerprint = self.fingerprint()?;
        match source.probe().objective {
            HaarDetailProbeObjectiveProfile::NormalizedL1 => {
                recipe_fingerprint_of(&HaarDetailAdapterRecipeV2 {
                    project: experiment.project(),
                    experiment_name: experiment.experiment_name(),
                    sample_rate: experiment.sample_rate().get(),
                    window_seconds: segmentation.window_seconds(),
                    overlap_seconds: segmentation.overlap_seconds(),
                    learning_rate: experiment.training().learning_rate(),
                    max_steps: experiment.training().max_steps().get(),
                    seed: experiment.training().seed(),
                    topology,
                    source: source.into(),
                    frame_split: self,
                    frame_split_fingerprint,
                    max_windows,
                })
            }
            HaarDetailProbeObjectiveProfile::TransientSpectralV1 => {
                recipe_fingerprint_of(&HaarDetailAdapterRecipeV3 {
                    project: experiment.project(),
                    experiment_name: experiment.experiment_name(),
                    sample_rate: experiment.sample_rate().get(),
                    window_seconds: segmentation.window_seconds(),
                    overlap_seconds: segmentation.overlap_seconds(),
                    learning_rate: experiment.training().learning_rate(),
                    max_steps: experiment.training().max_steps().get(),
                    seed: experiment.training().seed(),
                    topology,
                    source,
                    frame_split: self,
                    frame_split_fingerprint,
                    max_windows,
                })
            }
        }
    }

    pub(in crate::commands) fn macro_attention_recipe(
        &self,
        experiment: &ExperimentSpec,
        source: &HaarMacroAttentionSource,
        trainer: HaarMacroAttentionTrainerConfig,
        max_windows: usize,
    ) -> Result<RecipeFingerprint> {
        let segmentation = experiment.target_audio().segmentation();
        recipe_fingerprint_of(&HaarMacroAttentionRecipe {
            project: experiment.project(),
            experiment_name: experiment.experiment_name(),
            sample_rate: experiment.sample_rate().get(),
            window_seconds: segmentation.window_seconds(),
            overlap_seconds: segmentation.overlap_seconds(),
            max_steps: experiment.training().max_steps().get(),
            seed: experiment.training().seed(),
            topology: HaarMacroAttentionConfig::default(),
            trainer,
            source,
            frame_split: self,
            frame_split_fingerprint: self.fingerprint()?,
            max_windows,
        })
    }

    pub(in crate::commands) fn macro_prior_recipe(
        &self,
        experiment: &ExperimentSpec,
        source: &HaarMacroPriorSource,
        contract: HaarMacroPriorLearningContract,
        trainer: HaarMacroPriorTrainerConfig,
        target_tokens: usize,
        max_windows: usize,
    ) -> Result<RecipeFingerprint> {
        let segmentation = experiment.target_audio().segmentation();
        recipe_fingerprint_of(&HaarMacroPriorRecipe {
            project: experiment.project(),
            experiment_name: experiment.experiment_name(),
            sample_rate: experiment.sample_rate().get(),
            window_seconds: segmentation.window_seconds(),
            overlap_seconds: segmentation.overlap_seconds(),
            max_steps: experiment.training().max_steps().get(),
            seed: experiment.training().seed(),
            topology: contract.prior_config(),
            objective: contract.recipe_objective(),
            innovation_draw_policy: contract.innovation_draw_policy(),
            trainer,
            source,
            target_tokens,
            frame_split: self,
            frame_split_fingerprint: self.fingerprint()?,
            max_windows,
        })
    }
}

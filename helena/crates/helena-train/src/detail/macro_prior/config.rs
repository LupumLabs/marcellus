use burn::tensor::Device;
use helena::{Error, Result};
use helena_dsp::HaarNormalizationFingerprint;
use helena_model::{HaarMacroAttentionSourceIdentity, HaarMacroPriorConfig, HaarMacroPriorContext};
use serde::{Deserialize, Serialize};

use super::{HaarMacroPriorOptimizer, HaarMacroPriorTrainer, HaarMacroPriorTrainerObjective};
use crate::trainer::{LearningRate, SteppableModule};

/// Optimizer policy for source-bound next-token likelihood training.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroPriorTrainerConfig {
    learning_rate: f64,
}

impl HaarMacroPriorTrainerConfig {
    /// Bind the optimizer learning rate.
    pub const fn new(learning_rate: f64) -> Self {
        Self { learning_rate }
    }

    /// Consume a frozen context and initialize the only trainable module.
    pub fn init(
        self,
        context: HaarMacroPriorContext,
        prior_config: HaarMacroPriorConfig,
        objective: HaarMacroPriorTrainerObjective,
    ) -> Result<HaarMacroPriorTrainer> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        objective.profile().validate(prior_config)?;
        let device = context.device();
        crate::runtime::require_training_device(&device)?;
        if let HaarMacroPriorTrainerObjective::DecodedPhysicalMse(decoder)
        | HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(decoder) = &objective
        {
            validate_decoded_objective_capability(
                context.teacher_source_identity(),
                context.normalization(),
                &device,
                decoder.source_identity(),
                decoder.normalization().fingerprint(),
                decoder.device(),
            )?;
        }
        let physical_normalization = match &objective {
            HaarMacroPriorTrainerObjective::DirectPhysicalHaarMse(normalization) => {
                Some(normalization.as_ref())
            }
            HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(objective) => {
                Some(objective.normalization())
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) => {
                Some(objective.normalization())
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyVariogramScore(objective) => {
                Some(objective.normalization())
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyFirstDifferenceScore(objective) => {
                Some(objective.normalization())
            }
            _ => None,
        };
        if let Some(normalization) = physical_normalization
            && normalization.fingerprint() != context.normalization()
        {
            return Err(Error::validation(
                "macro prior physical objective does not match its frozen attention context",
            ));
        }
        let source_identity = context.source_identity();
        let prior = context.init_prior(prior_config)?;
        Ok(HaarMacroPriorTrainer {
            prior: SteppableModule::new(prior),
            context,
            objective,
            source_identity,
            optimizer: HaarMacroPriorOptimizer::new(),
            learning_rate: learning_rate.get(),
            device,
        })
    }
}

pub(super) fn validate_decoded_objective_capability(
    context_source: HaarMacroAttentionSourceIdentity,
    context_normalization: HaarNormalizationFingerprint,
    context_device: &Device,
    decoder_source: HaarMacroAttentionSourceIdentity,
    decoder_normalization: HaarNormalizationFingerprint,
    decoder_device: &Device,
) -> Result<()> {
    if decoder_source != context_source || decoder_normalization != context_normalization {
        return Err(Error::validation(
            "macro prior decoded objective does not match its frozen attention context",
        ));
    }
    if !crate::runtime::same_execution_context(decoder_device, context_device) {
        return Err(Error::validation(
            "macro prior decoded objective and frozen attention context must share one device",
        ));
    }
    Ok(())
}

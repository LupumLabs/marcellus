#[cfg(test)]
use burn::module::{ModuleVisitor, Param};
#[cfg(test)]
use burn::optim::GradientsParams;
use burn::prelude::*;
use helena::{Error, Result};
use helena_model::{
    BandSignalSet, HaarMacroInnovation, HaarMacroInnovationStream, HaarMacroPrior,
    HaarMacroPriorContext, HaarMacroPriorObjectiveProfile, HaarMacroPriorSourceIdentity,
    HaarMacroPriorState,
};
pub use helena_model::{
    HAAR_MACRO_INNOVATION_DRAW_POLICY, HaarMacroInnovationDrawPolicy, HaarMacroInnovationSeed,
};
#[cfg(test)]
use helena_model::{
    HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED, physical_haar_energy_distance,
};

use super::HaarMacroAttentionBatch;
use crate::trainer::{
    SteppableModule, SynchronizedTrainStep, TrainStep, TrainStepMetrics, synchronize_backend,
};

mod batch;
mod config;
mod loss;
mod objective;
mod tokens;
mod transaction;

pub use batch::{
    HaarMacroPriorBatch, freeze_haar_macro_prior_batch, freeze_haar_macro_prior_suffix,
};
#[cfg(test)]
use batch::{
    HaarMacroPriorCompactStorage, HaarMacroPriorStorage, normalized_token_physical_rms,
    token_waveform_samples,
};
pub use config::HaarMacroPriorTrainerConfig;
use loss::{
    TrainingLoss, apply_training_loss, decoded_physical_loss, direct_physical_loss,
    factorized_physical_loss, physical_energy_score_loss,
};
#[cfg(test)]
use loss::{
    energy_score_terms, unbiased_squared_expectation_error, waveform_first_difference_energy_score,
    waveform_variogram_score,
};
#[cfg(test)]
use objective::{
    DECODED_BAND_MSE_METRICS, FACTORIZED_GAIN_MSE_METRICS, FACTORIZED_SHAPE_COSINE_METRICS,
};
pub use objective::{
    FactorizedPhysicalHaarObjective, HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC,
    HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS,
    HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS,
    HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS,
    HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS, HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS,
    HAAR_MACRO_PRIOR_NLL_LOSS, HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
    HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION, HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
    HaarMacroPriorTrainerObjective, PhysicalHaarEnergyFirstDifferenceScoreObjective,
    PhysicalHaarEnergyScoreObjective, PhysicalHaarEnergyVariogramScoreObjective,
};
pub use tokens::{HaarMacroPriorPrefixTokens, HaarMacroPriorTargetTokens};
use transaction::{HaarMacroPriorOptimizer, validate_staged_training_state};

/// Macro-prior trainer with transactionally inspectable Adam state.
///
/// Adam is concrete because stochastic commits validate its staged moments.
/// An arbitrary optimizer cannot satisfy that invariant through convention.
pub struct HaarMacroPriorTrainer {
    prior: SteppableModule<HaarMacroPrior>,
    context: HaarMacroPriorContext,
    objective: HaarMacroPriorTrainerObjective,
    source_identity: HaarMacroPriorSourceIdentity,
    optimizer: HaarMacroPriorOptimizer,
    learning_rate: f64,
    device: Device,
}

impl HaarMacroPriorTrainer {
    /// The only trainable module.
    pub fn prior(&self) -> &HaarMacroPrior {
        self.prior.get()
    }

    /// Persisted identity of the active objective capability.
    pub const fn objective(&self) -> HaarMacroPriorObjectiveProfile {
        self.objective.profile()
    }

    /// Preflight a complete corpus before optimizer or checkpoint effects.
    pub fn validate_batches(&self, batches: &[HaarMacroPriorBatch]) -> Result<()> {
        if batches.is_empty() {
            return Err(Error::validation(
                "macro prior validation needs at least one frozen batch",
            ));
        }
        for (index, batch) in batches.iter().enumerate() {
            if batch.source_identity() != self.source_identity {
                return Err(Error::validation(format!(
                    "macro prior training batch {index} belongs to a different attention checkpoint"
                )));
            }
            if matches!(
                &self.objective,
                HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(_)
            ) {
                self.context.validate_deployed_one_step_extent(
                    batch.channels(),
                    batch.prefix_tokens().get(),
                )?;
            }
            if let HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(normalization) =
                &self.objective
            {
                batch.validate_physical_gain_bounds(
                    normalization.normalization(),
                    &normalization.bounds,
                )?;
            }
            if let Some(objective) = self.objective.stochastic() {
                let support = self
                    .prior
                    .get()
                    .config()
                    .stochastic_physical_support()
                    .ok_or_else(|| {
                        Error::validation(
                            "physical energy objective requires stochastic output support",
                        )
                    })?;
                batch.validate_stochastic_physical_target(objective.normalization(), support)?;
            }
        }
        Ok(())
    }
}

impl HaarMacroPriorTrainer {
    fn train_step_with_synchronizer<S>(
        &mut self,
        batch: &HaarMacroPriorBatch,
        synchronize_after_update: S,
    ) -> Result<TrainStepMetrics>
    where
        S: FnOnce(&Device) -> Result<()>,
    {
        self.train_step_with_transaction_guards(
            batch,
            synchronize_after_update,
            validate_staged_training_state,
        )
    }

    fn train_step_with_transaction_guards<S, V>(
        &mut self,
        batch: &HaarMacroPriorBatch,
        synchronize_after_update: S,
        validate_staged: V,
    ) -> Result<TrainStepMetrics>
    where
        S: FnOnce(&Device) -> Result<()>,
        V: FnOnce(&SteppableModule<HaarMacroPrior>, &HaarMacroPriorOptimizer) -> Result<()>,
    {
        self.train_step_with_transaction_hooks(
            batch,
            sample_stochastic_physical_pair,
            synchronize_after_update,
            validate_staged,
        )
    }

    fn train_step_with_transaction_hooks<F, S, V>(
        &mut self,
        batch: &HaarMacroPriorBatch,
        sample_pair: F,
        synchronize_after_update: S,
        validate_staged: V,
    ) -> Result<TrainStepMetrics>
    where
        F: FnOnce(
            &HaarMacroPrior,
            HaarMacroPriorState,
            HaarMacroInnovation,
            HaarMacroInnovation,
        ) -> Result<(BandSignalSet, BandSignalSet)>,
        S: FnOnce(&Device) -> Result<()>,
        V: FnOnce(&SteppableModule<HaarMacroPrior>, &HaarMacroPriorOptimizer) -> Result<()>,
    {
        if batch.source_identity() != self.source_identity {
            return Err(Error::validation(
                "macro prior batch belongs to a different attention checkpoint",
            ));
        }
        if matches!(
            &self.objective,
            HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(_)
        ) {
            self.context
                .validate_deployed_one_step_extent(batch.channels(), batch.prefix_tokens().get())?;
        }
        if let HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(objective) =
            &self.objective
        {
            batch.validate_physical_gain_bounds(&objective.normalization, &objective.bounds)?;
        }
        if let Some(objective) = self.objective.stochastic() {
            let support = self
                .prior
                .get()
                .config()
                .stochastic_physical_support()
                .ok_or_else(|| {
                    Error::validation(
                        "physical energy objective requires stochastic output support",
                    )
                })?;
            batch.validate_stochastic_physical_target(objective.normalization(), support)?;
        }
        let tensors = batch.tensors(&self.device)?;
        let state = self.context.observe_prefix(tensors.prefix.clone())?;
        if let Some(objective) = self.objective.stochastic() {
            let normalization = objective.normalization().clone();
            let mut innovation = objective.innovation.clone();
            let waveform_score = self.objective.waveform_score();
            let staged_prior = self.prior.clone();
            let staged_optimizer = self.optimizer.clone();
            let (first_innovation, second_innovation) = innovation.draw_pair(batch.channels())?;
            let (first, second) = sample_pair(
                staged_prior.get(),
                state,
                first_innovation,
                second_innovation,
            )?;
            let training_loss = physical_energy_score_loss(
                first,
                second,
                tensors.target_physical,
                &normalization,
                waveform_score,
            )?;
            return self.finish_stochastic_transaction(
                staged_prior,
                staged_optimizer,
                innovation,
                training_loss,
                synchronize_after_update,
                validate_staged,
            );
        }
        let prior = self.prior.get();
        let training_loss = match &self.objective {
            HaarMacroPriorTrainerObjective::GaussianNll => {
                let prediction = prior.prediction(state)?;
                TrainingLoss::single(
                    prediction.negative_log_likelihood(tensors.target_codes)?,
                    HAAR_MACRO_PRIOR_NLL_LOSS,
                )
            }
            HaarMacroPriorTrainerObjective::CodeMse => {
                let prediction = prior.prediction(state)?;
                TrainingLoss::single(
                    prediction.location_mean_squared_error(&tensors.target_codes)?,
                    HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS,
                )
            }
            HaarMacroPriorTrainerObjective::DecodedPhysicalMse(decoder) => {
                let prediction = prior.prediction(state)?;
                let code_mse = prediction.location_mean_squared_error(&tensors.target_codes)?;
                let predicted = prediction.mean()?.into_codes();
                let predicted = decoder.decode_token_with_prefix(&tensors.prefix, predicted)?;
                let target =
                    decoder.decode_token_with_prefix(&tensors.prefix, tensors.target_codes)?;
                decoded_physical_loss(
                    predicted,
                    target,
                    decoder.normalization(),
                    code_mse,
                    HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS,
                )?
            }
            HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(decoder) => {
                let prediction = prior.prediction(state)?;
                let code_mse = prediction.location_mean_squared_error(&tensors.target_codes)?;
                let predicted = self
                    .context
                    .correct_prediction_one_step(tensors.prefix.clone(), prediction.mean()?)?;
                let predicted = decoder.decode_corrected_step(predicted)?;
                let target = self
                    .context
                    .correct_target_one_step(tensors.prefix, tensors.target_codes)?;
                let target = decoder.decode_corrected_step(target)?;
                decoded_physical_loss(
                    predicted,
                    target,
                    decoder.normalization(),
                    code_mse,
                    HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS,
                )?
            }
            HaarMacroPriorTrainerObjective::DirectPhysicalHaarMse(normalization) => {
                let predicted = prior.physical_prediction(state)?.mean()?.into_bands();
                direct_physical_loss(predicted, tensors.target_physical, normalization)?
            }
            HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(objective) => {
                let predicted = prior
                    .factorized_physical_prediction(state)?
                    .mean()
                    .into_token();
                factorized_physical_loss(
                    predicted,
                    tensors.target_physical,
                    &objective.normalization,
                )?
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(_) => {
                unreachable!("stochastic objectives use the transactional step path")
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyVariogramScore(_) => {
                unreachable!("stochastic objectives use the transactional step path")
            }
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyFirstDifferenceScore(_) => {
                unreachable!("stochastic objectives use the transactional step path")
            }
        };
        apply_training_loss(
            &mut self.prior,
            &mut self.optimizer,
            self.learning_rate,
            training_loss,
        )
    }

    fn finish_stochastic_transaction<S, V>(
        &mut self,
        mut staged_prior: SteppableModule<HaarMacroPrior>,
        mut staged_optimizer: HaarMacroPriorOptimizer,
        innovation: HaarMacroInnovationStream,
        training_loss: TrainingLoss,
        synchronize_after_update: S,
        validate_staged: V,
    ) -> Result<TrainStepMetrics>
    where
        S: FnOnce(&Device) -> Result<()>,
        V: FnOnce(&SteppableModule<HaarMacroPrior>, &HaarMacroPriorOptimizer) -> Result<()>,
    {
        let metrics = apply_training_loss(
            &mut staged_prior,
            &mut staged_optimizer,
            self.learning_rate,
            training_loss,
        )?;
        self.commit_stochastic_transaction(
            staged_prior,
            staged_optimizer,
            innovation,
            metrics,
            synchronize_after_update,
            validate_staged,
        )
    }

    fn commit_stochastic_transaction<S, V>(
        &mut self,
        staged_prior: SteppableModule<HaarMacroPrior>,
        staged_optimizer: HaarMacroPriorOptimizer,
        innovation: HaarMacroInnovationStream,
        metrics: TrainStepMetrics,
        synchronize_after_update: S,
        validate_staged: V,
    ) -> Result<TrainStepMetrics>
    where
        S: FnOnce(&Device) -> Result<()>,
        V: FnOnce(&SteppableModule<HaarMacroPrior>, &HaarMacroPriorOptimizer) -> Result<()>,
    {
        synchronize_after_update(&self.device)?;
        validate_staged(&staged_prior, &staged_optimizer)?;
        self.prior = staged_prior;
        self.optimizer = staged_optimizer;
        let objective = self
            .objective
            .stochastic_mut()
            .expect("stochastic objective profile changed during one training step");
        objective.innovation = innovation;
        Ok(metrics)
    }
}

fn sample_stochastic_physical_pair(
    prior: &HaarMacroPrior,
    state: HaarMacroPriorState,
    first_innovation: HaarMacroInnovation,
    second_innovation: HaarMacroInnovation,
) -> Result<(BandSignalSet, BandSignalSet)> {
    let second_state = state.clone();
    let first = prior
        .stochastic_physical_sample(state, first_innovation)?
        .into_bands();
    let second = prior
        .stochastic_physical_sample(second_state, second_innovation)?
        .into_bands();
    Ok((first, second))
}

impl TrainStep for HaarMacroPriorTrainer {
    type Batch = HaarMacroPriorBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.train_step_with_synchronizer(batch, synchronize_backend)
    }
}

impl SynchronizedTrainStep for HaarMacroPriorTrainer {
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

#[cfg(test)]
mod tests;

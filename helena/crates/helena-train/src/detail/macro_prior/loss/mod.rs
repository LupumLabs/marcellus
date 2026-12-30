use burn::optim::GradientsParams;
use burn::prelude::*;
use helena::{Error, Result};
use helena_model::HaarMacroPrior;

use super::HaarMacroPriorOptimizer;
use crate::trainer::{SteppableModule, TrainStepMetrics};

mod deterministic;
mod stochastic;
pub(in crate::detail::macro_prior) use deterministic::{
    decoded_physical_loss, direct_physical_loss, factorized_physical_loss,
};
pub(in crate::detail::macro_prior) use stochastic::physical_energy_score_loss;
#[cfg(test)]
pub(in crate::detail::macro_prior) use stochastic::{
    energy_score_terms, unbiased_squared_expectation_error, waveform_first_difference_energy_score,
    waveform_variogram_score,
};

pub(super) fn apply_training_loss(
    prior: &mut SteppableModule<HaarMacroPrior>,
    optimizer: &mut HaarMacroPriorOptimizer,
    learning_rate: f64,
    training_loss: TrainingLoss,
) -> Result<TrainStepMetrics> {
    let values = Tensor::cat(
        std::iter::once(training_loss.total.clone())
            .chain(
                training_loss
                    .metrics
                    .iter()
                    .map(|(_, tensor)| tensor.clone()),
            )
            .collect(),
        0,
    )
    .try_into_data()
    .map_err(|error| {
        Error::validation(format!(
            "macro prior loss readback failed; staged update discarded: {error}"
        ))
    })?
    .try_to_vec::<f32>()
    .map_err(|error| Error::validation(format!("macro prior loss is not f32: {error}")))?;
    if values.len() != training_loss.metrics.len() + 1 {
        return Err(Error::validation(
            "macro prior loss transfer returned an invalid component count",
        ));
    }
    let mut metrics = TrainStepMetrics::new(values[0])?;
    for ((name, _), value) in training_loss.metrics.iter().zip(&values[1..]) {
        metrics.insert_scalar(*name, *value)?;
    }

    let mut raw_grads = training_loss.total.backward();
    let grads = GradientsParams::from_module(&mut raw_grads, prior.get());
    prior.step(|prior| optimizer.step(learning_rate, prior, grads));
    Ok(metrics)
}

pub(super) struct TrainingLoss {
    pub(super) total: Tensor<1>,
    pub(super) metrics: Vec<(&'static str, Tensor<1>)>,
}

impl TrainingLoss {
    pub(super) fn single(total: Tensor<1>, name: &'static str) -> Self {
        Self {
            total: total.clone(),
            metrics: vec![(name, total)],
        }
    }
}

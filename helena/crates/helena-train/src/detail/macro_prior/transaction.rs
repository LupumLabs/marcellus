use burn::module::{ModuleVisitor, Param};
use burn::prelude::*;
use helena::{Error, Result};
use helena_model::HaarMacroPrior;

use crate::trainer::SteppableModule;

pub(super) use crate::adam::TransactionalAdam as HaarMacroPriorOptimizer;

pub(super) fn validate_staged_training_state(
    prior: &SteppableModule<HaarMacroPrior>,
    optimizer: &HaarMacroPriorOptimizer,
) -> Result<()> {
    let mut parameters = FloatParameterFiniteness::new();
    prior.get().visit(&mut parameters);
    if !parameters.finish()? {
        return Err(Error::validation(
            "macro prior stochastic optimizer produced a non-finite parameter; staged update discarded",
        ));
    }

    let violations = optimizer.moment_violations();
    if violations.is_empty() {
        return Err(Error::validation(
            "macro prior stochastic optimizer produced no state; staged update discarded",
        ));
    }
    let bad_moments = Tensor::cat(violations, 0)
        .sum()
        .try_into_scalar::<f32>()
        .map_err(|error| {
            Error::validation(format!(
                "macro prior Adam-state readback failed; staged update discarded: {error}"
            ))
        })?;
    if bad_moments != 0.0 {
        return Err(Error::validation(
            "macro prior stochastic optimizer produced non-finite Adam state; staged update discarded",
        ));
    }
    Ok(())
}

struct FloatParameterFiniteness {
    violations: Vec<Tensor<1>>,
}

impl FloatParameterFiniteness {
    fn new() -> Self {
        Self {
            violations: Vec::new(),
        }
    }

    fn finish(self) -> Result<bool> {
        if self.violations.is_empty() {
            return Err(Error::validation(
                "macro prior stochastic model exposes no trainable parameters",
            ));
        }
        Ok(Tensor::cat(self.violations, 0)
            .sum()
            .try_into_scalar::<f32>()
            .map_err(|error| {
                Error::validation(format!(
                    "macro prior parameter readback failed; staged update discarded: {error}"
                ))
            })?
            == 0.0)
    }
}

impl ModuleVisitor for FloatParameterFiniteness {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        self.violations
            .push(param.val().is_finite().bool_not().float().sum());
    }
}

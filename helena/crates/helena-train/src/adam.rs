//! Adam state stays on device and inspectable until the caller commits.
//! Burn's module optimizer exposes moments only through a serialized record.

use std::collections::BTreeMap;

use burn::module::{Module, ModuleMapper, Param, ParamId};
use burn::optim::{Adam, AdamConfig, AdamState, GradientsParams, Optimizer};
use burn::tensor::Tensor;

#[derive(Clone)]
pub(crate) struct TransactionalAdam {
    adam: Adam,
    // Adam is elementwise. A flat view keeps one typed state per leaf of any rank.
    states: BTreeMap<ParamId, AdamState<1>>,
}

impl TransactionalAdam {
    pub(crate) fn new() -> Self {
        Self {
            adam: AdamConfig::new().build(),
            states: BTreeMap::new(),
        }
    }

    pub(crate) fn step<M: Module>(&mut self, lr: f64, module: M, grads: GradientsParams) -> M {
        module.map(&mut Update {
            optimizer: self,
            lr,
            grads,
        })
    }

    // A backend may reduce bools through a narrow integer accumulator.
    pub(crate) fn moment_violations(&self) -> Vec<Tensor<1>> {
        self.states
            .values()
            .flat_map(|state| {
                let m = &state.momentum;
                [&m.moment_1, &m.moment_2]
                    .into_iter()
                    .chain(m.max_moment_2.as_ref())
                    .map(|tensor| tensor.clone().is_finite().bool_not().float().sum())
            })
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn first_state_mut(&mut self) -> &mut AdamState<1> {
        self.states
            .values_mut()
            .next()
            .expect("populated Adam state")
    }

    #[cfg(test)]
    pub(crate) fn snapshot(&self) -> Vec<u8> {
        let states = self
            .states
            .iter()
            .map(|(id, state)| {
                let m = &state.momentum;
                let bytes = |t: &Tensor<1>| t.to_data().as_bytes().to_vec();
                (
                    *id,
                    m.time,
                    bytes(&m.moment_1),
                    bytes(&m.moment_2),
                    m.max_moment_2.as_ref().map(bytes),
                )
            })
            .collect::<Vec<_>>();
        serde_json::to_vec(&states).unwrap()
    }
}

struct Update<'a> {
    optimizer: &'a mut TransactionalAdam,
    lr: f64,
    grads: GradientsParams,
}

impl ModuleMapper for Update<'_> {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let id = param.id;
        let Some(grad) = self.grads.remove::<D>(id) else {
            return param;
        };
        param.map(|tensor| {
            let dims = tensor.dims();
            let requires_grad = tensor.is_require_grad();
            let distributed = tensor.is_distributed();
            let strategy = tensor.gradient_checkpointing_strategy();
            let state = self.optimizer.states.remove(&id);
            let (updated, state) = self.optimizer.adam.step(
                self.lr,
                tensor.inner().reshape([-1]),
                grad.inner().reshape([-1]),
                state,
            );
            if let Some(state) = state {
                self.optimizer.states.insert(id, state);
            }
            let mut result = updated.reshape(dims);
            if let Some(strategy) = strategy {
                result = result
                    .autodiff()
                    .with_gradient_checkpointing_strategy(strategy)
                    .set_require_grad(requires_grad);
            }
            if distributed {
                result = result.set_distributed(id);
            }
            result
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flat_adam_matches_module_adam_across_gradient_reversals() {
        let plain = helena_model::cpu_device();
        let device = plain.clone().autodiff().gradient_checkpointing();
        let mut actual = Param::from_tensor(Tensor::<3>::zeros([2, 1, 3], &device));
        let mut expected = actual.clone();
        let id = actual.id;
        let mut staged = TransactionalAdam::new();
        let mut reference = AdamConfig::new().init();
        for scale in [1.0, -0.25, 0.0, -2.5] {
            let gradients = || {
                let mut grads = GradientsParams::new();
                let g = Tensor::<3>::from_floats([[[1., -2., 0.5]], [[3., 0., -0.75]]], &plain);
                grads.register(id, g.mul_scalar(scale));
                grads
            };
            actual = staged.step(0.01, actual, gradients());
            expected = reference.step(0.01, expected, gradients());
            assert_eq!(actual.id, id);
            assert!(actual.val().is_require_grad());
            assert!(crate::runtime::same_execution_context(
                &actual.val().device(),
                &device
            ));
            assert_eq!(actual.val().dims(), expected.val().dims());
            assert_eq!(
                actual.val().into_data().as_bytes(),
                expected.val().into_data().as_bytes()
            );
        }
    }
}

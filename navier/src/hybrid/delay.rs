use super::{
    Acceptance, DelayBudget, HybridError, InventoryAcceptance, MassTolerance, Occurrence,
    PreparedDelay, Simulation, State,
    interval::DelayInterval,
    preparation::{PreparationError, prepare_delay},
};
use crate::{
    NumericalError,
    inventory::{InventoryBudget, InventoryError, InventoryPolicy, InventorySide},
    periodic::PeriodicTransport,
};

pub(super) struct DelayBuilder<'a> {
    model: &'a PeriodicTransport,
    initial_inventory: f64,
    tolerance: MassTolerance,
    interval: DelayInterval,
}

impl<'a> DelayBuilder<'a> {
    pub(super) fn new(
        model: &'a PeriodicTransport,
        initial_inventory: f64,
        tolerance: MassTolerance,
        interval: DelayInterval,
    ) -> Self {
        Self {
            model,
            initial_inventory,
            tolerance,
            interval,
        }
    }

    pub(super) fn build(self, source: &State) -> Result<(State, Acceptance), HybridError> {
        let candidate = self.propose_state(source)?;
        let acceptance = Simulation::check_state(
            self.model,
            self.initial_inventory,
            self.tolerance,
            &candidate,
            Occurrence::Delay {
                from: source.time,
                to: self.interval.target_time(),
            },
        )?;
        Ok((candidate, acceptance))
    }

    fn propose_state(&self, source: &State) -> Result<State, HybridError> {
        let duration = self.interval.duration();
        let dissolved = self.model.evolve(&source.dissolved, duration)?;
        let particle = match source.particle {
            None => None,
            Some(mut particle) => {
                let position = particle.position + self.model.velocity() * duration;
                if !position.is_finite() {
                    return Err(NumericalError::Nonfinite.into());
                }
                particle.position = position.rem_euclid(self.model.length());
                // rem_euclid can round to the modulus for a tiny negative input.
                if particle.position == self.model.length() {
                    particle.position = 0.0;
                }
                Some(particle)
            }
        };
        Ok(State {
            time: self.interval.target_time(),
            dissolved,
            particle,
        })
    }
}

#[derive(Debug)]
pub(super) enum CheckedPreparationError<E> {
    Preflight(E),
    Preparation(PreparationError<E>),
    Inventory(InventoryError),
}

/// Preflight precedes admission; checker work starts only after numerical success.
pub(super) fn prepare_checked_delay<'a, Builder, E>(
    state: &'a mut State,
    budget: &'a mut DelayBudget,
    model_cells: usize,
    policy: InventoryPolicy,
    check_budget: &mut InventoryBudget,
    preflight: impl FnOnce(&State) -> Result<Builder, E>,
    build: impl FnOnce(Builder, &State) -> Result<(State, Acceptance), E>,
) -> Result<PreparedDelay<'a, State, InventoryAcceptance>, CheckedPreparationError<E>> {
    if policy.cells() != model_cells {
        return Err(CheckedPreparationError::Inventory(InventoryError::Shape {
            side: InventorySide::Source,
            expected: policy.cells(),
            actual: model_cells,
        }));
    }
    let builder = match preflight(state) {
        Ok(builder) => builder,
        Err(error) => return Err(CheckedPreparationError::Preflight(error)),
    };
    match prepare_delay(state, budget, |source| build(builder, source)) {
        Ok(prepared) => match check_prepared(prepared, policy, check_budget) {
            Ok(checked) => Ok(checked),
            Err(error) => Err(CheckedPreparationError::Inventory(error)),
        },
        Err(error) => Err(CheckedPreparationError::Preparation(error)),
    }
}

pub(super) fn execute_checked_delay<Builder, E>(
    state: &mut State,
    budget: &mut DelayBudget,
    model_cells: usize,
    policy: InventoryPolicy,
    check_budget: &mut InventoryBudget,
    preflight: impl FnOnce(&State) -> Result<Builder, E>,
    build: impl FnOnce(Builder, &State) -> Result<(State, Acceptance), E>,
) -> Result<(State, InventoryAcceptance), CheckedPreparationError<E>> {
    match prepare_checked_delay(
        state,
        budget,
        model_cells,
        policy,
        check_budget,
        preflight,
        build,
    ) {
        Ok(prepared) => Ok(prepared.commit()),
        Err(error) => Err(error),
    }
}

pub(super) fn check_prepared<'a>(
    prepared: PreparedDelay<'a, State, Acceptance>,
    policy: InventoryPolicy,
    check_budget: &mut InventoryBudget,
) -> Result<PreparedDelay<'a, State, InventoryAcceptance>, InventoryError> {
    let PreparedDelay {
        state,
        remaining,
        candidate,
        acceptance,
    } = prepared;
    match check_candidate(state, candidate, acceptance, policy, check_budget) {
        Ok((candidate, acceptance)) => Ok(PreparedDelay {
            state,
            remaining,
            candidate,
            acceptance,
        }),
        Err(error) => Err(error),
    }
}

fn check_candidate(
    source: &State,
    candidate: State,
    measured: Acceptance,
    policy: InventoryPolicy,
    check_budget: &mut InventoryBudget,
) -> Result<(State, InventoryAcceptance), InventoryError> {
    let inventory = policy.check(&source.dissolved, &candidate.dissolved, check_budget)?;
    Ok((
        candidate,
        InventoryAcceptance {
            measured,
            inventory,
        },
    ))
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, panic::AssertUnwindSafe};

    use proptest::prelude::*;

    use super::*;
    use crate::hybrid::{DelayRefusal, Particle};

    fn state_bits(state: &State) -> (u64, Vec<u64>, Option<(u64, u64)>) {
        (
            state.time.to_bits(),
            state
                .dissolved
                .iter()
                .map(|value| value.to_bits())
                .collect(),
            state
                .particle
                .map(|particle| (particle.position.to_bits(), particle.salt_amount.to_bits())),
        )
    }

    fn assert_measured(actual: Acceptance, expected: Acceptance) {
        assert_eq!(actual.occurrence, expected.occurrence);
        assert_eq!(actual.total_salt, expected.total_salt);
        assert_eq!(actual.mass_error, expected.mass_error);
        assert_eq!(actual.minimum_dissolved, expected.minimum_dissolved);
    }

    proptest! {
        #[test]
        fn checked_callers_preserve_order_and_every_debit(
            shape in any::<bool>(), preflight_ok in any::<bool>(), build_ok in any::<bool>(),
            conserved in any::<bool>(), attempts in 0u64..=3, accepted in 0u64..=3,
            checks in 0u64..=3, mode in 0u8..=2,
        ) {
            let mut source = State { time: 0.0, dissolved: vec![1.0], particle: None };
            let initial = source.clone();
            let candidate = State {
                time: 1.0, dissolved: vec![if conserved { 1.0 } else { 2.0 }], particle: None,
            };
            let measured = Acceptance {
                occurrence: Occurrence::Delay { from: 0.0, to: 1.0 },
                total_salt: candidate.total_salt(), mass_error: 0.0, minimum_dissolved: 1.0,
            };
            let mut budget = DelayBudget { attempts, accepted };
            let mut work = InventoryBudget::new(checks);
            let policy = InventoryPolicy::new(1, 0, 1).unwrap();
            let preflight_called = Cell::new(false);
            let build_called = Cell::new(false);
            let preflight = |state: &State| {
                assert_eq!(*state, initial);
                preflight_called.set(true);
                if preflight_ok { Ok(7) } else { Err("preflight") }
            };
            let build = |token, state: &State| {
                assert_eq!(token, 7);
                assert_eq!(*state, initial);
                assert!(preflight_called.get());
                build_called.set(true);
                if build_ok { Ok((candidate.clone(), measured)) } else { Err("build") }
            };
            let model_cells = if shape { 1 } else { 2 };
            let result = if mode == 2 {
                execute_checked_delay(
                    &mut source, &mut budget, model_cells, policy, &mut work, preflight, build,
                )
            } else {
                prepare_checked_delay(
                    &mut source, &mut budget, model_cells, policy, &mut work, preflight, build,
                ).map(|prepared| {
                    assert_eq!(*prepared.candidate(), candidate);
                    assert_measured(prepared.acceptance.measured, measured);
                    if mode == 1 { prepared.commit() } else { (initial.clone(), prepared.acceptance) }
                })
            };
            let admitted = shape && preflight_ok && accepted > 0 && attempts > 0;
            let checked = admitted && build_ok;
            let successful = checked && checks > 0 && conserved;
            prop_assert_eq!(preflight_called.get(), shape);
            prop_assert_eq!(build_called.get(), admitted);
            prop_assert_eq!(budget, DelayBudget {
                attempts: attempts - u64::from(admitted),
                accepted: accepted - u64::from(successful && mode != 0),
            });
            prop_assert_eq!(work.remaining(), checks - u64::from(checked && checks > 0));
            prop_assert_eq!(&source, if successful && mode != 0 { &candidate } else { &initial });
            match result {
                Err(CheckedPreparationError::Inventory(InventoryError::Shape {
                    side, expected, actual,
                })) => {
                    prop_assert!(!shape);
                    prop_assert_eq!((side, expected, actual), (InventorySide::Source, 1, 2));
                }
                Err(CheckedPreparationError::Preflight(error)) => {
                    prop_assert!(shape && !preflight_ok);
                    prop_assert_eq!(error, "preflight");
                }
                Err(CheckedPreparationError::Preparation(PreparationError::Budget(reason))) => {
                    prop_assert!(shape && preflight_ok && (accepted == 0 || attempts == 0));
                    prop_assert_eq!(reason, if accepted == 0 {
                        DelayRefusal::Delays
                    } else { DelayRefusal::Attempts });
                }
                Err(CheckedPreparationError::Preparation(PreparationError::Build(error))) => {
                    prop_assert!(admitted && !build_ok);
                    prop_assert_eq!(error, "build");
                }
                Err(CheckedPreparationError::Inventory(error)) => {
                    prop_assert!(checked);
                    prop_assert_eq!(error, if checks == 0 { InventoryError::Work } else {
                        prop_assert!(!conserved);
                        InventoryError::Drift
                    });
                }
                Ok((retired, receipt)) => {
                    prop_assert!(successful);
                    prop_assert_eq!(retired, initial);
                    assert_measured(receipt.measured, measured);
                    let mut reference_work = InventoryBudget::new(1);
                    prop_assert_eq!(receipt.inventory, policy.check(
                        &[1.0], &[1.0], &mut reference_work,
                    ).unwrap());
                }
            }
        }

        #[test]
        fn promotion_binds_candidate_and_preserves_owner_on_every_return(
            words in prop::collection::vec(any::<u64>(), 64),
            metadata in any::<[u64; 9]>(), cells in 1usize..=64,
            raw in any::<bool>(), source_shape in any::<bool>(), candidate_shape in any::<bool>(),
            checks in 0u64..=2, allowance in any::<u64>(),
        ) {
            let values: Vec<_> = words.into_iter().map(|word| {
                if raw { f64::from_bits(word) } else { (word % 1_000_000) as f64 }
            }).collect();
            let mut source = State {
                time: f64::from_bits(metadata[0]),
                dissolved: values[..if source_shape { cells } else { cells - 1 }].to_vec(),
                particle: Some(Particle {
                    position: f64::from_bits(metadata[1]),
                    salt_amount: f64::from_bits(metadata[2]),
                }),
            };
            let candidate = State {
                time: f64::from_bits(metadata[3]),
                dissolved: values[..if candidate_shape { cells } else { cells - 1 }].to_vec(),
                particle: Some(Particle {
                    position: f64::from_bits(metadata[4]),
                    salt_amount: f64::from_bits(metadata[5]),
                }),
            };
            let measured = Acceptance {
                occurrence: Occurrence::Delay { from: source.time, to: candidate.time },
                total_salt: f64::from_bits(metadata[6]),
                mass_error: f64::from_bits(metadata[7]),
                minimum_dissolved: f64::from_bits(metadata[8]),
            };
            let initial = state_bits(&source);
            let expected = state_bits(&candidate);
            let mut remaining = allowance;
            let mut work = InventoryBudget::new(checks);
            let policy = InventoryPolicy::new(cells, 0, 1).unwrap();
            let prepared = PreparedDelay {
                state: &mut source, remaining: &mut remaining, candidate, acceptance: measured,
            };
            match check_prepared(prepared, policy, &mut work) {
                Ok(checked) => {
                    prop_assert!(checks > 0 && source_shape && candidate_shape);
                    prop_assert_eq!(state_bits(checked.candidate()), expected);
                    prop_assert_eq!(*checked.remaining, allowance);
                    let receipt = checked.acceptance.measured;
                    let Occurrence::Delay { from, to } = receipt.occurrence else {
                        return Err(TestCaseError::fail("changed occurrence"));
                    };
                    prop_assert_eq!(from.to_bits(), metadata[0]);
                    prop_assert_eq!(to.to_bits(), metadata[3]);
                    prop_assert_eq!(receipt.total_salt.to_bits(), metadata[6]);
                    prop_assert_eq!(receipt.mass_error.to_bits(), metadata[7]);
                    prop_assert_eq!(receipt.minimum_dissolved.to_bits(), metadata[8]);
                }
                Err(error) => {
                    prop_assert_eq!(matches!(error, InventoryError::Work), checks == 0);
                }
            }
            prop_assert_eq!(state_bits(&source), initial);
            prop_assert_eq!(remaining, allowance);
            prop_assert_eq!(work.remaining(), checks.saturating_sub(1));
        }
    }

    #[test]
    fn checked_callback_unwind_preserves_owner_and_spent_work() {
        for immediate in [false, true] {
            for fail_preflight in [false, true] {
                let mut source = State {
                    time: 0.0,
                    dissolved: vec![1.0],
                    particle: None,
                };
                let initial = source.clone();
                let mut budget = DelayBudget {
                    attempts: 1,
                    accepted: 1,
                };
                let mut work = InventoryBudget::new(1);
                let policy = InventoryPolicy::new(1, 0, 1).unwrap();
                let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
                    let preflight = |_: &State| -> Result<(), ()> {
                        assert!(!fail_preflight, "preflight");
                        Ok(())
                    };
                    let build =
                        |(), _: &State| -> Result<(State, Acceptance), ()> { panic!("build") };
                    if immediate {
                        let _ = execute_checked_delay(
                            &mut source,
                            &mut budget,
                            1,
                            policy,
                            &mut work,
                            preflight,
                            build,
                        );
                    } else {
                        let _ = prepare_checked_delay(
                            &mut source,
                            &mut budget,
                            1,
                            policy,
                            &mut work,
                            preflight,
                            build,
                        );
                    }
                }));
                assert!(result.is_err());
                assert_eq!(source, initial);
                assert_eq!(
                    budget,
                    DelayBudget {
                        attempts: u64::from(fail_preflight),
                        accepted: 1
                    }
                );
                assert_eq!(work.remaining(), 1);
            }
        }
    }
}

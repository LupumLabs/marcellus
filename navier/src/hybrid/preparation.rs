use super::{DelayBudget, DelayRefusal, PreparedDelay};

#[derive(Debug)]
pub(super) enum PreparationError<E> {
    Budget(DelayRefusal),
    Build(E),
}

/// Charge before building; only a successful build can acquire commit authority.
pub(super) fn prepare_delay<'a, X, Report, E>(
    state: &'a mut X,
    budget: &'a mut DelayBudget,
    build: impl FnOnce(&X) -> Result<(X, Report), E>,
) -> Result<PreparedDelay<'a, X, Report>, PreparationError<E>> {
    if let Err(refusal) = budget.charge_attempt() {
        return Err(PreparationError::Budget(refusal));
    }
    let (candidate, acceptance) = match build(state) {
        Ok(prepared) => prepared,
        Err(error) => return Err(PreparationError::Build(error)),
    };
    Ok(PreparedDelay {
        state,
        remaining: &mut budget.accepted,
        candidate,
        acceptance,
    })
}

/// Execute one admitted delay, restoring both owner fields before returning.
pub(super) fn execute_delay<X, Report, E>(
    state: &mut X,
    budget: &mut DelayBudget,
    build: impl FnOnce(&X) -> Result<(X, Report), E>,
) -> Result<(X, Report), PreparationError<E>> {
    match prepare_delay(state, budget, build) {
        Ok(prepared) => Ok(prepared.commit()),
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, panic::AssertUnwindSafe};

    use proptest::prelude::*;

    use super::*;

    proptest! {
        #[test]
        fn execution_returns_the_retired_source_and_actual_debits(
            attempts: u64, accepted: u64, initial: u64, candidate: u64, refuse: bool,
        ) {
            let mut state = initial;
            let mut budget = DelayBudget { attempts, accepted };
            let called = Cell::new(false);
            let receipt = initial ^ candidate;
            let result = execute_delay(&mut state, &mut budget, |source| {
                called.set(true);
                assert_eq!(*source, initial);
                if refuse { Err(()) } else { Ok((candidate, receipt)) }
            });
            match result {
                Err(PreparationError::Budget(reason)) => {
                    prop_assert!(!called.get());
                    prop_assert_eq!(reason, if accepted == 0 {
                        DelayRefusal::Delays
                    } else {
                        DelayRefusal::Attempts
                    });
                    prop_assert!(accepted == 0 || attempts == 0);
                    prop_assert_eq!(state, initial);
                    prop_assert_eq!(budget, DelayBudget { attempts, accepted });
                }
                Err(PreparationError::Build(())) => {
                    prop_assert!(called.get() && refuse && accepted > 0 && attempts > 0);
                    prop_assert_eq!(state, initial);
                    prop_assert_eq!(budget, DelayBudget { attempts: attempts - 1, accepted });
                }
                Ok(returned) => {
                    prop_assert!(called.get() && !refuse && accepted > 0 && attempts > 0);
                    prop_assert_eq!(returned, (initial, receipt));
                    prop_assert_eq!(state, candidate);
                    prop_assert_eq!(budget, DelayBudget {
                        attempts: attempts - 1, accepted: accepted - 1,
                    });
                }
            }
        }

        #[test]
        fn budget_controls_build_and_commit(
            attempts: u64, accepted: u64, initial: u64, candidate: u64,
        ) {
            let mut state = initial;
            let mut budget = DelayBudget { attempts, accepted };
            let called = Cell::new(false);
            let result = prepare_delay(&mut state, &mut budget, |source| {
                called.set(true);
                prop_assert_eq!(*source, initial);
                Ok((candidate, initial))
            });
            match result {
                Err(PreparationError::Budget(refusal)) => {
                    prop_assert!(!called.get());
                    prop_assert_eq!(refusal, if accepted == 0 {
                        DelayRefusal::Delays
                    } else {
                        DelayRefusal::Attempts
                    });
                    prop_assert!(accepted == 0 || attempts == 0);
                    prop_assert_eq!(state, initial);
                    prop_assert_eq!(budget, DelayBudget { attempts, accepted });
                }
                Err(PreparationError::Build(error)) => return Err(error),
                Ok(prepared) => {
                    prop_assert!(called.get());
                    prop_assert!(accepted > 0 && attempts > 0);
                    prop_assert_eq!(prepared.commit(), (initial, initial));
                    prop_assert_eq!(state, candidate);
                    prop_assert_eq!(budget, DelayBudget {
                        attempts: attempts - 1, accepted: accepted - 1,
                    });
                }
            }
        }
    }

    #[test]
    fn build_refusal_preserves_source_and_spends_only_work() {
        let mut state = 3;
        let mut budget = DelayBudget {
            attempts: 2,
            accepted: 1,
        };
        let result = prepare_delay::<_, (), _>(&mut state, &mut budget, |_| Err("checker"));
        assert!(matches!(result, Err(PreparationError::Build("checker"))));
        assert_eq!(state, 3);
        assert_eq!(
            budget,
            DelayBudget {
                attempts: 1,
                accepted: 1
            }
        );
    }

    #[test]
    fn cancellation_preserves_source_and_spends_only_work() {
        let mut state = 3;
        let mut budget = DelayBudget {
            attempts: 2,
            accepted: 1,
        };
        {
            let prepared =
                prepare_delay(&mut state, &mut budget, |_| Ok::<_, ()>((4, ()))).unwrap();
            assert_eq!(*prepared.candidate(), 4);
        }
        assert_eq!(state, 3);
        assert_eq!(
            budget,
            DelayBudget {
                attempts: 1,
                accepted: 1
            }
        );
    }

    #[test]
    fn build_unwind_preserves_source_and_spends_only_work() {
        let mut state = 3;
        let mut budget = DelayBudget {
            attempts: 2,
            accepted: 1,
        };
        let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let _ = prepare_delay::<_, (), ()>(&mut state, &mut budget, |_| panic!("build"));
        }));
        assert!(result.is_err());
        assert_eq!(state, 3);
        assert_eq!(
            budget,
            DelayBudget {
                attempts: 1,
                accepted: 1
            }
        );
    }

    #[test]
    fn execution_unwind_preserves_source_and_spends_only_work() {
        let mut state = 3;
        let mut budget = DelayBudget {
            attempts: 2,
            accepted: 1,
        };
        let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let _ = execute_delay::<_, (), ()>(&mut state, &mut budget, |_| panic!("build"));
        }));
        assert!(result.is_err());
        assert_eq!(state, 3);
        assert_eq!(
            budget,
            DelayBudget {
                attempts: 1,
                accepted: 1
            }
        );
    }
}

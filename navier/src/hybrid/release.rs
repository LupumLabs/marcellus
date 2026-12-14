use minerva::metis::PetriFiring;

use super::{Acceptance, Occurrence, Particle, PreparedRelease, State};
use crate::periodic::PeriodicTransport;

#[derive(Debug)]
pub(super) enum PreparationError<E> {
    NoParticle,
    Check(E),
}

/// The firing remains live throughout candidate construction and checking.
pub(super) fn prepare<'a, E>(
    firing: PetriFiring<'a, ()>,
    state: &'a mut State,
    deposit: impl FnOnce(&[f64], Particle) -> Vec<f64>,
    check: impl FnOnce(&State, Occurrence) -> Result<Acceptance, E>,
) -> Result<PreparedRelease<'a>, PreparationError<E>> {
    let particle = match state.particle {
        Some(particle) => particle,
        None => return Err(PreparationError::NoParticle),
    };
    let dissolved = deposit(&state.dissolved, particle);
    let candidate = State {
        time: state.time,
        dissolved,
        particle: None,
    };
    let acceptance = match check(&candidate, Occurrence::Release { at: state.time }) {
        Ok(acceptance) => acceptance,
        Err(error) => return Err(PreparationError::Check(error)),
    };
    Ok(PreparedRelease {
        firing,
        state,
        candidate,
        acceptance,
    })
}

pub(super) fn deposit(model: &PeriodicTransport, source: &[f64], particle: Particle) -> Vec<f64> {
    let mut dissolved = source.to_vec();
    let coordinate = particle.position / model.length() * model.cells() as f64;
    let left = (coordinate.floor() as usize) % model.cells();
    let fraction = coordinate - coordinate.floor();
    let right = (left + 1) % model.cells();
    dissolved[left] += particle.salt_amount * (1.0 - fraction);
    dissolved[right] += particle.salt_amount * fraction;
    dissolved
}

#[cfg(test)]
mod tests {
    use std::{cell::Cell, panic::AssertUnwindSafe};

    use minerva::metis::{PetriExecution, PetriLimits, PetriNet};
    use proptest::prelude::*;

    use super::*;
    use crate::hybrid::{INITIAL, RELEASE};

    fn gate(remaining: u64) -> PetriExecution<'static, ()> {
        PetriNet::check(
            &INITIAL,
            &RELEASE,
            PetriLimits {
                places: 1,
                transitions: 1,
            },
        )
        .unwrap()
        .start((), remaining)
        .unwrap()
    }

    fn bits(state: &State) -> (u64, Vec<u64>, Option<(u64, u64)>) {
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

    fn receipt(occurrence: Occurrence) -> Acceptance {
        Acceptance {
            occurrence,
            total_salt: 7.0,
            mass_error: 0.0,
            minimum_dissolved: 1.0,
        }
    }

    proptest! {
        #[test]
        fn preparation_binds_checked_words_and_both_owners(
            time in any::<u64>(), position in any::<u64>(), stock in any::<u64>(),
            field in any::<[u64; 3]>(), deposited in any::<[u64; 3]>(),
            present in any::<bool>(), refused in any::<bool>(), commit in any::<bool>(),
            remaining in 1u64..=5,
        ) {
            let particle = Particle { position: f64::from_bits(position), salt_amount: f64::from_bits(stock) };
            let mut state = State {
                time: f64::from_bits(time),
                dissolved: field.map(f64::from_bits).to_vec(),
                particle: present.then_some(particle),
            };
            let initial = bits(&state);
            let expected = (time, deposited.to_vec(), None);
            let calls = Cell::new(0);
            let mut gate = gate(remaining);
            let returned = prepare(
                gate.prepare(0).unwrap(), &mut state,
                |source, observed| {
                    assert_eq!(calls.replace(1), 0);
                    assert_eq!(source.iter().map(|value| value.to_bits()).collect::<Vec<_>>(), field);
                    assert_eq!(observed.position.to_bits(), position);
                    assert_eq!(observed.salt_amount.to_bits(), stock);
                    deposited.map(f64::from_bits).to_vec()
                },
                |candidate, occurrence| {
                    assert_eq!(calls.replace(2), 1);
                    assert_eq!(bits(candidate), expected);
                    let Occurrence::Release { at } = occurrence else { panic!("release occurrence required") };
                    assert_eq!(at.to_bits(), time);
                    if refused { Err(17) } else { Ok(receipt(occurrence)) }
                },
            ).map(|prepared| {
                assert_eq!(bits(prepared.candidate()), expected);
                if commit { Some(prepared.commit()) } else { None }
            });
            match returned {
                Err(PreparationError::NoParticle) => {
                    prop_assert!(!present);
                    prop_assert_eq!(calls.get(), 0);
                }
                Err(PreparationError::Check(error)) => {
                    prop_assert!(present && refused);
                    prop_assert_eq!(error, 17);
                    prop_assert_eq!(calls.get(), 2);
                }
                Ok(retired) => {
                    prop_assert!(present && !refused);
                    prop_assert_eq!(calls.get(), 2);
                    if let Some((source, receipt)) = retired {
                        prop_assert!(commit);
                        prop_assert_eq!(bits(&source), initial.clone());
                        prop_assert_eq!(receipt.total_salt, 7.0);
                        prop_assert_eq!(receipt.mass_error, 0.0);
                        prop_assert_eq!(receipt.minimum_dissolved, 1.0);
                        let Occurrence::Release { at } = receipt.occurrence else { panic!("release occurrence required") };
                        prop_assert_eq!(at.to_bits(), time);
                    }
                }
            }
            let installed = present && !refused && commit;
            prop_assert_eq!(bits(&state), if installed { expected } else { initial });
            prop_assert_eq!(gate.marking(), if installed { &[0] } else { &[1] });
            prop_assert_eq!(gate.remaining(), remaining - u64::from(installed));
        }
    }

    #[test]
    fn numerical_unwind_releases_both_borrows_without_commit() {
        for stage in 0..2 {
            let mut state = State {
                time: 3.0,
                dissolved: vec![1.0; 3],
                particle: Some(Particle {
                    position: 0.0,
                    salt_amount: 2.0,
                }),
            };
            let initial = bits(&state);
            let mut gate = gate(1);
            let outcome = std::panic::catch_unwind(AssertUnwindSafe(|| {
                let prepared = prepare(
                    gate.prepare(0).unwrap(),
                    &mut state,
                    |source, _| {
                        assert_ne!(stage, 0, "deposit unwind");
                        source.to_vec()
                    },
                    |_, occurrence| {
                        assert_ne!(stage, 1, "checker unwind");
                        Ok::<_, ()>(receipt(occurrence))
                    },
                );
                drop(prepared);
            }));
            assert!(outcome.is_err());
            assert_eq!(bits(&state), initial);
            assert_eq!(gate.marking(), &[1]);
            assert_eq!(gate.remaining(), 1);
            assert!(gate.prepare(0).is_ok());
        }
    }

    #[test]
    fn deposit_wraps_and_keeps_zero_weight_additions() {
        let model = PeriodicTransport::new(4, 4.0, 0.0, 0.0).unwrap();
        let wrapped = deposit(
            &model,
            &[0.0, 1.0, 2.0, 3.0],
            Particle {
                position: 3.5,
                salt_amount: 2.0,
            },
        );
        assert_eq!(wrapped, [1.0, 1.0, 2.0, 4.0]);
        let centered = deposit(
            &model,
            &[0.0, -0.0, -0.0, 0.0],
            Particle {
                position: 0.0,
                salt_amount: 2.0,
            },
        );
        assert_eq!(centered[0], 2.0);
        assert_eq!(centered[1].to_bits(), 0.0_f64.to_bits());
        assert_eq!(centered[2].to_bits(), (-0.0_f64).to_bits());
    }
}

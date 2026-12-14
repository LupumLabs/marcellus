use super::*;
use crate::free_surface::{Chart, PACKET_BYTES, Parameters24, Q44Phase};
use num_bigint::BigInt;
use proptest::prelude::*;

fn packet(sequence: u16, before: Q44Phase, after: Q44Phase, swap: bool) -> [u8; PACKET_BYTES] {
    let mut bytes = [0; PACKET_BYTES];
    bytes[..8].copy_from_slice(b"RQ103P01");
    bytes[8..10].copy_from_slice(&sequence.to_le_bytes());
    bytes[10] = 1;
    bytes[11] = u8::from(swap);
    for (index, word) in before.words().into_iter().chain(after.words()).enumerate() {
        bytes[12 + 8 * index..20 + 8 * index].copy_from_slice(&word.to_le_bytes());
    }
    bytes
}

fn owner(masses: &[CellMass]) -> History {
    let p = Parameters24::new([[1, 1]; 5]).unwrap();
    let initial = InitialCore::new(Chart::Cubic, Q44Phase::ZERO, Q44Phase::ZERO);
    History::new(
        Producer::new(p, initial).unwrap(),
        Shutter::new(masses).unwrap(),
    )
}

fn request() -> Request {
    Request {
        footprint: Footprint::Rectangle(Rectangle::new([-32768, 0], [32768, 65536]).unwrap()),
        observable: Observable::Height,
        premises: Premises {
            initial: Some(InitialBound::BeforeFirstEvent { radius_q32: 0 }),
            load_mismatch_q32: Some(0),
            physical_discrepancy_q32: Some(0),
            residual_root_q32: 1 << 26,
        },
        tolerance_q32: u64::MAX,
    }
}

fn state_premises() -> StatePremises {
    StatePremises {
        initial: InitialBound::BeforeFirstEvent { radius_q32: 0 },
        load_mismatch_q32: 0,
        residual_root_q32: 1 << 26,
    }
}

fn reading(accuracy: Accuracy<'_>) -> Reading<'_> {
    match accuracy {
        Accuracy::Pass(reading) | Accuracy::Inconclusive(reading) => reading,
        Accuracy::OutsideContract(error) => panic!("unexpected refusal: {error:?}"),
    }
}

#[test]
fn shutter_retains_original_mass_and_ordered_coverage_refusals() {
    assert!(matches!(
        Shutter::new(&[]),
        Err(OutsideContract::EmptyShutter)
    ));
    assert!(matches!(
        Shutter::new(&[CellMass {
            original: 0,
            covered: 0
        }]),
        Err(OutsideContract::ZeroOriginalMass)
    ));
    assert!(matches!(
        Shutter::new(&[CellMass {
            original: 1,
            covered: 2
        }]),
        Err(OutsideContract::Coverage)
    ));
    assert!(matches!(
        Shutter::new(
            &[CellMass {
                original: 1,
                covered: 1
            }; CELLS + 1]
        ),
        Err(OutsideContract::WorkLimit)
    ));
    let history = owner(&[
        CellMass {
            original: 7,
            covered: 0,
        },
        CellMass {
            original: 5,
            covered: 3,
        },
    ]);
    assert_eq!(
        (
            history.shutter().original_mass(),
            history.shutter().covered_mass(),
            history.shutter().missing_mass()
        ),
        (12, 3, 9)
    );
    assert!(matches!(
        history.accuracy(request()),
        Accuracy::OutsideContract(OutsideContract::IncompleteHistory)
    ));
}

#[test]
fn actual_successes_accumulate_signed_endpoint_exposure_and_source_charges() {
    let mut history = owner(&[
        CellMass {
            original: 7,
            covered: 0,
        },
        CellMass {
            original: 5,
            covered: 3,
        },
    ]);
    let mut budget = UpdateBudget::new(2);
    let force = Q44Phase::from_words([1 << 26, (-((1_i64) << 26)) as u64]);
    let first = history
        .advance(&packet(0, Q44Phase::ZERO, force, false), &mut budget)
        .unwrap();
    let second = history
        .advance(&packet(1, force, force, true), &mut budget)
        .unwrap();
    let reading = reading(history.accuracy(request()));
    assert!(std::ptr::eq(reading.history(), &history));
    assert_eq!(reading.history().completed(), 2);
    assert_eq!(
        reading.source_residual_squared_q80(),
        first.charge.residual_squared + second.charge.residual_squared
    );
    assert_eq!(
        reading.source_forcing_squared_q80(),
        first.charge.forcing_squared + second.charge.forcing_squared
    );
    let phases = reading.phase_numerators();
    for (phase, numerator) in phases.iter().enumerate() {
        let a = second.reconstruction.eta_start.words[phase] as i64;
        let b = second.reconstruction.eta_end.words[phase] as i64;
        let expected = 3 * (BigInt::from(a) + BigInt::from(b));
        let actual = if numerator.negative {
            -BigInt::from(numerator.magnitude)
        } else {
            BigInt::from(numerator.magnitude)
        };
        assert_eq!(actual, expected);
    }
    assert!(reading.covered_error_q32() > 0);
    assert!(reading.missing_error_q32() > 0);
    assert_eq!(
        reading.accuracy_radius_q32(),
        reading.covered_error_q32() + reading.missing_error_q32() + reading.physical_error_q32()
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn rejected_packets_and_accounting_refusals_preserve_successful_prefix() {
    let mut history = owner(
        &[CellMass {
            original: 1,
            covered: 1,
        }; 2],
    );
    let mut budget = UpdateBudget::new(3);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    let before = format!("{history:?}");
    assert_eq!(
        history.advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget
        ),
        Err(AdvanceError::Producer(super::super::Error::Sequence))
    );
    assert_eq!(format!("{history:?}"), before);
    assert_eq!(history.completed, 1);
    // Force the guarded scratch-accounting branch without installing a new cell.
    history.accumulation.residual_q80 = u128::MAX;
    let before = format!("{history:?}");
    assert_eq!(
        history.advance(
            &packet(1, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut budget
        ),
        Err(AdvanceError::OutsideContract(OutsideContract::Arithmetic))
    );
    assert_eq!(format!("{history:?}"), before);
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn completion_uses_its_own_ordinal_across_packet_sequence_wrap() {
    let mut history = owner(
        &[CellMass {
            original: 1,
            covered: 1,
        }; 2],
    );
    history.producer.sequence = u16::MAX;
    let mut budget = UpdateBudget::new(3);
    history
        .advance(
            &packet(u16::MAX, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    assert_eq!((history.completed(), history.producer().sequence()), (2, 1));
    assert!(matches!(history.accuracy(request()), Accuracy::Pass(_)));
    let before = format!("{history:?}");
    assert_eq!(
        history.advance(
            &packet(1, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget
        ),
        Err(AdvanceError::OutsideContract(OutsideContract::WorkLimit))
    );
    assert_eq!(format!("{history:?}"), before);
    assert_eq!(budget.remaining(), 1);
}

#[test]
fn accuracy_equality_is_inconclusive_and_missing_premises_are_not_zero() {
    let mut history = owner(&[CellMass {
        original: 3,
        covered: 1,
    }]);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    let mut req = request();
    let radius = reading(history.accuracy(req)).accuracy_radius_q32();
    req.tolerance_q32 = radius;
    assert!(matches!(history.accuracy(req), Accuracy::Inconclusive(_)));
    req.tolerance_q32 = radius + 1;
    assert!(matches!(history.accuracy(req), Accuracy::Pass(_)));
    req.premises.initial = None;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingInitialBound)
    ));
    req = request();
    req.premises.load_mismatch_q32 = None;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingLoadMismatch)
    ));
    req = request();
    req.premises.physical_discrepancy_q32 = None;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingPhysicalDiscrepancy)
    ));
    req = request();
    req.premises.residual_root_q32 = 0;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::RootWitness)
    ));
}

#[test]
fn post_event_initialization_omits_only_the_first_jump_and_adds_mismatch_once() {
    let mut history = owner(
        &[CellMass {
            original: 5,
            covered: 5,
        }; 2],
    );
    let force = Q44Phase::from_words([1 << 27, 0]);
    let mut budget = UpdateBudget::new(2);
    history
        .advance(&packet(0, Q44Phase::ZERO, force, true), &mut budget)
        .unwrap();
    history
        .advance(&packet(1, force, force, true), &mut budget)
        .unwrap();
    let mut req = request();
    let pre = reading(history.accuracy(req)).state_error_q32().unwrap();
    req.premises.initial = Some(InitialBound::AfterFirstEvent { radius_q32: 0 });
    let post = reading(history.accuracy(req)).state_error_q32().unwrap();
    assert!(post < pre);
    req.premises.load_mismatch_q32 = Some(1234);
    assert_eq!(
        reading(history.accuracy(req)).state_error_q32(),
        Some(post + 1234)
    );
    req.premises.physical_discrepancy_q32 = Some(91);
    let r = reading(history.accuracy(req));
    assert_eq!(
        r.accuracy_radius_q32(),
        r.covered_error_q32() + r.missing_error_q32() + r.physical_error_q32()
    );
}

#[test]
fn exact_nulls_keep_independent_physical_discrepancy() {
    let mut history = owner(&[CellMass {
        original: 11,
        covered: 0,
    }]);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    let mut req = request();
    req.premises.initial = None;
    req.premises.load_mismatch_q32 = None;
    req.premises.physical_discrepancy_q32 = Some(37);
    req.footprint = Footprint::WholePeriod;
    let r = reading(history.accuracy(req));
    assert_eq!(r.state_error_q32(), None);
    assert_eq!(
        (
            r.covered_error_q32(),
            r.missing_error_q32(),
            r.accuracy_radius_q32()
        ),
        (0, 0, 37)
    );
    req.footprint = request().footprint;
    req.observable = Observable::SlopeY;
    let r = reading(history.accuracy(req));
    assert_eq!(r.state_error_q32(), None);
    assert_eq!(r.accuracy_radius_q32(), 37);
}

#[test]
fn consuming_a_completed_observation_restores_continuation_authority() {
    let mut history = owner(&[CellMass {
        original: 1,
        covered: 1,
    }]);
    let mut budget = UpdateBudget::new(2);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut budget,
        )
        .unwrap();
    let snapshot = format!("{:?}", history.producer());
    let mut producer = history.into_producer();
    assert_eq!(format!("{producer:?}"), snapshot);
    let receipt = producer
        .advance(
            &packet(1, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    assert_eq!(receipt.reconstruction.sequence, 1);
    assert_eq!(producer.sequence(), 2);
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn mixed_typed_refusals_preserve_the_completed_source_readout() {
    let mut history = owner(&[
        CellMass {
            original: 3,
            covered: 1,
        },
        CellMass {
            original: 5,
            covered: 2,
        },
    ]);
    let force = Q44Phase::from_words([1 << 26, 0]);
    let mut budget = UpdateBudget::new(4);
    let first = history
        .advance(&packet(0, Q44Phase::ZERO, force, false), &mut budget)
        .unwrap();
    let prefix = format!("{history:?}");
    assert!(matches!(
        history.advance(&[], &mut budget),
        Err(AdvanceError::Producer(_))
    ));
    assert_eq!(format!("{history:?}"), prefix);
    assert_eq!(budget.remaining(), 2);
    assert!(matches!(
        history.advance(&packet(0, force, force, false), &mut budget),
        Err(AdvanceError::Producer(super::super::Error::Sequence))
    ));
    assert_eq!(format!("{history:?}"), prefix);
    assert_eq!(budget.remaining(), 1);
    let second = history
        .advance(&packet(1, force, force, true), &mut budget)
        .unwrap();
    let r = reading(history.accuracy(request()));
    assert_eq!(
        r.source_residual_squared_q80(),
        first.charge.residual_squared + second.charge.residual_squared
    );
    assert_eq!(
        r.source_forcing_squared_q80(),
        first.charge.forcing_squared + second.charge.forcing_squared
    );
    assert_eq!(
        r.accuracy_radius_q32(),
        r.covered_error_q32() + r.missing_error_q32() + r.physical_error_q32()
    );
    assert_eq!(history.completed(), 2);
    assert_eq!(budget.remaining(), 0);
    let completed = format!("{history:?}");
    assert_eq!(
        history.advance(&packet(2, force, force, false), &mut budget),
        Err(AdvanceError::OutsideContract(OutsideContract::WorkLimit))
    );
    assert_eq!(format!("{history:?}"), completed);
}

#[test]
fn primary_slope_envelope_reuses_state_radius_and_original_masses() {
    let mut history = owner(&[CellMass {
        original: 7,
        covered: 3,
    }]);
    let premises = state_premises();
    assert!(matches!(
        history.slope_envelope(premises),
        Err(OutsideContract::IncompleteHistory)
    ));
    let force = Q44Phase::from_words([1 << 26, 0]);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, force, true),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    let state = reading(history.accuracy(request()))
        .state_error_q32()
        .unwrap();
    let envelope = history.slope_envelope(premises).unwrap();
    assert!(std::ptr::eq(envelope.history(), &history));
    assert_eq!(envelope.premises(), premises);
    assert_eq!(envelope.uniform_error_q32().raw(), 2 * state);
    assert_eq!(
        envelope.uniform_reference_q32().raw(),
        2 * (history.accumulation.height_q32 + state)
    );
    assert_eq!(
        (
            envelope.original_mass(),
            envelope.covered_mass(),
            envelope.missing_mass()
        ),
        (7, 3, 4)
    );
}

#[test]
fn primary_slope_zero_coverage_and_scalar_nulls_do_not_bypass_state_bounds() {
    let mut history = owner(&[CellMass {
        original: 7,
        covered: 0,
    }]);
    let force = Q44Phase::from_words([1 << 26, 0]);
    history
        .advance(
            &packet(0, Q44Phase::ZERO, force, false),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    let mut scalar = request();
    scalar.footprint = Footprint::WholePeriod;
    scalar.premises.initial = None;
    scalar.premises.load_mismatch_q32 = None;
    assert_eq!(reading(history.accuracy(scalar)).state_error_q32(), None);
    scalar.observable = Observable::SlopeY;
    assert_eq!(reading(history.accuracy(scalar)).accuracy_radius_q32(), 0);
    let envelope = history.slope_envelope(state_premises()).unwrap();
    assert!(envelope.uniform_error_q32().raw() > 0);
    assert!(envelope.uniform_reference_q32().raw() > 0);
    assert_eq!(
        (
            envelope.original_mass(),
            envelope.covered_mass(),
            envelope.missing_mass()
        ),
        (7, 0, 7)
    );
    let mut insufficient = state_premises();
    insufficient.residual_root_q32 = 0;
    assert!(matches!(
        history.slope_envelope(insufficient),
        Err(OutsideContract::RootWitness)
    ));
}

#[test]
fn primary_slope_omits_only_first_jump_and_adds_load_once() {
    let mut history = owner(
        &[CellMass {
            original: 5,
            covered: 3,
        }; 2],
    );
    let force = Q44Phase::from_words([1 << 27, 0]);
    let mut budget = UpdateBudget::new(2);
    history
        .advance(&packet(0, Q44Phase::ZERO, force, true), &mut budget)
        .unwrap();
    history
        .advance(&packet(1, force, force, true), &mut budget)
        .unwrap();
    let mut premises = state_premises();
    let before = history.slope_envelope(premises).unwrap();
    let before_error = before.uniform_error_q32().raw();
    premises.initial = InitialBound::AfterFirstEvent { radius_q32: 0 };
    let after = history.slope_envelope(premises).unwrap();
    let after_error = after.uniform_error_q32().raw();
    let after_reference = after.uniform_reference_q32().raw();
    assert!(after_error < before_error);
    premises.load_mismatch_q32 = 1234;
    let loaded = history.slope_envelope(premises).unwrap();
    assert_eq!(loaded.uniform_error_q32().raw(), after_error + 2 * 1234);
    assert_eq!(
        loaded.uniform_reference_q32().raw(),
        after_reference + 2 * 1234
    );
}

#[test]
fn scalar_refusal_order_is_preserved_by_shared_state_helpers() {
    let mut history = owner(&[CellMass {
        original: 1,
        covered: 1,
    }]);
    let mut req = request();
    req.premises.physical_discrepancy_q32 = None;
    req.premises.initial = None;
    req.premises.load_mismatch_q32 = None;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::IncompleteHistory)
    ));
    history
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut UpdateBudget::new(1),
        )
        .unwrap();
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingPhysicalDiscrepancy)
    ));
    req.premises.physical_discrepancy_q32 = Some(0);
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingInitialBound)
    ));
    req.premises.initial = Some(InitialBound::AfterFirstEvent { radius_q32: 0 });
    // Exercise ordering even for a private inconsistent scratch value.
    history.accumulation.first_jump_q64 = 1;
    history.accumulation.jump_q64 = 0;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::Arithmetic)
    ));
    history.accumulation.first_jump_q64 = 0;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::MissingLoadMismatch)
    ));
    req.premises.load_mismatch_q32 = Some(0);
    req.premises.residual_root_q32 = 0;
    assert!(matches!(
        history.accuracy(req),
        Accuracy::OutsideContract(OutsideContract::RootWitness)
    ));
    req.footprint = Footprint::WholePeriod;
    req.premises.initial = None;
    req.premises.load_mismatch_q32 = None;
    assert_eq!(reading(history.accuracy(req)).state_error_q32(), None);
}

#[test]
fn primary_slope_preserves_advanced_owner_refusals_and_continuation() {
    let mut initial = owner(&[CellMass {
        original: 1,
        covered: 1,
    }])
    .into_producer();
    let mut budget = UpdateBudget::new(4);
    initial
        .advance(
            &packet(0, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    let current = initial.current();
    let mut history = History::new(
        initial,
        Shutter::new(&[CellMass {
            original: 7,
            covered: 3,
        }])
        .unwrap(),
    );
    assert_eq!(history.start(), current);
    let prefix = format!("{history:?}");
    assert!(history.advance(&[], &mut budget).is_err());
    assert_eq!(format!("{history:?}"), prefix);
    history
        .advance(
            &packet(1, Q44Phase::ZERO, Q44Phase::ZERO, true),
            &mut budget,
        )
        .unwrap();
    {
        let envelope = history.slope_envelope(state_premises()).unwrap();
        assert_eq!(envelope.history().producer().sequence(), 2);
        assert_eq!(envelope.original_mass(), 7);
    }
    let mut resumed = history.into_producer();
    resumed
        .advance(
            &packet(2, Q44Phase::ZERO, Q44Phase::ZERO, false),
            &mut budget,
        )
        .unwrap();
    assert_eq!(resumed.sequence(), 3);
    assert_eq!(budget.remaining(), 0);
}

proptest! {
    #[test]
    fn upward_division_encloses_and_is_least(numerator in any::<u128>(), denominator in 1_u128..=u128::MAX) {
        let quotient = ceil_div(numerator, denominator).unwrap();
        let n = BigInt::from(numerator);
        let d = BigInt::from(denominator);
        let q = BigInt::from(quotient);
        prop_assert!(n <= &q * &d);
        if quotient > 0 { prop_assert!((q - 1) * d < n); }
    }
}

use super::*;
use navier::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn q(value: i64) -> Q {
    Q::from_integer(BigInt::from(value))
}
fn integer<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, d| (n << 64_usize) + d)
}
fn ratio(value: SquaredRatio<'_>) -> Q {
    Q::new(
        integer(value.numerator()),
        integer(value.denominator().register()),
    )
}
fn assessed<'r, 'o>(receipt: &'r Receipt<'o>) -> SquaredResidualCharge<'r, 'o> {
    let mut assessment = receipt.residual_assessment();
    assessment
        .advance(usize::MAX, &mut Budget::new(RESIDUAL_WORK_BOUND))
        .unwrap();
    match assessment.finish() {
        ResidualOutcome::Complete(charge) => charge,
        other => panic!("{other:?}"),
    }
}
fn empty_witness() -> RieszWitnessProposal {
    RieszWitnessProposal::from_bits([[[[0; 8]; 3]; 2]; 3], [[[[0; 8]; 3]; 2]; 3])
}
fn signed_witness() -> RieszWitnessProposal {
    let mut f = [[[[0; 8]; 3]; 2]; 3];
    let mut g = f;
    for mode in 0..MODES {
        for phase in 0..2 {
            f[mode][phase][0][0] = (0.0625 * (mode + 1) as f64).to_bits();
            f[mode][phase][2][7] = (-0.03125 * (phase + 1) as f64).to_bits();
            g[mode][phase][1][6] = 0.125_f64.to_bits();
        }
    }
    RieszWitnessProposal::from_bits(f, g)
}
fn completed<'q, 'w, 'r, 'o>(
    charge: &'q SquaredResidualCharge<'r, 'o>,
    witness: &'w RieszWitnessProposal,
) -> MomentumRieszInterval<'q, 'w, 'r, 'o> {
    let mut assessment = charge.riesz_assessment(witness);
    assessment
        .advance(usize::MAX, &mut Budget::new(RIESZ_WORK_BOUND))
        .unwrap();
    match assessment.finish() {
        RieszOutcome::Complete(value) => value,
        other => panic!("{other:?}"),
    }
}
fn charge_words(charge: &SquaredResidualCharge<'_, '_>) -> Vec<u64> {
    let mut words = Vec::new();
    for value in [
        charge.poloidal(),
        charge.transverse(),
        charge.kinematic(),
        charge.total(),
    ] {
        words.extend_from_slice(value.numerator().limbs());
        words.extend_from_slice(value.denominator().register().limbs());
    }
    words
}

#[test]
fn zero_witness_is_complete_and_can_improve_the_old_direct_charge() {
    let op = operator(2);
    let mut source = [ModeCoefficients::ZERO; MODES];
    source[0].height = [0.125, -0.25];
    let mut owner = op.state(source, 0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    let before = charge_words(&charge);
    let witness = empty_witness();
    assert_eq!(witness.f_bits(), &[[[[0; 8]; 3]; 2]; 3]);
    assert_eq!(witness.g_bits(), &[[[[0; 8]; 3]; 2]; 3]);
    let interval = completed(&charge, &witness);
    let old = ratio(charge.poloidal()) + ratio(charge.transverse());
    assert_eq!(ratio(interval.lower()), q(0));
    assert!(ratio(interval.upper()) >= q(0));
    assert!(ratio(interval.upper()) < old);
    assert!(std::ptr::eq(interval.charge(), &charge));
    assert!(std::ptr::eq(interval.witness(), &witness));
    assert!(std::ptr::eq(
        interval.lower().denominator(),
        interval.upper().denominator()
    ));
    assert_eq!(charge_words(&charge), before);
}

#[test]
fn signed_poor_witness_is_valid_and_falls_back_to_the_old_zero_charge() {
    let op = operator(2);
    let mut owner = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let charge = assessed(pending.receipt());
    for sign in [-1.0, 1.0] {
        let mut f = [[[[0; 8]; 3]; 2]; 3];
        let mut g = f;
        f[0][0][0][0] = (sign * 2.0_f64.powi(120)).to_bits();
        g[2][1][2][7] = (-sign * 0.125).to_bits();
        let witness = RieszWitnessProposal::from_bits(f, g);
        let interval = completed(&charge, &witness);
        assert_eq!(ratio(interval.lower()), q(0));
        assert_eq!(ratio(interval.upper()), q(0));
    }
}

#[test]
fn partitioned_advance_and_partial_finish_retain_both_immutable_loans() {
    let op = operator(2);
    let mut owner = op.rest(0.0).unwrap();
    let mut first = [Traction::ZERO; MODES];
    first[1].normal = [0.125, -0.25];
    first[2].shear[0] = [-0.0625, 0.03125];
    let cell = op
        .traction_cell(0.0, 0.125, first, [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let charge = assessed(pending.receipt());
    let before = charge_words(&charge);
    let witness = signed_witness();
    let direct = completed(&charge, &witness);
    let mut assessment = match charge.riesz_assessment(&witness).finish() {
        RieszOutcome::Pending(value) => value,
        other => panic!("{other:?}"),
    };
    let mut work = Budget::new(RIESZ_WORK_BOUND);
    let quotas = [0, 1, 17, 2048, 7];
    let mut iteration = 0;
    while assessment.progress().stage != RieszStage::Complete {
        assessment
            .advance(quotas[iteration % quotas.len()], &mut work)
            .unwrap();
        assert!(std::ptr::eq(assessment.charge(), &charge));
        assert!(std::ptr::eq(assessment.witness(), &witness));
        iteration += 1;
    }
    assert_eq!(work.remaining(), 0);
    assert_eq!(assessment.progress().completed_batches, RIESZ_BATCH_BOUND);
    let interval = match assessment.finish() {
        RieszOutcome::Complete(value) => value,
        other => panic!("{other:?}"),
    };
    assert_eq!(ratio(interval.lower()), ratio(direct.lower()));
    assert_eq!(ratio(interval.upper()), ratio(direct.upper()));
    assert!(ratio(interval.lower()) <= ratio(interval.upper()));
    assert!(ratio(interval.upper()) <= ratio(charge.poloidal()) + ratio(charge.transverse()));
    assert_eq!(charge_words(&charge), before);
}

#[test]
fn work_precedes_cancellation_and_zero_quota_or_complete_does_not_poll() {
    let op = operator(2);
    let mut owner = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    let before = charge_words(&charge);
    let witness = empty_witness();
    let mut assessment = charge.riesz_assessment(&witness);
    let progress = assessment.progress();
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut short = Budget::with_cancellation(127, cancellation.clone());
    assert_eq!(assessment.advance(1, &mut short), Err(RieszRefusal::Budget));
    assert_eq!(short.remaining(), 127);
    assert_eq!(assessment.progress(), progress);
    let mut cancelled = Budget::with_cancellation(128, cancellation);
    assert_eq!(assessment.advance(0, &mut cancelled), Ok(()));
    assert_eq!(cancelled.remaining(), 128);
    assert_eq!(
        assessment.advance(1, &mut cancelled),
        Err(RieszRefusal::Cancelled)
    );
    assert_eq!(cancelled.remaining(), 0);
    assert_eq!(assessment.progress(), progress);
    assert_eq!(assessment.refusal(), None);
    assessment
        .advance(usize::MAX, &mut Budget::new(RIESZ_WORK_BOUND))
        .unwrap();
    let complete = assessment.progress();
    assert_eq!(assessment.advance(usize::MAX, &mut cancelled), Ok(()));
    assert_eq!(assessment.progress(), complete);
    assert_eq!(cancelled.remaining(), 0);
    let interval = match assessment.finish() {
        RieszOutcome::Complete(value) => value,
        other => panic!("{other:?}"),
    };
    assert_eq!(ratio(interval.upper()), q(0));
    assert_eq!(charge_words(&charge), before);
}

#[test]
fn witness_window_edges_and_nonfinite_refusals_preserve_charge_and_proposal() {
    let op = operator(2);
    let mut owner = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = owner
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    let before = charge_words(&charge);
    for (word, second, accepted) in [
        ((-0.0_f64).to_bits(), 0_u64, true),
        (2.0_f64.powi(-255).to_bits(), 1.0_f64.to_bits(), true),
        (2.0_f64.powi(255).to_bits(), 0, true),
        (2.0_f64.powi(-256).to_bits(), 0, false),
        (2.0_f64.powi(256).to_bits(), 0, false),
    ] {
        let mut f = [[[[0; 8]; 3]; 2]; 3];
        f[0][0][0][0] = word;
        f[0][0][0][1] = second;
        let witness = RieszWitnessProposal::from_bits(f, [[[[0; 8]; 3]; 2]; 3]);
        let mut assessment = charge.riesz_assessment(&witness);
        let result = assessment.advance(638, &mut Budget::new(RIESZ_WORK_BOUND));
        if accepted {
            assert_eq!(result, Ok(()));
            assert_eq!(assessment.progress().stage, RieszStage::ModeFactors);
        } else {
            assert!(matches!(
                result,
                Err(RieszRefusal::Terminal(RieszTerminal::InputCapacity {
                    domain: RieszInputDomain::Witness,
                    ..
                }))
            ));
        }
        assert!(std::ptr::eq(assessment.charge(), &charge));
        assert_eq!(witness.f_bits()[0][0][0][0], word);
    }
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let mut g = [[[[0; 8]; 3]; 2]; 3];
        g[2][1][2][7] = value.to_bits();
        let witness = RieszWitnessProposal::from_bits([[[[0; 8]; 3]; 2]; 3], g);
        let mut assessment = charge.riesz_assessment(&witness);
        let reason = RieszTerminal::Nonfinite {
            domain: RieszInputDomain::Witness,
            word: 287,
        };
        assert_eq!(
            assessment.advance(usize::MAX, &mut Budget::new(RIESZ_WORK_BOUND)),
            Err(RieszRefusal::Terminal(reason))
        );
        let progress = assessment.progress();
        let mut no_debit = Budget::new(u64::MAX);
        assert_eq!(
            assessment.advance(usize::MAX, &mut no_debit),
            Err(RieszRefusal::Terminal(reason))
        );
        assert_eq!(no_debit.remaining(), u64::MAX);
        assert_eq!(assessment.progress(), progress);
        match assessment.finish() {
            RieszOutcome::Refused {
                assessment,
                reason: actual,
            } => {
                assert_eq!(actual, reason);
                assert!(std::ptr::eq(assessment.charge(), &charge));
                assert!(std::ptr::eq(assessment.witness(), &witness));
            }
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(charge_words(&charge), before);
}

#[test]
fn original_duration_and_witness_scales_are_independent_of_recorded_clocks() {
    let op = operator(2);
    let witness = signed_witness();
    let mut results = Vec::new();
    for start in [0.0, 1e12] {
        let mut owner = op.rest(start).unwrap();
        let mut last = [Traction::ZERO; MODES];
        last[0].normal = [0.125, -0.25];
        let cell = op
            .traction_cell(start, 0.1, [Traction::ZERO; MODES], last)
            .unwrap();
        let pending = owner
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        let charge = assessed(pending.receipt());
        let interval = completed(&charge, &witness);
        if start != 0.0 {
            assert_ne!(
                (pending.receipt().stage_times()[1] - start).to_bits(),
                pending.receipt().duration().to_bits()
            );
        }
        results.push((ratio(interval.lower()), ratio(interval.upper())));
    }
    assert_eq!(results[0], results[1]);
}

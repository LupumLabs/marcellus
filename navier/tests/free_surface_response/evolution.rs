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
        .fold(BigInt::from(0), |n, digit| (n << 64_usize) + digit)
}

fn ratio(value: SquaredRatio<'_>) -> Q {
    Q::new(
        integer(value.numerator()),
        integer(value.denominator().register()),
    )
}

// Independent unnormalized binary64 rational oracle: no production decoder,
// register arithmetic, rounded timestamp difference or decimal approximation.
fn dyadic(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    let fraction = bits & ((1_u64 << 52) - 1);
    assert!(exponent < 2047 && bits >> 63 == 0);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074)
    } else {
        ((1_u64 << 52) | fraction, exponent - 1075)
    };
    if power < 0 {
        Q::new(BigInt::from(mantissa), BigInt::from(1) << (-power) as usize)
    } else {
        Q::from_integer(BigInt::from(mantissa) << power as usize)
    }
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

fn expected(charge: &SquaredResidualCharge<'_, '_>) -> Q {
    q(4) * (ratio(charge.poloidal()) + ratio(charge.transverse()))
        + q(8) * dyadic(charge.receipt().duration().to_bits()) * ratio(charge.kinematic())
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
fn exact_affine_allowance_matches_independent_rational_oracle() {
    let op = operator(2);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut source = [ModeCoefficients::ZERO; MODES];
        for (mode, values) in source.iter_mut().enumerate() {
            values.height = [(mode + 1) as f64 / 64.0, -0.03125];
            values.poloidal[0] = [0.0625, -0.125];
            values.transverse[0] = [-0.03125, 0.015625];
        }
        let mut state = op.state(source, 0.0).unwrap();
        let first = [Traction {
            normal: [0.03, -0.04],
            shear: [[0.01, -0.02], [0.05, -0.06]],
        }; MODES];
        let last = [Traction {
            normal: [-0.02, 0.05],
            shear: [[-0.03, 0.01], [0.02, 0.04]],
        }; MODES];
        let cell = op.traction_cell(0.0, 0.03125, first, last).unwrap();
        let pending = state
            .prepare(&cell, method, Limits::default(), &mut budget())
            .unwrap();
        let charge = assessed(pending.receipt());
        let before = charge_words(&charge);
        let mut work = Budget::new(EVOLUTION_WORK_BOUND);
        let bound = charge.evolution_energy_bound(&mut work).unwrap();
        assert_eq!(bound.initial_squared_multiplier(), 4);
        assert!(std::ptr::eq(bound.charge(), &charge));
        assert_eq!(ratio(bound.residual_allowance()), expected(&charge));
        assert!(ratio(charge.kinematic()) > q(0));
        assert!(
            ratio(bound.residual_allowance())
                > q(4) * (ratio(charge.poloidal()) + ratio(charge.transverse()))
        );
        assert_eq!(work.remaining(), 0);
        assert_eq!(charge_words(&charge), before);
    }
}

#[test]
fn zero_residual_retains_initial_squared_multiplier_four() {
    let op = operator(2);
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    let bound = charge
        .evolution_energy_bound(&mut Budget::new(EVOLUTION_WORK_BOUND))
        .unwrap();
    assert_eq!(bound.initial_squared_multiplier(), 4);
    assert_eq!(ratio(bound.residual_allowance()), q(0));
    assert!(std::ptr::eq(bound.charge().receipt(), pending.receipt()));
}

#[test]
fn original_duration_controls_allowance_despite_rounded_recorded_clocks() {
    let op = operator(2);
    let mut allowances = Vec::new();
    let mut first = [Traction::ZERO; MODES];
    let mut last = first;
    first[0].normal = [0.125, -0.25];
    last[0].shear[0] = [0.25, -0.125];
    for start in [0.0, 1e12] {
        let mut state = op.rest(start).unwrap();
        let cell = op.traction_cell(start, 0.1, first, last).unwrap();
        let pending = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap();
        let charge = assessed(pending.receipt());
        let bound = charge
            .evolution_energy_bound(&mut Budget::new(EVOLUTION_WORK_BOUND))
            .unwrap();
        let actual = ratio(bound.residual_allowance());
        assert_eq!(actual, expected(&charge));
        assert!(
            charge
                .chart()
                .clock_defect_nonzero
                .iter()
                .any(|value| *value)
        );
        if start != 0.0 {
            let rounded_duration = pending.receipt().stage_times()[1] - start;
            assert_ne!(
                rounded_duration.to_bits(),
                pending.receipt().duration().to_bits()
            );
            assert_ne!(
                actual,
                q(4) * (ratio(charge.poloidal()) + ratio(charge.transverse()))
                    + q(8) * dyadic(rounded_duration.to_bits()) * ratio(charge.kinematic())
            );
        }
        allowances.push(actual);
    }
    assert_eq!(allowances[0], allowances[1]);
}

#[test]
fn budget_and_cancellation_refusals_preserve_completed_evidence() {
    let op = operator(2);
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let pending = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let charge = assessed(pending.receipt());
    let before = charge_words(&charge);
    let chart = charge.chart();
    let mut short = Budget::new(EVOLUTION_WORK_BOUND - 1);
    assert!(matches!(
        charge.evolution_energy_bound(&mut short),
        Err(EvolutionEnergyRefusal::Budget)
    ));
    assert_eq!(short.remaining(), EVOLUTION_WORK_BOUND - 1);
    let cancel = Cancellation::default();
    cancel.cancel();
    let mut empty = Budget::with_cancellation(0, cancel.clone());
    assert!(matches!(
        charge.evolution_energy_bound(&mut empty),
        Err(EvolutionEnergyRefusal::Budget)
    ));
    let mut cancelled = Budget::with_cancellation(EVOLUTION_WORK_BOUND, cancel);
    assert!(matches!(
        charge.evolution_energy_bound(&mut cancelled),
        Err(EvolutionEnergyRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    assert_eq!(charge_words(&charge), before);
    assert_eq!(charge.chart(), chart);
    assert!(std::ptr::eq(charge.receipt(), pending.receipt()));
    let bound = charge
        .evolution_energy_bound(&mut Budget::new(EVOLUTION_WORK_BOUND))
        .unwrap();
    assert_eq!(ratio(bound.residual_allowance()), q(0));
    drop(bound);
    pending.commit();
    assert_eq!(state.steps(), 1);
}

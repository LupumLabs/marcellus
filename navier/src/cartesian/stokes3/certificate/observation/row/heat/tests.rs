use super::super::super::super::tests::{big, from_big, r};
use super::*;
use crate::cartesian::{
    Axis3, AxisPressure3, ContinuationRestart, ContinuationSubstep, ConvectionFactor,
    ForcingConvention, GaugeRule, InitialSineMode3, ObservationBridge, PatchOrientation3,
    PeriodicPatch3, REFERENCE_SCHEMA, RationalTurn3, ReferenceCurve, ReferenceData,
    ReferenceResidualCertificate, RowBridge, RowPlan, RowSupCertificate, SupportLattice,
    SynthesisPlan, TerminalMode3, TurnSpan3, check_continuation_substep, check_reference_residual,
    reference_modes, synthesise_chain,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;

#[test]
fn optional_arithmetic_keeps_the_base_and_binding_failures_propagate() {
    use CertificateRefusal as E;
    let base = r(1, 10);
    for refusal in [E::Capacity, E::OperandWidth] {
        assert_eq!(select_radius(base.clone(), Err(refusal)), Ok(base.clone()));
    }
    for refusal in [
        E::ProblemMismatch,
        E::SurfaceMismatch,
        E::ReferenceMismatch,
        E::PartitionEnd,
    ] {
        assert_eq!(select_radius(base.clone(), Err(refusal)), Err(refusal));
    }
    assert_eq!(select_radius(base.clone(), Ok(r(1, 5))), Ok(base.clone()));
    assert_eq!(select_radius(base, Ok(r(1, 20))), Ok(r(1, 20)));
}

#[test]
fn lag_floor_is_admitted_even_for_a_large_terminal_time() {
    // T and the earlier node both fit the checker, but their difference has
    // a wide reduced denominator and requires the fixed-grid floor.
    let terminal = r(i128::MAX, 1);
    let earlier = from_big(&R::new(1.into(), (BigInt::from(1) << 255_u32) + 1));
    admitted(&earlier).unwrap();
    let lag = lag_at(&terminal, &earlier).unwrap();
    assert_eq!(admitted(&lag), Err(CertificateRefusal::OperandWidth));
    let floor = bounded_lag(lag.clone()).unwrap();
    admitted(&floor).unwrap();
    let unit = CertificateRational::from_dyadic(false, 1, -(TAIL_BITS as i32)).unwrap();
    assert_eq!(floor.compare(&lag).unwrap(), Ordering::Less);
    assert_eq!(floor.add(&unit).unwrap(), terminal);
    assert!(
        bounded_lag(lag_at(&terminal, &terminal).unwrap())
            .unwrap()
            .is_zero()
    );
}

#[test]
fn zero_lag_preserves_the_width_average_and_pair_factor() {
    let one = Enclosure::integer(1).unwrap().upper();
    let rate = Enclosure::integer(2).unwrap().upper();
    let average = heat_average_upper(rate).unwrap();
    let two_thirds = R::new(2.into(), 3.into());
    let upper = big(&average.to_rational().unwrap());
    assert!(two_thirds <= upper);
    assert!(upper < two_thirds + R::new(1.into(), BigInt::from(1) << 118));
    assert_eq!(heat_average_upper(Dyadic::ZERO).unwrap(), one);
    assert_eq!(decay_upper(Dyadic::ZERO).unwrap(), one);
    assert_eq!(
        defect_term(rate, average, Dyadic::ZERO, one).unwrap(),
        times(rate, average).unwrap()
    );
    assert!(
        defect_term(rate, average, Dyadic::ZERO, Dyadic::ZERO)
            .unwrap()
            .is_zero()
    );
}

// Alternating Taylor bounds on exp(-x) for 0 <= x <= 1.
fn exp_neg_taylor(x: &R, order: u32) -> R {
    let mut term = R::from_integer(1.into());
    let mut sum = term.clone();
    for k in 1..=order {
        term = -term * x / BigInt::from(k);
        sum += &term;
    }
    sum
}

#[test]
fn heat_weight_encloses_the_peak_at_zero_and_positive_lag() {
    let rho = r(1, 2);
    for (a, power, peak, x) in [
        (r(0, 1), Power::One, r(2, 1), r(1, 1)),
        (r(0, 1), Power::Two, r(16, 1), r(2, 1)),
        (r(1, 4), Power::One, r(1, 1), r(3, 4)),
        (r(3, 4), Power::Two, r(1, 1), r(5, 4)),
    ] {
        let bound = big(&heat_weight_upper(power, &rho, &a)
            .unwrap()
            .to_rational()
            .unwrap());
        let x = big(&x) / BigInt::from(2);
        let mut term = R::from_integer(1.into());
        let mut sum = R::from_integer(0.into());
        for k in 1..=24 {
            sum += &term;
            term = term * &x / BigInt::from(k);
        }
        // A Taylor upper of exp(x/2), squared, gives an independent lower
        // of the value at these exact maximizing radii.
        let exp_upper = (sum + term * R::new(25.into(), 24.into())).pow(2);
        let lower = big(&peak) / exp_upper;
        assert!(lower <= bound && bound < lower * R::new(1_000_001.into(), 1_000_000.into()));
    }
}

#[test]
fn heat_weight_covers_low_output_from_two_high_frequencies() {
    // The solenoidal inputs at p and q have a surviving interaction at l.
    let (p, q) = ([16, 1, 0], [-16, 0, 0]);
    let (a, b) = ([1, -16, 0], [0, 0, 1]);
    let l = std::array::from_fn(|i| p[i] + q[i]);
    let dot = |k: [i32; 3], z: [i32; 3]| k.into_iter().zip(z).map(|(x, y)| x * y).sum::<i32>();
    assert_eq!((dot(p, a), dot(q, b), dot(l, b), dot(q, a)), (0, 0, 0, -16));
    assert_eq!(l, [0, 1, 0]);

    let rho = r(1, 10);
    let heat = r(1, 16);
    // exp(-x) >= 1-x at the low output radius 1. Restricting the
    // envelope to radii >= 16 would miss this contribution.
    let lower = r(1, 1).subtract(&rho.add(&heat).unwrap()).unwrap();
    let high_decay = decay_upper(Enclosure::integer(16).unwrap().lower()).unwrap();
    let high = times(Enclosure::integer(256).unwrap().upper(), high_decay).unwrap();
    assert_eq!(
        high.to_rational().unwrap().compare(&lower).unwrap(),
        Ordering::Less
    );
    let full = heat_weight_upper(Power::Two, &rho, &heat).unwrap();
    assert_ne!(
        full.to_rational().unwrap().compare(&lower).unwrap(),
        Ordering::Less
    );
}

#[test]
fn sparse_sinc_keeps_wide_products_and_exact_zeros() {
    let pi = pi_fixed().unwrap();
    let span = crate::cartesian::TurnSpan3::new(u32::MAX - 1, u32::MAX).unwrap();
    let wide = 4 * i64::from(u32::MAX);
    assert_eq!(sinc_fixed(wide, span, pi).unwrap(), [0, 0]);
    let nonzero = sinc_fixed(wide + 1, span, pi).unwrap();
    assert_eq!(sinc_fixed(-wide - 1, span, pi).unwrap(), nonzero);
    assert!(nonzero[0] <= nonzero[1] && nonzero != [0, 0]);
    assert_eq!(sinc_fixed(0, span, pi).unwrap(), [1 << FRACTION; 2]);
}

#[test]
fn patch_defect_uses_omitted_physical_frequencies_outside_the_reference_support() {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(InitialSineMode3::new(frequency, velocity, phase), q(0, 1))
    };
    // The two mixed outputs are l=(9,1,0) and l=(-1,1,0).
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        q(1, 20),
        q(1, 500),
        [
            mode([4, 1, 0], [q(1, 128), q(-1, 32), q(0, 1)]),
            mode([5, 0, 0], [q(0, 1), q(1, 128), q(1, 128)]),
            mode([0, 0, 1], [q(0, 1); 3]),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(1).unwrap();
    let zero = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
    let node: Vec<_> = modes
        .iter()
        .map(|mode| {
            let axis = mode.iter().position(|&x| x == 1).unwrap();
            problem.modes()[axis]
                .sine()
                .velocity()
                .map(|x| CertificateRational::exact(x).half().unwrap())
        })
        .collect();
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells: 1,
        time_degree: 3,
        time: r(1, 500),
        viscosity: r(1, 20),
        analytic_radius: r(1, 50),
        modes,
        nodes: vec![node.clone(), node],
        slopes: vec![zero.clone(), zero],
        digest: [0; 32],
    };
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    let residual = ReferenceResidualCertificate::check_with_mode_defects(
        &curve,
        &[(r(1, 10), r(3, 1))],
        &[r(1, 100)],
    )
    .unwrap();
    let bounds = residual.cells()[0].bounds();
    assert!(bounds.retained().is_zero());
    assert!(!bounds.omitted().is_zero());
    let plan = SynthesisPlan::new(std::num::NonZeroU32::MIN, 16, 96, vec![r(1, 100)]).unwrap();
    let restart = ContinuationRestart {
        ceiling: r(1, 4),
        forcing: r(5, 1),
        ball: r(1, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    };
    let bound = synthesise_chain(
        &problem,
        &residual,
        &ConvectionFactor::unit(),
        &plan,
        restart,
    )
    .unwrap();
    let surface = |axis, spans| {
        SharpSurface3::new(
            &problem,
            PeriodicPatch3::new(axis, PatchOrientation3::Positive, phase, [phase; 2], spans),
        )
        .unwrap()
    };
    let ledger = bound.residual().mode_defects().unwrap();
    let nu = Enclosure::from_rational(&r(1, 20)).unwrap();
    let full = TurnSpan3::full();
    let half = TurnSpan3::new(1, 2).unwrap();
    // On the X patch the full Y span kills both mixed outputs exactly.
    assert!(
        defect_upper(&surface(Axis3::X, [full; 2]), &bound, ledger, nu)
            .unwrap()
            .is_zero()
    );
    // The half X span of the Y patch retains the nonzero low-frequency term.
    assert!(
        defect_upper(&surface(Axis3::Y, [full, half]), &bound, ledger, nu).unwrap() > Dyadic::ZERO
    );
}

#[test]
fn the_heat_bridge_encloses_two_cells_of_shear_on_a_half_patch() {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(InitialSineMode3::new(frequency, velocity, phase), q(0, 1))
    };
    let nu = q(1, 20);
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        nu,
        q(2, 5),
        [
            mode([1, 0, 0], [q(0, 1), q(1, 1000), q(0, 1)]),
            mode([0, 1, 0], [q(0, 1); 3]),
            mode([0, 0, 1], [q(0, 1); 3]),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    // U = a sin(2 pi x) e_y is stationary under g = -nu ΔU, since the
    // shear has zero convection. The reference adds a t² sin(2 pi x) e_y.
    // The stored sine coefficients are half the physical amplitudes.
    let modes = reference_modes(1).unwrap();
    let shear = modes.iter().position(|m| *m == [1, 0, 0]).unwrap();
    let zero = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
    let mut nodes = vec![zero.clone(); 3];
    let mut slopes = vec![zero; 3];
    for (j, (node, slope)) in nodes.iter_mut().zip(&mut slopes).enumerate() {
        let j = j as i128;
        node[shear][1] = r(25 + j * j, 50_000);
        slope[shear][1] = r(j, 5_000);
    }
    let rho = r(1, 5);
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells: 2,
        time_degree: 3,
        time: r(2, 5),
        viscosity: CertificateRational::exact(nu),
        analytic_radius: rho,
        modes,
        nodes,
        slopes,
        digest: [0; 32],
    };
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    let supplied = [(r(1, 100), r(1, 20)), (r(1, 100), r(1, 20))];
    let eps = [r(1, 500), r(1, 200)];
    let residual =
        ReferenceResidualCertificate::check_with_mode_defects(&curve, &supplied, &eps).unwrap();
    let plan = SynthesisPlan::new(std::num::NonZeroU32::MIN, 16, 96, vec![r(1, 100); 2]).unwrap();
    let restart = ContinuationRestart {
        ceiling: r(1, 8),
        forcing: r(1, 10),
        ball: r(1, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    };
    let bound = synthesise_chain(
        &problem,
        &residual,
        &ConvectionFactor::unit(),
        &plan,
        restart,
    )
    .unwrap();
    let surface = SharpSurface3::new(
        &problem,
        PeriodicPatch3::new(
            Axis3::Y,
            PatchOrientation3::Positive,
            phase,
            [phase, RationalTurn3::new(3, 4).unwrap()],
            [TurnSpan3::full(), TurnSpan3::new(1, 2).unwrap()],
        ),
    )
    .unwrap();

    // On this patch ∫ 2 pi cos(2 pi x) dx = 2, so the exact error is
    // 2 nu a T². The defect amplitude a(2t + λ t²), λ = 4 pi² nu,
    // increases to different positive maxima at the two right endpoints.
    let amplitude = R::new(1.into(), 1_000.into());
    let width = R::new(1.into(), 5.into());
    let time = &width * BigInt::from(2);
    let two_nu = R::new(1.into(), 10.into());
    let actual = &two_nu * &amplitude * time.pow(2);

    // Exact-rational alternating sums enclose exp(-x) for x = λ h < 1.
    // Evaluate the constant-amplitude envelope on each cell using the
    // exact heat average (1 - exp(-x))/x and the first cell's lag h.
    let one = R::from_integer(1.into());
    let pi = [
        r(314_159_265_358_979_323_846, 10_u128.pow(20)),
        r(314_159_265_358_979_323_847, 10_u128.pow(20)),
    ];
    let [x_lo, x_hi] = pi.map(|pi| big(&pi).pow(2) / BigInt::from(25));
    assert!(x_lo > R::from_integer(0.into()) && x_hi < one);
    let decay_lo = exp_neg_taylor(&x_hi, 11);
    let decay_hi = exp_neg_taylor(&x_lo, 12);
    let integrate = |x: &R, lag: &R, average: R| {
        let peak = |t: &R| &amplitude * (t * BigInt::from(2) + x / &width * t.pow(2));
        &two_nu * &width * average * (peak(&width) * lag + peak(&time))
    };
    let lower = integrate(&x_lo, &decay_lo, (&one - &decay_hi) / &x_hi);
    let upper = integrate(&x_hi, &decay_hi, (&one - &decay_lo) / &x_lo);

    let nu = Enclosure::from_rational(&data.viscosity).unwrap();
    let ledger = bound.residual().mode_defects().unwrap();
    let defect = big(&defect_upper(&surface, &bound, ledger, nu)
        .unwrap()
        .to_rational()
        .unwrap())
        / BigInt::from(40); // Patch area times viscosity is 1/40.
    assert!(actual < lower && lower <= upper && upper <= defect);
    // The heat-average majorant leaves less than 5% slack. Using zero lag
    // for the first cell, applying its lag twice or skipping the average
    // fails one of the directed bounds.
    assert!(defect < upper * R::new(21.into(), 20.into()));

    let row_plan = RowPlan::new(&problem, r(8, 1)).unwrap();
    let rows = [Axis3::X, Axis3::Y, Axis3::Z].map(|axis| {
        RowSupCertificate::certify(&problem, &surface, &curve, axis, &row_plan).unwrap()
    });
    let rows = [&rows[0], &rows[1], &rows[2]];
    let plain = check_reference_residual(&curve, &supplied, &eps).unwrap();
    let plain = bound.chain().clone().bind_reference(plain).unwrap();
    let base = RowBridge::new(&problem, &surface, &plain, rows).unwrap();
    let heat = RowBridge::new(&problem, &surface, &bound, rows).unwrap();
    let heated = big(heat.admitted_radius());
    assert!(actual <= heated && heated < big(base.admitted_radius()));
}

#[test]
fn normal_defect_encloses_two_cells_of_oblique_shear() {
    let q = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(InitialSineMode3::new(frequency, velocity, phase), q(0, 1))
    };
    let viscosity = q(1, 20);
    let problem = TerminalProblem3::new(
        [q(1, 1); 3],
        viscosity,
        q(2, 5),
        [
            mode([1, 1, 0], [q(1, 1000), q(-1, 1000), q(0, 1)]),
            mode([0, 1, 0], [q(0, 1); 3]),
            mode([0, 0, 1], [q(0, 1); 3]),
        ],
        [AxisPressure3::new(q(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    // v - U = a t² sin(2π(x+y)) (1,-1,0). The exact solution stays at U
    // since the shear convection vanishes. The two cells have unequal defects.
    let modes = reference_modes(1).unwrap();
    let shear = modes.iter().position(|m| *m == [1, 0, 0]).unwrap();
    let zero = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
    let mut nodes = vec![zero.clone(); 3];
    let mut slopes = vec![zero; 3];
    for (j, (node, slope)) in nodes.iter_mut().zip(&mut slopes).enumerate() {
        let j = j as i128;
        node[shear] = [r(25 + j * j, 50_000), r(-25 - j * j, 50_000), r(0, 1)];
        slope[shear] = [r(j, 5_000), r(-j, 5_000), r(0, 1)];
    }
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells: 2,
        time_degree: 3,
        time: r(2, 5),
        viscosity: CertificateRational::exact(viscosity),
        analytic_radius: r(1, 5),
        modes,
        nodes,
        slopes,
        digest: [0; 32],
    };
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    let supplied = [(r(1, 25), r(1, 2)), (r(1, 25), r(1, 2))];
    let residual = ReferenceResidualCertificate::check_with_mode_defects(
        &curve,
        &supplied,
        &[r(1, 100), r(1, 50)],
    )
    .unwrap();
    let plan = SynthesisPlan::new(std::num::NonZeroU32::MIN, 16, 96, vec![r(1, 40); 2]).unwrap();
    let restart = ContinuationRestart {
        ceiling: r(1, 8),
        forcing: r(1, 10),
        ball: r(1, 1),
        step: r(1, 500),
        heat_integral: r(1, 5),
        euler_lower: r(2, 1),
    };
    let bound = synthesise_chain(
        &problem,
        &residual,
        &ConvectionFactor::unit(),
        &plan,
        restart,
    )
    .unwrap();
    let surface = SharpSurface3::new(
        &problem,
        PeriodicPatch3::new(
            Axis3::X,
            PatchOrientation3::Positive,
            phase,
            [RationalTurn3::new(3, 4).unwrap(), phase],
            [TurnSpan3::new(1, 2).unwrap(), TurnSpan3::full()],
        ),
    )
    .unwrap();
    let row_plan = RowPlan::new(&problem, r(13, 1)).unwrap();
    let normal =
        RowSupCertificate::certify_with_heat(&problem, &surface, &curve, &row_plan).unwrap();
    let heat = normal.heat.as_ref().unwrap();
    let ledger = bound.residual().mode_defects().unwrap();
    let nu = Enclosure::from_rational(&data.viscosity).unwrap();

    // At ±k the frozen pressure row contributes nothing: k-k is the zero
    // mode, and k+k is killed by the half span. The projected viscous row
    // times the defect magnitude is 4 nu times the scalar defect amplitude
    // after combining the two signs and multiplying by the patch area.
    let actual = R::new(1.into(), 31_250.into()); // 4 nu a T².
    let h = R::new(1.into(), 5.into());
    let end = &h * BigInt::from(2);
    let one = R::from_integer(1.into());
    // Independent decimal bracket and the exact cell average for x=8π²νh.
    let [x_lo, x_hi] = [
        314_159_265_358_979_323_846_i128,
        314_159_265_358_979_323_847,
    ]
    .map(|pi| big(&r(pi, 10_u128.pow(20))).pow(2) * R::new(2.into(), 25.into()));
    assert!(x_lo > R::from_integer(0.into()) && x_hi < one);
    let integrate = |x: &R, lag: &R, average: R| {
        let peak = |t: &R| t * BigInt::from(2) + (x / &h) * t.pow(2);
        &h * average * (peak(&h) * lag + peak(&end)) / BigInt::from(5000)
    };
    let decay_lo = exp_neg_taylor(&x_hi, 15);
    let decay_hi = exp_neg_taylor(&x_lo, 16);
    let lower = integrate(&x_lo, &decay_lo, (&one - &decay_hi) / &x_hi);
    let upper = integrate(&x_hi, &decay_hi, (&one - &decay_lo) / &x_lo);
    let defect = big(&normal_defect(&bound, ledger, heat, nu)
        .unwrap()
        .to_rational()
        .unwrap())
        * big(surface.area());
    assert!(actual < lower && lower <= upper && upper <= defect);

    // Allow native rounding above the independent binned ceiling. The
    // expected first lag uses the bin lower radius 8, so the exponent is
    // 16/25. This limit rejects omitting either the lag or the cell average.
    let binned_lag = exp_neg_taylor(&R::new(16.into(), 25.into()), 16);
    let average = (&one + &x_lo / BigInt::from(2)) / (&one + &x_lo);
    let binned = integrate(&x_hi, &binned_lag, average);
    assert!(defect < binned * R::new(1001.into(), 1000.into()));
}

#[test]
fn normal_nonlinear_covers_both_mixed_orders_outside_the_row_box() {
    let exact = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(
            InitialSineMode3::new(frequency, velocity, phase),
            exact(0, 1),
        )
    };
    let p = [1, 1, 1];
    let a = [1, 0, -1];
    let q = [2, 0, -1];
    let b = [1, 0, 2];
    let l = [3, 1, 0];
    let amplitude = |n: i32| exact(n.into(), 1000);
    let problem = TerminalProblem3::new(
        [exact(1, 1); 3],
        exact(1, 20),
        exact(1, 500),
        [
            mode(p, a.map(amplitude)),
            mode([0, 1, 0], [exact(0, 1); 3]),
            mode([0, 0, 1], [exact(0, 1); 3]),
        ],
        [AxisPressure3::new(exact(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(1).unwrap();
    let zero = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
    let mut node = zero.clone();
    node[modes.iter().position(|m| *m == [1, 0, 0]).unwrap()] = a.map(|x| r(x.into(), 2000));
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells: 1,
        time_degree: 3,
        time: r(1, 500),
        viscosity: r(1, 20),
        analytic_radius: r(1, 13),
        modes,
        nodes: vec![node.clone(), node],
        slopes: vec![zero.clone(), zero],
        digest: [0; 32],
    };
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    let surface = SharpSurface3::new(
        &problem,
        PeriodicPatch3::new(
            Axis3::X,
            PatchOrientation3::Positive,
            phase,
            [RationalTurn3::new(1, 4).unwrap(), phase],
            [TurnSpan3::new(1, 2).unwrap(), TurnSpan3::full()],
        ),
    )
    .unwrap();
    let cutoff = r(13, 1);
    let row_plan = RowPlan::new(&problem, cutoff.clone()).unwrap();
    assert_eq!(row_plan.half_widths(), [2; 3]);
    assert!(l[0] > row_plan.half_widths()[0] as i32);

    // The defect catalogue fits at this cutoff. Below rho K = 1, the
    // outside first moment can still increase and heat must use the static row.
    let half = row_plan.half_widths().map(i64::from);
    assert!(
        super::super::normal_heat_modes(&support, half)
            .unwrap()
            .is_some()
    );
    let below = ReferenceData {
        analytic_radius: r(1, 14),
        ..data.clone()
    };
    let below = ReferenceCurve::new(&problem, &support, &below).unwrap();
    let static_row =
        RowSupCertificate::certify(&problem, &surface, &below, Axis3::X, &row_plan).unwrap();
    let opted_in =
        RowSupCertificate::certify_with_heat(&problem, &surface, &below, &row_plan).unwrap();
    assert_eq!(opted_in, static_row);

    let normal =
        RowSupCertificate::certify_with_heat(&problem, &surface, &curve, &row_plan).unwrap();
    let heat = normal.heat.as_ref().unwrap();

    // Check a two-substep scalar envelope for the instantaneous test source.
    // Its incoming radius is large enough to admit the manufactured error pair.
    let h = r(1, 1000);
    let substep = |incoming, outgoing| {
        check_continuation_substep(
            &data.viscosity,
            &ContinuationSubstep {
                width: h.clone(),
                velocity: r(1, 250),
                derivative: r(1, 25),
                residual: r(0, 1),
                incoming,
                barrier: r(1, 50),
                outgoing,
                rate: r(1, 20),
                exponential: r(10_001, 10_000),
                taylor_order: 8,
                convection: ConvectionFactor::unit(),
            },
        )
        .unwrap()
    };
    let chain = ContinuationChain::new(
        &problem,
        data.analytic_radius.clone(),
        1,
        vec![r(0, 1), h.clone(), data.time.clone()],
        vec![
            substep(r(1, 100), r(101, 10_000)),
            substep(r(101, 10_000), r(102, 10_000)),
        ],
        ContinuationRestart {
            ceiling: r(1, 8),
            forcing: r(1, 10),
            ball: r(1, 1),
            step: h.clone(),
            heat_integral: r(1, 5),
            euler_lower: r(2, 1),
        },
    )
    .unwrap();
    let nu = Enclosure::from_rational(&data.viscosity).unwrap();
    let computed = big(&normal_nonlinear(&chain, &normal, heat, nu, surface.area())
        .unwrap()
        .to_rational()
        .unwrap());
    let h = big(&h);
    let viscosity = big(&data.viscosity);
    let area = big(surface.area());
    let cutoff = big(&cutoff);
    let one = R::from_integer(1.into());
    let ratio = |n, d| R::new(BigInt::from(n), BigInt::from(d));
    let [pi_lo, pi_hi] = [
        314_159_265_358_979_323_846_i128,
        314_159_265_358_979_323_847,
    ]
    .map(|pi| big(&r(pi, 10_u128.pow(20))));

    // The sine pair has constant amplitudes 1/1000 across both substeps,
    // making the nonlinear source constant in time. Self-advection vanishes.
    // At p+q the two mixed products have equal sign and derivative factors
    // q·a and p·b. Full Z integration kills the difference output and the
    // frozen pressure contributions there and at p+q, since p_z = 1.
    let dot = |x: [i32; 3], y: [i32; 3]| x.into_iter().zip(y).map(|(x, y)| x * y).sum::<i32>();
    assert_eq!((dot(p, a), dot(q, b)), (0, 0));
    assert_eq!(l, std::array::from_fn(|i| p[i] + q[i]));
    let project_x = |u: [i32; 3]| ratio(u[0] * dot(l, l) - l[0] * dot(l, u), dot(l, l));
    let mixed = project_x(b) * BigInt::from(dot(q, a)) + project_x(a) * BigInt::from(dot(p, b));
    assert_eq!(mixed, ratio(3, 5));
    // On Y=[1/4,3/4], ∫cos(2πy)dy=-1/π. The frozen viscous
    // traction of the combined source has magnitude 12πν A B |mixed|.
    // Integrate the exact heat factor over two cells of width h.
    let lambda_lo = &viscosity * pi_lo.pow(2) * BigInt::from(4 * dot(l, l));
    let lambda_hi = &viscosity * pi_hi.pow(2) * BigInt::from(4 * dot(l, l));
    let horizon_hi = &lambda_hi * &h * BigInt::from(2);
    assert!(horizon_hi < one);
    let actual_lower = &pi_lo
        * &viscosity
        * ratio(12, 1_000_000)
        * mixed
        * (&one - exp_neg_taylor(&(&lambda_lo * &h * BigInt::from(2)), 12))
        / lambda_hi;
    assert!(actual_lower > ratio(0, 1) && actual_lower <= &area * &computed);

    // The physical source is a strict subcase of the positive scalar
    // envelope. Independently enclose the latter to catch a missing order
    // or tail term even if this particular source remains covered.
    let grid = BigInt::from(1) << 48_u32;
    let mut expected = [ratio(0, 1), ratio(0, 1)];
    for (record, end) in chain.records().iter().zip(&chain.times()[1..]) {
        let lag = big(&data.time) - big(end);
        let decay = |q: &R, order| {
            let exponent = &viscosity * &lag * q.pow(2);
            assert!(exponent <= one);
            exp_neg_taylor(&exponent, order)
        };
        let tail = big(normal.tail()) / &area;
        let [tail_lo, tail_hi] = [11, 12].map(|order| &tail * decay(&cutoff, order));
        let lower = [tail_lo.clone(), &tail_lo * &cutoff];
        for (bound, order) in expected.iter_mut().zip([11, 12]) {
            let mut multipliers = [ratio(0, 1), ratio(0, 1)];
            for (index, pair) in heat.bins.iter().enumerate() {
                if *pair == [0, 0] {
                    continue;
                }
                let bin_radius = R::from_integer(BigInt::from(index * 4));
                let damping = decay(&bin_radius, order);
                for (slot, word) in multipliers.iter_mut().zip(pair) {
                    *slot = slot
                        .clone()
                        .max(R::new((*word).into(), grid.clone()) * &damping);
                }
            }
            // Both orders are tail-dominated even at the early, nonzero lag.
            if order == 12 {
                assert!(multipliers[0] < lower[0] && multipliers[1] < lower[1]);
            }
            let tail = if order == 11 { &tail_lo } else { &tail_hi };
            let plain = multipliers[0].clone().max(tail.clone());
            let first = multipliers[1].clone().max(tail * &cutoff);
            let record = record.operands();
            let error = big(&record.outgoing).min(big(&record.barrier));
            *bound += &h
                * &error
                * ((big(&record.velocity) + &error) * first + big(&record.derivative) * plain);
        }
    }
    assert!(expected[0] <= computed && computed < &expected[1] * ratio(1001, 1000));
}

#[test]
fn normal_heat_retains_pressure_only_modes_inside_the_box() {
    let exact = |n, d| ExactRational3::new(n, d).unwrap();
    let phase = RationalTurn3::new(0, 1).unwrap();
    let mode = |frequency, velocity| {
        TerminalMode3::new(
            InitialSineMode3::new(frequency, velocity, phase),
            exact(0, 1),
        )
    };
    let problem = TerminalProblem3::new(
        [exact(1, 1), exact(1, 1), exact(2, 1)],
        exact(1, 20),
        exact(1, 10),
        [
            mode([1, 0, 0], [exact(0, 1); 3]),
            mode([0, 2, 0], [exact(1, 50), exact(0, 1), exact(0, 1)]),
            mode([0, 0, 1], [exact(0, 1); 3]),
        ],
        [AxisPressure3::new(exact(0, 1), phase); 3],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
    .unwrap();
    let modes = reference_modes(1).unwrap();
    let p = modes.iter().position(|m| *m == [1, 0, 0]).unwrap();
    let q = modes.iter().position(|m| *m == [0, 1, 0]).unwrap();
    let indexed = vec![[r(0, 1), r(0, 1), r(0, 1)]; modes.len()];
    let mut nodes = vec![indexed.clone(); 3];
    let mut slopes = vec![indexed; 3];
    // The stationary physical solution is U=B sin(4πy)e_x. The Hermite
    // reference is U+G(t)sin(2πx)e_y with G(t)=t²/100, physical amplitudes.
    for (j, (node, slope)) in nodes.iter_mut().zip(&mut slopes).enumerate() {
        let j = j as i128;
        node[q][0] = r(1, 100);
        node[p][1] = r(j * j, 80_000);
        slope[p][1] = r(j, 2000);
    }
    let data = ReferenceData {
        schema: REFERENCE_SCHEMA.into(),
        order: 1,
        cells: 2,
        time_degree: 3,
        time: r(1, 10),
        viscosity: r(1, 20),
        analytic_radius: r(1, 4),
        modes,
        nodes,
        slopes,
        digest: [0; 32],
    };
    let support = SupportLattice::new(&problem, 1).unwrap();
    let curve = ReferenceCurve::new(&problem, &support, &data).unwrap();
    let residual = ReferenceResidualCertificate::check_with_mode_defects(
        &curve,
        &[(r(1, 2), r(7, 1)), (r(1, 2), r(7, 1))],
        &[r(1, 50), r(1, 50)],
    )
    .unwrap();
    let plan = SynthesisPlan::new(
        std::num::NonZeroU32::new(2).unwrap(),
        16,
        96,
        vec![r(1, 100); 4],
    )
    .unwrap();
    let bound = synthesise_chain(
        &problem,
        &residual,
        &ConvectionFactor::unit(),
        &plan,
        ContinuationRestart {
            ceiling: r(3, 5),
            forcing: r(20, 1),
            ball: r(1, 1),
            step: r(1, 10_000),
            heat_integral: r(1, 5),
            euler_lower: r(2, 1),
        },
    )
    .unwrap();
    let surface = SharpSurface3::new(
        &problem,
        PeriodicPatch3::new(
            Axis3::X,
            PatchOrientation3::Positive,
            phase,
            [phase; 2],
            [TurnSpan3::full(); 2],
        ),
    )
    .unwrap();
    let cutoff = r(60, 1);
    let row_plan = RowPlan::new(&problem, cutoff.clone()).unwrap();
    assert!(row_plan.half_widths().into_iter().all(|n| n >= 2));
    let row = RowSupCertificate::certify_with_heat(&problem, &surface, &curve, &row_plan).unwrap();
    let heat = row.heat.as_ref().unwrap();
    let nu = Enclosure::from_rational(&data.viscosity).unwrap();

    // For l=(1,2,0), the full patch kills the viscous row and retains
    // only the pressure shift l-(0,2,0)=(1,0,0). The projected row is
    // i B Π_l e_x = i B (4,-2,0)/5 per unit area. The projected residual
    // at l is -i π B G(t)(3,-3/2,0)/5, from the ordered products of the
    // two waves. Their absolute contraction is 3π B² G(t)/5.
    let pi_lo = R::new(314_159.into(), 100_000.into());
    let pi_hi = R::new(314_160.into(), 100_000.into());
    let sqrt_five_lo = R::new(2236.into(), 1000.into());
    let sqrt_five_hi = R::new(2237.into(), 1000.into());
    assert!(sqrt_five_lo.pow(2) < R::from_integer(5.into()));
    assert!(sqrt_five_hi.pow(2) > R::from_integer(5.into()));
    let q_lo = &pi_lo * &sqrt_five_lo * BigInt::from(2);
    let q_hi = &pi_hi * &sqrt_five_hi * BigInt::from(2);
    let row_lo = R::new(1.into(), 25.into()) / &sqrt_five_hi;
    let viscosity = big(&data.viscosity);
    let time = big(&data.time);
    let one = R::from_integer(1.into());
    let exponent = &viscosity * q_hi.pow(2) * &time;
    assert!(exponent < one);
    let damping_lo = exp_neg_taylor(&exponent, 11);
    // Integrate G over the two cells and use the longest lag; both l and
    // -l have the same magnitude. Other modes need no contribution here.
    let defect_lower = &pi_lo * R::new(1.into(), 625_000.into()) * time.pow(3) * damping_lo;
    let ledger = bound.residual().mode_defects().unwrap();
    let defect = big(&normal_defect(&bound, ledger, heat, nu)
        .unwrap()
        .to_rational()
        .unwrap());
    assert!(defect_lower > R::new(0.into(), 1.into()));
    assert!(defect_lower <= defect);

    // Lower-bound the two actual box multipliers at this same mode.
    // Eight powers of the odd Taylor polynomial allow the positive-lag
    // exponent without depending on the production damping routine.
    let scalar = bound.chain();
    let mut lower = R::from_integer(0.into());
    let mut omitted_box_upper = R::from_integer(0.into());
    let area = big(surface.area());
    assert_eq!(area, R::from_integer(2.into()));
    let tail = big(row.tail()) / &area;
    let cutoff = big(&cutoff);
    for (record, end) in scalar.records().iter().zip(&scalar.times()[1..]) {
        let operands = record.operands();
        let lag = &time - big(end);
        let x = big(&data.analytic_radius) * &q_hi + &viscosity * q_hi.pow(2) * lag;
        let scaled = x / BigInt::from(8);
        assert!(scaled < one);
        let plain = &row_lo * exp_neg_taylor(&scaled, 11).pow(8);
        let first = &plain * &q_lo;
        // With only the analytic tail, even dropping its damping gives less
        // than either of the independently lower-bounded finite moments.
        assert!(tail < plain && &tail * &cutoff < first);
        let error = big(&operands.outgoing).min(big(&operands.barrier));
        let h = big(&operands.width);
        let output = big(&operands.velocity) + &error;
        let input = big(&operands.derivative);
        lower += &h * &error * (&output * first + &input * plain);
        omitted_box_upper += &h * &error * (&output * &cutoff + input) * &tail;
    }
    let assembled = big(
        &normal_nonlinear(bound.chain(), &row, heat, nu, surface.area())
            .unwrap()
            .to_rational()
            .unwrap(),
    );
    // On a full patch, every normal viscous Fourier row vanishes after
    // Leray: nonzero tangential indices integrate to zero, and the remaining
    // wavevectors are parallel to e_x. Omitting pressure therefore also
    // leaves at most the analytic tail for the entire nonlinear assembly.
    assert!(omitted_box_upper < lower && lower <= assembled);

    let tangents = [Axis3::Y, Axis3::Z].map(|axis| {
        RowSupCertificate::certify(&problem, &surface, &curve, axis, &row_plan).unwrap()
    });
    let bridge = RowBridge::new(
        &problem,
        &surface,
        &bound,
        [&row, &tangents[0], &tangents[1]],
    )
    .unwrap();
    let terminal = big(scalar.terminal_radius());
    let euler = big(&ObservationBridge::pinned_euler_lower());
    let joint_tangent = &area * &viscosity * &terminal / (euler * big(&data.analytic_radius));
    let static_tangent_sq = tangents
        .iter()
        .map(|row| (big(row.bound()) * &terminal).pow(2))
        .sum::<R>()
        .min(joint_tangent.pow(2));
    let heated_tangent = big(&tangential_upper(&problem, &surface, &bound, ledger)
        .unwrap()
        .to_rational()
        .unwrap());
    let tangent_sq = static_tangent_sq.min(heated_tangent.pow(2));
    let linear = &area * (assembled + defect);
    let diagonal = &area * terminal.pow(2) / BigInt::from(2);
    let heated_sq = (&linear + &diagonal).pow(2) + &tangent_sq;
    let static_sq = (big(row.bound()) * &terminal + &diagonal).pow(2) + &tangent_sq;
    let radius = big(bridge.admitted_radius());
    // The fixture stays below one. This slack covers the directed dyadic
    // linear sum and the final dyadic square-root ceiling.
    assert!(linear < one && radius < one);
    let rounding = R::new(1.into(), BigInt::from(1) << 116_u32);
    assert!(rounding < radius);
    let below = (&radius - rounding).pow(2);
    assert!(below <= heated_sq && heated_sq <= radius.pow(2));
    assert!(radius.pow(2) < static_sq);
    // Without the diagonal, even the rounded heated radius is too small.
    assert!(linear.pow(2) + tangent_sq < below);
}

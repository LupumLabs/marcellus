use super::*;
use navier::free_surface::camera::{self, AffineBranch, ClosedQ32, Q32_ONE, TimeWindow};
use navier::free_surface::phase::TurnCoordinate;
use navier::reference::Register;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}
fn natural<const N: usize>(value: &Register<N>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |n, digit| (n << 64) + digit)
}
fn decoded(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert!(exponent < 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), exponent - 1075)
    };
    let n = BigInt::from(mantissa) * if bits >> 63 == 0 { 1 } else { -1 };
    if exponent < 0 {
        Q::new(n, BigInt::from(1) << (-exponent) as usize)
    } else {
        Q::from_integer(n << exponent as usize)
    }
}
fn signed(value: CatalogueHeightCoefficient<'_>) -> Q {
    let value_q = Q::new(
        natural(value.numerator()),
        natural(value.denominator().register()),
    );
    if value.is_negative() {
        -value_q
    } else {
        value_q
    }
}
fn energy(value: CatalogueSlopeEnergy<'_>) -> Q {
    Q::new(
        natural(value.numerator()),
        natural(value.denominator().register()),
    )
}
fn q64(value: u128) -> Q {
    Q::new(BigInt::from(value), BigInt::from(1) << 64_usize)
}

// Independent exact Lagrange-product interpolation. Rational node1/3 is distinct
// from the original binary64 query word, which is never snapped to a stage.
fn height(row: &RowWords, theta: &Q) -> Q {
    let nodes = if row.temporal.stages == 1 {
        vec![q(0, 1), q(1, 1)]
    } else {
        vec![q(0, 1), q(1, 3), q(1, 1)]
    };
    let values = [row.source_height, row.stage_height[0], row.stage_height[1]];
    let mut result = q(0, 1);
    for i in 0..nodes.len() {
        let mut weight = q(1, 1);
        for j in 0..nodes.len() {
            if j != i {
                weight *= (theta - &nodes[j]) / (&nodes[i] - &nodes[j]);
            }
        }
        result += decoded(values[i]) * weight;
    }
    result
}

fn check(observation: &CatalogueObservation<'_, '_>) {
    let words = observation.words();
    let theta = decoded(words.time.bits());
    let k0 = decoded(words.rows[0][0].parameters[5]);
    let mut full = q(0, 1);
    let mut retained = q(0, 1);
    let mut omitted = q(0, 1);
    for (m, phases) in words.rows.iter().enumerate() {
        let mut squares = q(0, 1);
        for (p, row) in phases.iter().enumerate() {
            let coefficient = observation.height_coefficient(m, p).unwrap();
            let expected = height(row, &theta);
            assert_eq!(signed(coefficient), expected);
            if coefficient.numerator().is_zero() {
                assert!(!coefficient.is_negative());
            }
            assert!(std::ptr::eq(
                coefficient.denominator(),
                observation.height_coefficient(0, 0).unwrap().denominator()
            ));
            squares += &expected * &expected;
        }
        let modal = &k0 * &k0 * q([1, 4, 5][m], 1) * squares;
        full += &modal;
        if words.mask.retained()[m] {
            retained += modal;
        } else {
            omitted += modal;
        }
    }
    assert_eq!(energy(observation.full_slope_energy()), full);
    assert_eq!(energy(observation.retained_slope_energy()), retained);
    assert_eq!(energy(observation.omitted_slope_energy()), omitted);
    assert_eq!(&full, &(&retained + &omitted));
    assert!(std::ptr::eq(
        observation.full_slope_energy().denominator(),
        observation.retained_slope_energy().denominator()
    ));
    assert!(std::ptr::eq(
        observation.full_slope_energy().denominator(),
        observation.omitted_slope_energy().denominator()
    ));
    for (interval, e) in [
        (observation.full_mean_nz(), &full),
        (observation.retained_mean_nz(), &retained),
    ] {
        assert_eq!(interval.upper_q64(), 1_u128 << 64);
        assert_eq!(interval.fractional_bits(), 64);
        let lower = q64(interval.lower_q64());
        assert!(interval.lower_q64() <= CATALOGUE_OBSERVATION_UNIT_Q64);
        assert!(&lower * &lower * (q(1, 1) + e) <= q(1, 1));
        if interval.lower_q64() != CATALOGUE_OBSERVATION_UNIT_Q64 {
            let next = q64(interval.lower_q64() + 1);
            assert!(&next * &next * (q(1, 1) + e) > q(1, 1));
        }
    }
    let upper = observation.mean_nz_difference_upper_q64();
    assert!(upper <= CATALOGUE_OBSERVATION_UNIT_Q64);
    let target = omitted.min(q(1, 1));
    let upper_q = q64(upper);
    assert!(&upper_q * &upper_q >= target);
    if upper != 0 {
        let previous = q64(upper - 1);
        assert!(&previous * &previous < target);
    }
    assert_eq!(
        observation.acquisition(),
        CatalogueAcquisition::FullNormalizedTorus
    );
    assert_eq!(observation.instant().theta_bits(), words.time.bits());
    assert_eq!(observation.instant().side(), words.time.side());
    assert_eq!(
        observation.instant().duration_bits(),
        words.rows[0][0].duration
    );
    assert!(observation.height_coefficient(MODES, 0).is_none());
    assert!(observation.height_coefficient(0, 2).is_none());
}

fn initial() -> Coefficients {
    std::array::from_fn(|m| {
        let mut value = ModeCoefficients::ZERO;
        value.height = [(m + 1) as f64 / 16.0, -(m as f64 + 2.0) / 32.0];
        value.poloidal[0] = [1.0 / 32.0, -1.0 / 64.0];
        value.poloidal[1] = [-1.0 / 128.0, 1.0 / 256.0];
        value
    })
}
fn loads(scale: f64) -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [scale * (m + 1) as f64 / 4.0, -scale / 8.0],
        shear: [[scale / 16.0, -scale / 32.0], [0.0, scale / 64.0]],
    })
}
fn point(word: u64) -> [TurnCoordinate; 2] {
    [TurnCoordinate::from_word(word); 2]
}
fn allowance() -> Budget {
    Budget::new(PROBE_CATALOGUE_OBSERVATION_WORK)
}
fn commit<'o>(
    probe: &mut ResponseProbe<'o>,
    state: &mut State<'o>,
    method: Method,
    duration: f64,
) -> ProbedCell<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, loads(1.0), loads(-2.0))
        .unwrap();
    let prepared = state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap();
    probe.commit(prepared, &mut budget()).unwrap()
}

fn affine_branch(scale: i64, time: u64, original: u32, retained: u32) -> AffineBranch {
    let zero = ClosedQ32::new(0, 0).unwrap();
    let diagonal = ClosedQ32::new(scale, scale).unwrap();
    AffineBranch::new(
        [diagonal, zero, zero, diagonal, zero, zero],
        time,
        original,
        retained,
    )
}

#[test]
fn camera_omission_compares_the_actual_density_and_omitted_energy_at_the_boundary() {
    let op = Operator::new(
        Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 1.0]).unwrap(),
        VerticalOrder::STARTING,
    )
    .unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].height[0] = 0.25;
    let mut state = op.state(values, 8.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::BackwardEuler, 0.125);
    let observation = probe
        .catalogue_observation(
            &cell,
            CellLocalTime::new(-0.0).unwrap(),
            HorizontalObservationMask::from_bits(0).unwrap(),
            &mut allowance(),
        )
        .unwrap();
    assert_eq!(energy(observation.omitted_slope_energy()), q(1, 16));

    let window = TimeWindow::new(0, 1).unwrap();
    let wide = affine_branch(Q32_ONE, 0, 2, 2);
    let tight = affine_branch(Q32_ONE / 2, 0, 3, 3);
    let zero_weight = affine_branch(0, 1, 0, 0);
    let minimum_determinant = affine_branch(1, 0, 1, 1);
    for (branches, expected_cap, expected_limit) in [
        (&[wide][..], Q32_ONE as u128, Q32_ONE as u64 / 4),
        (
            &[wide, tight, zero_weight][..],
            4 * Q32_ONE as u128,
            Q32_ONE as u64 / 2,
        ),
        (&[minimum_determinant][..], 1_u128 << 96, 1_u64 << 62),
    ] {
        let camera = camera::admit(window, branches).unwrap();
        for tolerance in [0, expected_limit - 1, expected_limit, u64::MAX] {
            let answer = observation
                .camera_mean_nz_omission(&camera, tolerance)
                .unwrap();
            assert!(std::ptr::eq(answer.camera(), &camera));
            assert!(std::ptr::eq(answer.observation(), &observation));
            assert_eq!(answer.elapsed_q32(), 0);
            assert_eq!(answer.tolerance_q32(), tolerance);
            assert_eq!(answer.density_cap().raw_q32(), expected_cap);
            let density = Q::new(expected_cap.into(), Q32_ONE.into());
            let tolerance = Q::new(tolerance.into(), Q32_ONE.into());
            let squared_bound = density * energy(answer.omitted_slope_energy());
            assert_eq!(
                answer.decision(),
                if squared_bound <= &tolerance * &tolerance {
                    CameraMeanNzOmissionDecision::Certified
                } else {
                    CameraMeanNzOmissionDecision::Unresolved
                }
            );
        }
    }
}

#[test]
fn camera_omission_requires_complete_mass_and_a_common_exact_local_instant() {
    let op = operator(2);
    let mut state = op.state(initial(), 8.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::RadauIIA, 0.125);
    let observe = |theta| {
        probe
            .catalogue_observation(
                &cell,
                CellLocalTime::new(theta).unwrap(),
                HorizontalObservationMask::from_bits(7).unwrap(),
                &mut allowance(),
            )
            .unwrap()
    };
    let elapsed = Q32_ONE as u64 / 16;
    let window = TimeWindow::new(0, elapsed + 1).unwrap();
    let aligned = affine_branch(Q32_ONE, elapsed, 2, 2);
    let incomplete = affine_branch(Q32_ONE, elapsed, 3, 2);
    let off_time = affine_branch(Q32_ONE, elapsed + 1, 1, 1);
    let aligned_camera = camera::admit(window, &[aligned]).unwrap();
    let incomplete_camera = camera::admit(window, &[incomplete]).unwrap();
    let off_time_camera = camera::admit(window, &[aligned, off_time]).unwrap();

    let observation = observe(0.5);
    assert_eq!(
        observation
            .camera_mean_nz_omission(&incomplete_camera, 0)
            .unwrap_err(),
        CameraMeanNzOmissionRefusal::IncompleteCoverage
    );
    assert_eq!(
        observation
            .camera_mean_nz_omission(&off_time_camera, 0)
            .unwrap_err(),
        CameraMeanNzOmissionRefusal::CameraTime { branch_index: 1 }
    );
    let answer = observation
        .camera_mean_nz_omission(&aligned_camera, 0)
        .unwrap();
    assert_eq!(answer.elapsed_q32(), elapsed);
    assert_eq!(answer.decision(), CameraMeanNzOmissionDecision::Certified);

    let approximate_time = observe(1.0 / 3.0);
    assert_eq!(
        approximate_time
            .camera_mean_nz_omission(&aligned_camera, 0)
            .unwrap_err(),
        CameraMeanNzOmissionRefusal::UnrepresentableInstant
    );
}

#[test]
fn exact_six_row_oracle_covers_methods_phases_all_masks_and_tiny_local_times() {
    let op = operator(4);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.state(initial(), 0.0).unwrap();
        let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
        let cell = commit(&mut probe, &mut state, method, 0.125);
        let before = (
            state.time().to_bits(),
            state.steps(),
            *state.values(),
            probe.time_bits(),
            probe.steps(),
        );
        for bits in [
            0,
            (-0.0_f64).to_bits(),
            1.0_f64.to_bits(),
            0.25_f64.to_bits(),
            0.5_f64.to_bits(),
            (1.0_f64 / 3.0).to_bits(),
            2.0_f64.powi(-300).to_bits(),
            1,
        ] {
            let time = CellLocalTime::from_bits(bits).unwrap();
            for mask in 0..8 {
                let mut work = allowance();
                let observation = probe
                    .catalogue_observation(
                        &cell,
                        time,
                        HorizontalObservationMask::from_bits(mask).unwrap(),
                        &mut work,
                    )
                    .unwrap();
                assert_eq!(work.remaining(), 0);
                assert!(std::ptr::eq(observation.cell(), &cell));
                assert_eq!(observation.location(), probe.location());
                for m in 0..MODES {
                    for p in 0..2 {
                        assert_eq!(
                            observation.words().rows[m][p],
                            cell.receipt()
                                .capture(m, p, 0, Equation::Kinematic)
                                .unwrap()
                        );
                    }
                }
                check(&observation);
            }
        }
        assert_eq!(
            (
                state.time().to_bits(),
                state.steps(),
                *state.values(),
                probe.time_bits(),
                probe.steps()
            ),
            before
        );
    }
}

#[test]
fn binary64_one_third_is_not_snapped_to_the_rational_radau_stage() {
    let op = operator(4);
    let start = 2.0_f64.powi(52);
    let mut state = op.state(initial(), start).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(1 << 61), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::RadauIIA, 4.5);
    let theta = (1.0_f64 / 3.0).to_bits();
    let observation = probe
        .catalogue_observation(
            &cell,
            CellLocalTime::from_bits(theta).unwrap(),
            HorizontalObservationMask::new([true, false, true]),
            &mut allowance(),
        )
        .unwrap();
    check(&observation);
    assert_ne!(decoded(theta), q(1, 3));
    assert_ne!(
        signed(observation.height_coefficient(0, 0).unwrap()),
        decoded(observation.words().rows[0][0].stage_height[0])
    );
    assert_ne!(state.time() - start, 4.5);
    assert_eq!(observation.instant().duration_bits(), 4.5_f64.to_bits());
    assert_eq!(
        observation.instant().stage_time_bits(),
        observation.words().rows[0][0].stage_times
    );
    assert_ne!(
        decoded(4.5_f64.to_bits()) * decoded(theta),
        decoded((f64::from_bits(observation.instant().stage_time_bits()[0]) - start).to_bits())
    );
}

#[test]
fn zero_unit_and_scalar_cap_are_exact_and_nonzero_slope_changes_normal_despite_zero_mean_slope() {
    let op = operator(2);
    let mut rest = op.rest(0.0).unwrap();
    let mut probe = ResponseProbe::bind(&rest, point(0), DetailDepth::new(1.0).unwrap());
    let zero = op
        .traction_cell(0.0, 0.125, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let prepared = rest
        .prepare(&zero, Method::RadauIIA, Limits::default(), &mut budget())
        .unwrap();
    let cell = probe.commit(prepared, &mut budget()).unwrap();
    let observation = probe
        .catalogue_observation(
            &cell,
            CellLocalTime::from_bits(1).unwrap(),
            HorizontalObservationMask::new([false; MODES]),
            &mut allowance(),
        )
        .unwrap();
    check(&observation);
    assert_eq!(observation.full_mean_nz().lower_q64(), 1_u128 << 64);
    assert_eq!(observation.mean_nz_difference_upper_q64(), 0);

    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].height[0] = 2.0;
    let mut state = op.state(values, 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::BackwardEuler, 0.125);
    let observation = probe
        .catalogue_observation(
            &cell,
            CellLocalTime::new(0.0).unwrap(),
            HorizontalObservationMask::new([false; MODES]),
            &mut allowance(),
        )
        .unwrap();
    check(&observation);
    assert_eq!(observation.mean_nz_difference_upper_q64(), 1_u128 << 64);
    assert!(observation.full_mean_nz().lower_q64() < 1_u128 << 64);
    // Opposite periodic slopes average to zero, while n_z is even and nonlinear.
    let amplitude = 2.0 * parameters().values()[5] * 2.0_f64.sqrt();
    let slopes: Vec<_> = (0..256)
        .map(|j| amplitude * (2.0 * std::f64::consts::PI * j as f64 / 256.0).sin())
        .collect();
    assert!(slopes.iter().sum::<f64>().abs() < 1e-12);
    let mean_nz = slopes
        .iter()
        .map(|s| 1.0 / (1.0 + s * s).sqrt())
        .sum::<f64>()
        / 256.0;
    assert!(mean_nz < 0.9);
}

#[test]
fn original_wave_scaling_and_full_torus_acquisition_ignore_probe_horizontal_site() {
    let mut previous = None;
    for k0 in [0.5, 1.0] {
        let op = Operator::new(
            Parameters::new([2.0, 3.0, 0.125, 1.25, 0.5, k0]).unwrap(),
            VerticalOrder::STARTING,
        )
        .unwrap();
        let mut state = op.state(initial(), 0.0).unwrap();
        let mut first = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
        let mut second =
            ResponseProbe::bind(&state, point(1 << 62), DetailDepth::new(1.0).unwrap());
        let cell = commit(&mut first, &mut state, Method::BackwardEuler, 0.125);
        second.follow_commit(&cell, &mut budget()).unwrap();
        let a = first
            .catalogue_observation(
                &cell,
                CellLocalTime::new(0.0).unwrap(),
                HorizontalObservationMask::new([true, false, true]),
                &mut allowance(),
            )
            .unwrap();
        let b = second
            .catalogue_observation(
                &cell,
                CellLocalTime::new(0.0).unwrap(),
                HorizontalObservationMask::new([true, false, true]),
                &mut allowance(),
            )
            .unwrap();
        assert_eq!(energy(a.full_slope_energy()), energy(b.full_slope_energy()));
        assert_eq!(a.full_mean_nz().lower_q64(), b.full_mean_nz().lower_q64());
        assert_ne!(a.location().point(), b.location().point());
        if let Some(e) = previous {
            assert_eq!(energy(a.full_slope_energy()), q(4, 1) * e);
        }
        previous = Some(energy(a.full_slope_energy()));
    }
}

#[test]
fn vertical_detail_transfer_keeps_the_same_height_observation_at_the_actual_join() {
    let high = operator(4);
    let low = operator(2);
    let mut state = high.state(initial(), 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let previous = commit(&mut probe, &mut state, Method::RadauIIA, 0.125);
    let mask = HorizontalObservationMask::new([true, false, true]);
    let before = probe
        .catalogue_observation(
            &previous,
            CellLocalTime::new(1.0).unwrap(),
            mask,
            &mut allowance(),
        )
        .unwrap();
    let (mut state, transfer) = state.transfer(&low, previous.receipt()).unwrap();
    probe
        .follow_transfer(&state, &transfer, &mut budget())
        .unwrap();
    let next = commit(&mut probe, &mut state, Method::BackwardEuler, 0.25);
    let after = probe
        .catalogue_observation(
            &next,
            CellLocalTime::new(0.0).unwrap(),
            mask,
            &mut allowance(),
        )
        .unwrap();
    check(&before);
    check(&after);
    for m in 0..MODES {
        for p in 0..2 {
            assert_eq!(
                signed(before.height_coefficient(m, p).unwrap()),
                signed(after.height_coefficient(m, p).unwrap())
            );
            assert_eq!(
                before.words().rows[m][p].stage_height[1],
                after.words().rows[m][p].source_height
            );
        }
    }
    assert_eq!(
        energy(before.full_slope_energy()),
        energy(after.full_slope_energy())
    );
    assert_eq!(
        energy(before.retained_slope_energy()),
        energy(after.retained_slope_energy())
    );
    assert_eq!(
        energy(before.omitted_slope_energy()),
        energy(after.omitted_slope_energy())
    );
    assert_eq!(
        before.full_mean_nz().lower_q64(),
        after.full_mean_nz().lower_q64()
    );
    assert_eq!(
        before.mean_nz_difference_upper_q64(),
        after.mean_nz_difference_upper_q64()
    );
}

#[test]
fn large_admitted_slope_keeps_a_tight_zero_q64_lower_and_exact_unit_cap() {
    let op = operator(2);
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].height[0] = 2.0_f64.powi(100);
    let mut state = op.state(values, 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::BackwardEuler, 0.125);
    let observation = probe
        .catalogue_observation(
            &cell,
            CellLocalTime::new(0.0).unwrap(),
            HorizontalObservationMask::new([false; MODES]),
            &mut allowance(),
        )
        .unwrap();
    check(&observation);
    assert_eq!(observation.full_mean_nz().lower_q64(), 0);
    assert_eq!(
        observation.mean_nz_difference_upper_q64(),
        CATALOGUE_OBSERVATION_UNIT_Q64
    );
}

#[test]
fn time_mask_ancestry_depth_budget_capacity_and_retry_preserve_owners() {
    for bits in [
        f64::NAN.to_bits(),
        f64::INFINITY.to_bits(),
        (-f64::INFINITY).to_bits(),
        (-0.1_f64).to_bits(),
        1.0_f64.to_bits() + 1,
    ] {
        assert_eq!(
            CellLocalTime::from_bits(bits),
            Err(CatalogueObservationRefusal::Time)
        );
    }
    assert_eq!(
        HorizontalObservationMask::from_bits(8),
        Err(CatalogueObservationRefusal::Mask)
    );
    let op = operator(2);
    let mut state = op.state(initial(), 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let stale = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let mut bottom = ResponseProbe::bind(&state, point(0), DetailDepth::new(0.0).unwrap());
    let foreign_op = operator(2);
    let foreign_state = foreign_op.rest(0.0).unwrap();
    let foreign = ResponseProbe::bind(&foreign_state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::RadauIIA, 0.125);
    bottom.follow_commit(&cell, &mut budget()).unwrap();
    let time = CellLocalTime::new(0.5).unwrap();
    let mask = HorizontalObservationMask::new([true, false, false]);
    let mut none = Budget::new(0);
    for wrong in [&stale, &foreign] {
        assert!(matches!(
            wrong.catalogue_observation(&cell, time, mask, &mut none),
            Err(CatalogueObservationRefusal::History)
        ));
    }
    assert!(matches!(
        bottom.catalogue_observation(&cell, time, mask, &mut none),
        Err(CatalogueObservationRefusal::Depth)
    ));
    let mut short = Budget::new(PROBE_CATALOGUE_OBSERVATION_WORK - 1);
    assert!(matches!(
        probe.catalogue_observation(&cell, time, mask, &mut short),
        Err(CatalogueObservationRefusal::Budget)
    ));
    assert_eq!(short.remaining(), PROBE_CATALOGUE_OBSERVATION_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PROBE_CATALOGUE_OBSERVATION_WORK, cancellation);
    assert!(matches!(
        probe.catalogue_observation(&cell, time, mask, &mut cancelled),
        Err(CatalogueObservationRefusal::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    check(
        &probe
            .catalogue_observation(&cell, time, mask, &mut allowance())
            .unwrap(),
    );
    assert_eq!(state.steps(), 1);
    let next = commit(&mut probe, &mut state, Method::BackwardEuler, 0.125);
    assert!(matches!(
        probe.catalogue_observation(&cell, time, mask, &mut none),
        Err(CatalogueObservationRefusal::History)
    ));
    check(
        &probe
            .catalogue_observation(&next, time, mask, &mut allowance())
            .unwrap(),
    );

    let mut tiny = initial();
    tiny[0].height[0] = 2.0_f64.powi(-300);
    let mut state = op.state(tiny, 0.0).unwrap();
    let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
    let cell = commit(&mut probe, &mut state, Method::BackwardEuler, 0.125);
    let before = (
        state.time().to_bits(),
        state.steps(),
        *state.values(),
        probe.time_bits(),
        probe.steps(),
    );
    let mut enough = allowance();
    assert!(matches!(
        probe.catalogue_observation(&cell, time, mask, &mut enough),
        Err(CatalogueObservationRefusal::InputCapacity { .. })
    ));
    assert_eq!(enough.remaining(), 0);
    assert_eq!(
        (
            state.time().to_bits(),
            state.steps(),
            *state.values(),
            probe.time_bits(),
            probe.steps()
        ),
        before
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(12))]
    #[test]
    fn arbitrary_admitted_original_time_words_keep_exact_polynomial_and_root_contract(bits in 0_u64..=0x3ff0_0000_0000_0000, mask in 0_u8..8) {
        let op = operator(2);
        let mut state = op.state(initial(), 0.0).unwrap();
        let mut probe = ResponseProbe::bind(&state, point(0), DetailDepth::new(1.0).unwrap());
        let cell = commit(&mut probe, &mut state, Method::RadauIIA, 0.125);
        let observation = probe.catalogue_observation(&cell, CellLocalTime::from_bits(bits).unwrap(),
            HorizontalObservationMask::from_bits(mask).unwrap(), &mut allowance()).unwrap();
        check(&observation);
    }
}

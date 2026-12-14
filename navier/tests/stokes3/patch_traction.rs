use super::{Coordinates, assert_close, budget, limits, maximum, operator};
use navier::cartesian::{
    Axis3, ExactRational3, InitialSineMode3, PatchOrientation3, PatchTraction3,
    PatchTraction3Error, PatchTraction3Limits, PeriodicPatch3, RadauTransport3Forcing,
    RadauTransport3Limits, RadauTransport3Stage, RationalTurn3, Stokes3Budget, Stokes3Cancellation,
    Stokes3Error, Stokes3Limits, TurnSpan3, initial_pressure3,
};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as R;
#[path = "patch_traction_oracle.rs"]
pub(super) mod oracle;
use oracle::{I, r};

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
fn turn(n: u32, d: u32) -> RationalTurn3 {
    RationalTurn3::new(n, d).unwrap()
}
fn span(n: u32, d: u32) -> TurnSpan3 {
    TurnSpan3::new(n, d).unwrap()
}
fn patch(axis: Axis3, negative: bool, full: bool) -> PeriodicPatch3 {
    PeriodicPatch3::new(
        axis,
        if negative {
            PatchOrientation3::Negative
        } else {
            PatchOrientation3::Positive
        },
        turn(7, 20),
        [turn(9, 10), turn(22, 25)],
        if full {
            [TurnSpan3::full(); 2]
        } else {
            [span(4, 15), span(6, 25)]
        },
    )
}
fn resources() -> PatchTraction3Limits {
    PatchTraction3Limits {
        workspace_bytes: 64 * 1024 * 1024,
        mode_terms: 1_000_000,
        phase_evaluations: 2_000_000,
    }
}
fn endpoint(negative: bool, limbs: &[u64]) -> R {
    let bytes: Vec<_> = limbs.iter().flat_map(|x| x.to_le_bytes()).collect();
    R::new(
        BigInt::from_bytes_le(if negative { Sign::Minus } else { Sign::Plus }, &bytes),
        BigInt::from(1) << 3366,
    )
}
fn rat_turn(value: RationalTurn3) -> R {
    r(i64::from(value.numerator()), i64::from(value.denominator()))
}
fn rat_span(value: TurnSpan3) -> R {
    r(i64::from(value.numerator()), i64::from(value.denominator()))
}
fn enclosing_target(result: &PatchTraction3<'_, '_>) -> [I; 3] {
    let frame = result.frame();
    let grid = frame.velocity().operator().grid();
    let shape = grid.shape();
    let patch = result.patch();
    let a = patch.axis().index();
    let tangents = [(a + 1) % 3, (a + 2) % 3];
    let tables: [Vec<[I; 2]>; 3] = std::array::from_fn(|axis| {
        (0..shape[axis])
            .map(|index| {
                std::array::from_fn(|offset| {
                    if axis == a {
                        oracle::weight(
                            shape[axis],
                            index,
                            offset as i64 + 1,
                            rat_turn(patch.plane()),
                            None,
                        )
                    } else {
                        let t = usize::from(axis == tangents[1]);
                        oracle::weight(
                            shape[axis],
                            index,
                            offset as i64 + 1,
                            rat_turn(patch.starts()[t]),
                            Some(rat_span(patch.spans()[t])),
                        )
                    }
                })
            })
            .collect()
    });
    let area = I::word(grid.lengths()[tangents[0]]).mul(&I::word(grid.lengths()[tangents[1]]));
    let mut total = [I::integer(0), I::integer(0), I::integer(0)];
    for (cell, sample) in result.stress_column_words().iter().enumerate() {
        // Independent integer coordinate map, not Grid3 coordinates or locations.
        let coordinates = [
            cell % shape[0],
            cell / shape[0] % shape[1],
            cell / (shape[0] * shape[1]),
        ];
        for i in 0..3 {
            let mut term = I::word(f64::from_bits(sample[i])).mul(&area);
            for axis in 0..3 {
                term = term.mul(
                    &tables[axis][coordinates[axis]]
                        [usize::from(i != a && (axis == i || axis == a))],
                );
            }
            total[i] = total[i].add(&term);
        }
    }
    let sum = frame
        .pressure()
        .as_slice()
        .iter()
        .fold(r(0, 1), |sum, p| sum + R::from_float(*p).unwrap());
    let gauge = I::rational(
        sum / r(grid.cells() as i64, 1) * rat_span(patch.spans()[0]) * rat_span(patch.spans()[1]),
    )
    .mul(&area);
    total[a] = total[a].add(&gauge);
    if patch.orientation() == PatchOrientation3::Negative {
        total.map(|x| x.neg())
    } else {
        total
    }
}
fn check_endpoints(result: &PatchTraction3<'_, '_>, reference: [I; 3]) {
    for (component, truth) in result.components().iter().zip(reference) {
        let lower = endpoint(
            component.lower_negative(),
            component.lower_numerator().limbs(),
        );
        let upper = endpoint(
            component.upper_negative(),
            component.upper_numerator().limbs(),
        );
        let (ref_lower, ref_upper) = truth.bounds();
        assert!(
            lower <= ref_lower && ref_upper <= upper,
            "finite target escaped interval"
        );
        let center = R::from_float(component.center()).unwrap();
        let radius = R::from_float(component.radius()).unwrap();
        assert!(
            &center - &radius <= lower && upper <= &center + &radius,
            "actual returned centre lacks its stated radius"
        );
    }
}

#[test]
fn patch_traction_uses_committed_radau_endpoint_pressure() {
    let shape = [4, 3, 3];
    let lengths = [1.0; 3];
    let grid = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.25);
    let pressures = [0.125, 0.25].map(|amplitude| {
        (0..grid.n)
            .map(|cell| amplitude * [0.0, -1.0, -2.0, -1.0][cell % shape[0]])
            .collect::<Vec<_>>()
    });
    let [first_force, endpoint_force] = pressures.each_ref().map(|p| grid.gradient(p));
    let forcing = RadauTransport3Forcing::new(
        op.force(first_force.clone()).unwrap(),
        op.force(endpoint_force.clone()).unwrap(),
    );
    let mut state = op
        .state(vec![0.0; 3 * grid.n], vec![0.0; grid.n], 0.0)
        .unwrap();
    let mut work = budget();
    let policy = RadauTransport3Limits {
        endpoint: Stokes3Limits {
            workspace_values: 192 * grid.n + 32768,
            momentum: 1e-11,
            ..limits(&op)
        },
        max_iterations: 4,
        outgoing_cfl: 0.25,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-11,
        momentum_drift: 1e-8,
        residual_work: 1e-7,
        divergence_work: 1e-7,
        pressure_work: 1e-7,
        external_work: 1.0,
        temporal_loss: 1.0,
        stage_reconstruction: 1e-11,
        derivative_rounding: 1e-10,
        native_work: 1e-8,
        stage_time_error: 1e-12,
    };
    let prepared = state
        .prepare_radau_transport(forcing, 0.125, policy, &mut work)
        .unwrap();

    // Exact pure-gradient stages at rest, with a small allowance for the FFT solve.
    let stage_one = prepared.receipt().one_third();
    let stage_two = prepared.candidate();
    for (velocity, pressure, expected) in [
        (stage_one.velocity(), stage_one.pressure(), &pressures[0]),
        (stage_two.velocity(), stage_two.pressure(), &pressures[1]),
    ] {
        assert!(maximum(velocity.as_slice()) <= 1e-12);
        assert_close(pressure.as_slice(), expected, 1e-12);
    }
    let candidate_velocity = stage_two.velocity().as_slice().as_ptr();
    let candidate_pressure = stage_two.pressure().as_slice().as_ptr();
    let velocity_words: Vec<_> = stage_two
        .velocity()
        .as_slice()
        .iter()
        .map(|value| value.to_bits())
        .collect();
    let pressure_words: Vec<_> = stage_two
        .pressure()
        .as_slice()
        .iter()
        .map(|value| value.to_bits())
        .collect();
    let outcome = prepared.commit();
    let frame = outcome.committed();
    assert_eq!(frame.velocity().as_slice().as_ptr(), candidate_velocity);
    assert_eq!(frame.pressure().as_slice().as_ptr(), candidate_pressure);
    assert!(
        frame
            .velocity()
            .as_slice()
            .iter()
            .map(|value| value.to_bits())
            .eq(velocity_words)
    );
    assert!(
        frame
            .pressure()
            .as_slice()
            .iter()
            .map(|value| value.to_bits())
            .eq(pressure_words)
    );
    assert_eq!(frame.pressure().as_slice()[0], 0.0);
    assert_eq!((frame.step(), frame.time()), (1, 0.125));
    assert_eq!(
        (outcome.previous().step(), outcome.previous().time()),
        (0, 0.0)
    );
    assert_eq!(maximum(outcome.previous().pressure().as_slice()), 0.0);
    assert_eq!(
        outcome
            .receipt()
            .forcing()
            .at(RadauTransport3Stage::OneThird)
            .as_slice(),
        first_force
    );
    assert_eq!(
        outcome
            .receipt()
            .forcing()
            .at(RadauTransport3Stage::Endpoint)
            .as_slice(),
        endpoint_force
    );

    let patch = PeriodicPatch3::new(
        Axis3::X,
        PatchOrientation3::Positive,
        turn(1, 8),
        [turn(0, 1); 2],
        [TurnSpan3::full(); 2],
    );
    let observed = frame
        .stress_flux()
        .patch_traction(patch, resources(), &mut work)
        .unwrap();
    assert!(std::ptr::eq(observed.frame(), frame));

    // Reconstruct XX from independent cell indices. Charge any rounding
    // between the exact decoded stress and the separately gathered word.
    let exact = |value| R::from_float(value).unwrap();
    let u = frame.velocity().as_slice();
    let p = frame.pressure().as_slice();
    let word_pad = r(1, 1 << 48);
    let mut normal = I::integer(0);
    for (cell, column) in observed.stress_column_words().iter().enumerate() {
        let x = cell % shape[0];
        let previous = cell - x + (x + shape[0] - 1) % shape[0];
        let stress = (exact(u[cell]) - exact(u[previous])) * r(2, 1) - exact(p[cell]);
        let gathered = exact(f64::from_bits(column[0]));
        let gap = &gathered - stress;
        assert!(-&word_pad <= gap && gap <= word_pad);
        // The half-cell point row on four cells at turn 1/8 is exactly
        // (3, 1, -1, 1)/4, with tangent means 1/3 on each full span.
        normal = normal.add(&I::rational(
            (gathered * r([3, 1, -1, 1][x], 1) + exact(p[cell])) / r(36, 1),
        ));
    }
    let [_, y, z] = enclosing_target(&observed);
    check_endpoints(&observed, [normal, y, z]);

    // Cell-centred cos(x) survives the strict band. At the first cell centre
    // and unit full tangents its zero-mean normal values are 0, -1/8 and -1/4.
    let normal = &observed.components()[0];
    let pad = r(1, 1 << 36);
    let lower = endpoint(normal.lower_negative(), normal.lower_numerator().limbs());
    let upper = endpoint(normal.upper_negative(), normal.upper_numerator().limbs());
    assert!(r(-1, 4) - &pad <= lower && upper <= r(-1, 4) + &pad);
    assert!(upper < r(-1, 8));
}

#[test]
fn patch_traction_rational_geometry_preserves_full_spans_and_refuses_invalid_data() {
    assert_eq!(turn(19, 10), turn(9, 10));
    assert_eq!(turn(4, 10), turn(2, 5));
    assert_eq!(span(7, 7), TurnSpan3::full());
    assert!(span(7, 7).is_full());
    assert!(RationalTurn3::new(1, 0).is_err());
    for pair in [(0, 1), (2, 1), (1, 0)] {
        assert!(TurnSpan3::new(pair.0, pair.1).is_err());
    }
}

#[test]
fn patch_traction_all_staggered_columns_and_signs_enclose_independent_finite_target() {
    let shape = [3, 4, 5];
    let op = operator(shape, [1.5, 2.25, 3.125], 0.125);
    let n = op.grid().cells();
    let u = (0..3 * n)
        .map(|i| ((i * 17 % 31) as f64 - 15.0) / 32.0)
        .collect();
    let mut p: Vec<_> = (0..n).map(|i| (i % 11) as f64 / 16.0).collect();
    p[0] = 0.0;
    let state = op.state(u, p, 0.0).unwrap();
    let before = super::words(state.current().velocity().as_slice());
    for axis in AXES {
        for full in [false, true] {
            let positive = state
                .current()
                .stress_flux()
                .patch_traction(patch(axis, false, full), resources(), &mut budget())
                .unwrap();
            check_endpoints(&positive, enclosing_target(&positive));
            let negative = state
                .current()
                .stress_flux()
                .patch_traction(patch(axis, true, full), resources(), &mut budget())
                .unwrap();
            assert_eq!(positive.centers().map(|x| -x), negative.centers());
            assert_eq!(positive.radii(), negative.radii());
            assert_eq!(positive.stress_column_words().len(), n);
            assert_eq!(positive.frame() as *const _, state.current() as *const _);
            let cost = positive.cost();
            assert_eq!(
                cost.operations,
                cost.weight_rows
                    + cost.mode_terms
                    + cost.phase_evaluations
                    + cost.sample_rows
                    + cost.pressure_rows
                    + cost.reduction_rows
                    + cost.integer_divisions
            );
        }
    }
    assert_eq!(before, super::words(state.current().velocity().as_slice()));
}

#[test]
fn patch_traction_pressure_only_half_period_and_full_plane_zeros_on_cyclic_grids() {
    for axis in AXES {
        let a = axis.index();
        let b = (a + 1) % 3;
        let mut shape = [0; 3];
        shape[a] = 5;
        shape[b] = 6;
        shape[(a + 2) % 3] = 7;
        let op = operator(shape, oracle::LENGTHS, 0.05);
        let n = op.grid().cells();
        let p: Vec<_> = (0..n)
            .map(|cell| {
                let coordinate = [
                    cell % shape[0],
                    cell / shape[0] % shape[1],
                    cell / (shape[0] * shape[1]),
                ][b];
                // Exact sampled frequency two on six cells, with native cell-zero subtraction.
                if coordinate % 3 == 1 { -1.5 } else { 0.0 }
            })
            .collect();
        let state = op.state(vec![0.0; 3 * n], p, 0.0).unwrap();
        for negative in [false, true] {
            for full in [false, true] {
                let q = PeriodicPatch3::new(
                    axis,
                    if negative {
                        PatchOrientation3::Negative
                    } else {
                        PatchOrientation3::Positive
                    },
                    turn(7, 20),
                    [turn(9, 10), turn(22, 25)],
                    [
                        if full { TurnSpan3::full() } else { span(1, 2) },
                        TurnSpan3::full(),
                    ],
                );
                let observed = state
                    .current()
                    .stress_flux()
                    .patch_traction(q, resources(), &mut budget())
                    .unwrap();
                for (i, component) in observed.components().iter().enumerate() {
                    if i != a {
                        assert_eq!(component.center(), 0.0);
                        assert_eq!(component.radius(), 0.0);
                    }
                    assert!(
                        component.center().abs() <= component.radius(),
                        "exact half-period/full-plane zero escaped enclosure"
                    );
                }
            }
        }
        let proper = state
            .current()
            .stress_flux()
            .patch_traction(patch(axis, false, false), resources(), &mut budget())
            .unwrap();
        assert!(
            proper.centers()[a].abs() > 0.01,
            "potential-only traction must remain observable"
        );
    }
    let op = operator([7, 9, 11], oracle::LENGTHS, 0.05);
    let n = op.grid().cells();
    let u: Vec<_> = (0..3 * n).map(|i| (i % 13) as f64 / 8.0).collect();
    let state = op.state(u, vec![0.0; n], 0.0).unwrap();
    assert!(
        op.divergence(state.current().velocity())
            .unwrap()
            .iter()
            .any(|value| value.abs() > 0.1)
    );
    for axis in AXES {
        state
            .current()
            .stress_flux()
            .patch_traction(patch(axis, false, false), resources(), &mut budget())
            .unwrap();
    }
}

#[test]
fn patch_traction_refuses_nonrepresentable_physical_load_without_installing_anything() {
    let op = operator([3, 3, 3], [1e100, 1e100, 1.0], 0.05);
    let n = op.grid().cells();
    let mut p = vec![0.0; n];
    p[1] = 1.0;
    let finite = op.state(vec![0.0; 3 * n], p.clone(), 0.0).unwrap();
    let q = patch(Axis3::Z, false, false);
    let observed = finite
        .current()
        .stress_flux()
        .patch_traction(q, resources(), &mut budget())
        .unwrap();
    let operations = observed.cost().operations;

    p[1] = 1e300;
    let state = op.state(vec![0.0; 3 * n], p, 0.0).unwrap();
    let stress = state.current().stress_flux();
    // The two tangential results are finite. The Z result overflows only
    // after its own final debit, and partial successes cannot escape.
    for remaining_after_rows in 0..8 {
        let mut work = Stokes3Budget::new(operations - 8 + remaining_after_rows);
        assert!(matches!(
            stress.patch_traction(q, resources(), &mut work),
            Err(PatchTraction3Error::Stokes(Stokes3Error::Work))
        ));
        assert_eq!(work.remaining(), remaining_after_rows % 2);
    }
    let mut work = Stokes3Budget::new(operations);
    assert!(matches!(
        stress.patch_traction(q, resources(), &mut work),
        Err(PatchTraction3Error::OutputOverflow)
    ));
    assert_eq!(work.remaining(), 0);
    assert_eq!(state.current().pressure().as_slice()[1], 1e300);
}

#[test]
fn patch_traction_resource_and_cancellation_refusals_preserve_frame_and_spending() {
    let op = operator([3, 4, 5], oracle::LENGTHS, 0.05);
    let n = op.grid().cells();
    let state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let stress = state.current().stress_flux();
    let q = patch(Axis3::X, false, false);
    let mut no_space = resources();
    no_space.workspace_bytes = 0;
    let mut work = budget();
    let before = work.remaining();
    assert!(matches!(
        stress.patch_traction(q, no_space, &mut work),
        Err(PatchTraction3Error::Workspace { .. })
    ));
    assert_eq!(work.remaining(), before);
    let mut no_modes = resources();
    no_modes.mode_terms = 0;
    assert!(matches!(
        stress.patch_traction(q, no_modes, &mut work),
        Err(PatchTraction3Error::ModeTerms { .. })
    ));
    let mut no_phases = resources();
    no_phases.phase_evaluations = 0;
    assert!(matches!(
        stress.patch_traction(q, no_phases, &mut work),
        Err(PatchTraction3Error::PhaseEvaluations { .. })
    ));
    let mut short = Stokes3Budget::new(5);
    assert!(matches!(
        stress.patch_traction(q, resources(), &mut short),
        Err(PatchTraction3Error::Stokes(Stokes3Error::Work))
    ));
    assert_eq!(short.remaining(), 0);
    let cancel = Stokes3Cancellation::default();
    cancel.cancel();
    let mut cancelled = Stokes3Budget::with_cancellation(99, cancel);
    assert!(matches!(
        stress.patch_traction(q, resources(), &mut cancelled),
        Err(PatchTraction3Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert_eq!(cancelled.remaining(), 99);
    assert!(
        state
            .current()
            .velocity()
            .as_slice()
            .iter()
            .all(|v| *v == 0.0)
    );
}

#[test]
fn patch_traction_full_span_and_half_span_harmonic_zeros_are_exact_before_phases() {
    let shape = [5, 6, 7];
    let op = operator(shape, oracle::LENGTHS, 0.05);
    let n = op.grid().cells();
    let state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let full = state
        .current()
        .stress_flux()
        .patch_traction(patch(Axis3::X, false, true), resources(), &mut budget())
        .unwrap();
    assert_eq!(full.centers(), [0.0; 3]);
    assert_eq!(full.radii(), [0.0; 3]);
    for axis in [Axis3::Y, Axis3::Z] {
        for row in full.axis_weights(axis) {
            for weight in row {
                let count = shape[axis.index()] as i128;
                let scale = 1_i128 << 48;
                assert!(
                    i128::from(weight.lower_q48()) * count <= scale
                        && scale <= i128::from(weight.upper_q48()) * count
                );
            }
        }
    }
    let half = PeriodicPatch3::new(
        Axis3::X,
        PatchOrientation3::Positive,
        turn(7, 20),
        [turn(9, 10), turn(22, 25)],
        [span(1, 2); 2],
    );
    let observed = state
        .current()
        .stress_flux()
        .patch_traction(half, resources(), &mut budget())
        .unwrap();
    assert!(observed.cost().phase_evaluations < 2 * observed.cost().mode_terms);
}

fn physical_error(result: &PatchTraction3<'_, '_>, stage: &str) -> R {
    let p = result.patch();
    let truth = oracle::physical(
        p.axis().index(),
        p.orientation() == PatchOrientation3::Negative,
        rat_turn(p.plane()),
        p.starts().map(rat_turn),
        p.spans().map(rat_span),
    );
    let mut sum = r(0, 1);
    for (component, target) in result.components().iter().zip(&truth) {
        let (lo, hi) = target.bounds();
        let center = R::from_float(component.center()).unwrap();
        let abs = |x: R| if x < r(0, 1) { -x } else { x };
        // This compares the actual returned centre directly. Its finite-target
        // arithmetic radius is established separately, not charged a second time.
        let gap = abs(&center - lo).max(abs(hi - &center));
        sum += &gap * &gap;
        assert!(
            component.radius() < 1e-8,
            "finite-target arithmetic enclosure is unexpectedly wide"
        );
    }
    retain_physical_record(result, stage, &truth, &sum);
    sum
}

fn initial_model_acceptance(observed: &PatchTraction3<'_, '_>) {
    assert_eq!(observed.frame().step(), 0);
    assert_eq!(observed.frame().time(), 0.0);
    assert_eq!(
        observed.frame().velocity().operator().grid().shape(),
        [36, 40, 44]
    );
    let exact = |[n, d]: [i64; 2]| ExactRational3::new(i128::from(n), i128::from(d)).unwrap();
    let lengths = oracle::EXACT_LENGTHS.map(exact);
    for (word, [n, d]) in observed
        .frame()
        .velocity()
        .operator()
        .grid()
        .lengths()
        .into_iter()
        .zip(oracle::EXACT_LENGTHS)
    {
        assert_eq!(R::from_float(word).unwrap(), r(n, d));
    }
    let modes = oracle::MODES.map(|(frequency, velocity, phase, _)| {
        InitialSineMode3::new(
            frequency.map(|value| i32::try_from(value).unwrap()),
            velocity.map(exact),
            turn(
                u32::try_from(phase[0]).unwrap(),
                u32::try_from(phase[1]).unwrap(),
            ),
        )
    });
    let source = initial_pressure3(lengths, modes).unwrap();
    let correction = source.traction(observed.patch()).unwrap();
    assert!(std::ptr::eq(correction.source(), &source));
    assert_eq!(correction.patch(), observed.patch());
    let p = observed.patch();
    let (linear, nonlinear) = oracle::initial_targets(
        p.axis().index(),
        p.orientation() == PatchOrientation3::Negative,
        rat_turn(p.plane()),
        p.starts().map(rat_turn),
        p.spans().map(rat_span),
    );
    // This is a consumer-formed binary64 centre, including midpoint conversion
    // and the final rounded addition. The independent nonlinear target above
    // never reads correction. Its radius is not added to the word error again.
    let correction_centers = correction.vector().map(|value| {
        (value.lower_q48() as f64 + value.upper_q48() as f64) / (2.0 * 281_474_976_710_656.0)
    });
    let centers = observed.centers();
    let corrected = std::array::from_fn(|i| centers[i] + correction_centers[i]);
    let linear_error = oracle::squared_distance(centers, &linear);
    let nonlinear_error = oracle::squared_distance(centers, &nonlinear);
    let corrected_error = oracle::squared_distance(corrected, &nonlinear);
    let tolerance_squared = r(1, 250_000);
    assert!(linear_error.1 <= tolerance_squared);
    assert!(nonlinear_error.0 > tolerance_squared);
    assert!(corrected_error.1 <= tolerance_squared);
    eprintln!(
        "STOKES3_INITIAL_MODEL axis={:?} linear=[{:.11e},{:.11e}] nonlinear=[{:.11e},{:.11e}] corrected=[{:.11e},{:.11e}]",
        p.axis(),
        oracle::diagnostic(&linear_error.0).sqrt(),
        oracle::diagnostic(&linear_error.1).sqrt(),
        oracle::diagnostic(&nonlinear_error.0).sqrt(),
        oracle::diagnostic(&nonlinear_error.1).sqrt(),
        oracle::diagnostic(&corrected_error.0).sqrt(),
        oracle::diagnostic(&corrected_error.1).sqrt(),
    );
    eprintln!(
        "STOKES3_INITIAL_MODEL_EXACT axis={:?} linear_squared=[{},{}] nonlinear_squared=[{},{}] corrected_squared=[{},{}]",
        p.axis(),
        linear_error.0,
        linear_error.1,
        nonlinear_error.0,
        nonlinear_error.1,
        corrected_error.0,
        corrected_error.1,
    );
    eprintln!(
        "STOKES3_INITIAL_MODEL_WORDS axis={:?} original={:?} correction={:?} corrected={:?}",
        p.axis(),
        centers.map(f64::to_bits),
        correction_centers.map(f64::to_bits),
        corrected.map(f64::to_bits),
    );
}

fn retain_physical_record(
    result: &PatchTraction3<'_, '_>,
    stage: &str,
    truth: &[I; 3],
    squared: &R,
) {
    use std::io::Write;
    let Some(directory) = std::env::var_os("NAVIER_PATCH_TRACTION_EVIDENCE") else {
        return;
    };
    let directory = std::path::PathBuf::from(directory);
    assert!(directory.is_dir());
    let shape = result.frame().velocity().operator().grid().shape();
    let axis = result.patch().axis().index();
    let prefix = format!("{}-{}-{}-{stage}-{axis}", shape[0], shape[1], shape[2]);
    let create = |suffix: &str| {
        std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(directory.join(format!("{prefix}.{suffix}")))
            .unwrap()
    };
    let mut samples = std::io::BufWriter::new(create("stress-column.bin"));
    for row in result.stress_column_words() {
        for word in row {
            samples.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    samples.flush().unwrap();
    let mut pressure = std::io::BufWriter::new(create("pressure.bin"));
    for value in result.frame().pressure().as_slice() {
        pressure.write_all(&value.to_bits().to_le_bytes()).unwrap();
    }
    pressure.flush().unwrap();
    let mut weights = std::io::BufWriter::new(create("weights.bin"));
    for axis in AXES {
        for row in result.axis_weights(axis) {
            for weight in row {
                weights
                    .write_all(&weight.lower_q48().to_le_bytes())
                    .unwrap();
                weights
                    .write_all(&weight.upper_q48().to_le_bytes())
                    .unwrap();
            }
        }
    }
    weights.flush().unwrap();
    let components=result.components().iter().zip(truth).map(|(value,reference)|format!(
        "{{\"center_hex\":\"{:016x}\",\"radius_hex\":\"{:016x}\",\"reference_lower_q192\":\"{}\",\"reference_upper_q192\":\"{}\",\"target_lower\":\"{}\",\"target_upper\":\"{}\"}}",
        value.center_word(),value.radius_word(),reference.lo,reference.hi,
        endpoint(value.lower_negative(),value.lower_numerator().limbs()),endpoint(value.upper_negative(),value.upper_numerator().limbs()))).collect::<Vec<_>>().join(",");
    let patch = result.patch();
    let starts = patch.starts();
    let spans = patch.spans();
    let length_words = result
        .frame()
        .velocity()
        .operator()
        .grid()
        .lengths()
        .map(|x| format!("\"{:016x}\"", x.to_bits()))
        .join(",");
    let record = format!(
        "{{\"schema\":\"patch-traction-physical-v1\",\"sourceQualified\":false,\"shape\":{:?},\"stage\":\"{stage}\",\"axis\":{axis},\"time_hex\":\"{:016x}\",\"step\":{},\"length_hex\":[{}],\"plane\":[{},{}],\"starts\":[[{},{}],[{},{}]],\"spans\":[[{},{}],[{},{}]],\"reference_fractional_bits\":192,\"components\":[{}],\"squared_error_upper\":\"{}\",\"target\":\"1/500\"}}\n",
        shape,
        result.frame().time().to_bits(),
        result.frame().step(),
        length_words,
        patch.plane().numerator(),
        patch.plane().denominator(),
        starts[0].numerator(),
        starts[0].denominator(),
        starts[1].numerator(),
        starts[1].denominator(),
        spans[0].numerator(),
        spans[0].denominator(),
        spans[1].numerator(),
        spans[1].denominator(),
        components,
        squared
    );
    create("json").write_all(record.as_bytes()).unwrap();
}

#[test]
fn patch_traction_six_mode_initial_and_prepared_physical_acceptance() {
    let mut finest = Vec::new();
    for shape in [[9, 10, 11], [18, 20, 22], [36, 40, 44]] {
        let op = operator(shape, oracle::LENGTHS, 0.05);
        let (u, p, f) = oracle::samples(shape);
        let mut state = op.state(u, p, 0.0).unwrap();
        for axis in AXES {
            let observed = state
                .current()
                .stress_flux()
                .patch_traction(patch(axis, false, false), resources(), &mut budget())
                .unwrap();
            let error = physical_error(&observed, "initial");
            eprintln!(
                "initial patch {shape:?} {axis:?}: error upper {:.9e}",
                oracle::diagnostic(&error).sqrt()
            );
            if shape == [36, 40, 44] {
                assert!(
                    error <= r(1, 250_000),
                    "fixed finest initial target 0.002 was missed"
                );
                initial_model_acceptance(&observed);
            }
        }
        let force = op.force(f.clone()).unwrap();
        let prepared = state
            .prepare(force, 0.2, limits(&op), &mut budget())
            .unwrap();
        for axis in AXES {
            let observed = prepared
                .candidate()
                .stress_flux()
                .patch_traction(patch(axis, false, false), resources(), &mut budget())
                .unwrap();
            let error = physical_error(&observed, "prepared-one");
            eprintln!(
                "prepared patch {shape:?} {axis:?}: error upper {:.9e}",
                oracle::diagnostic(&error).sqrt()
            );
            if shape == [36, 40, 44] {
                assert!(
                    error <= r(1, 250_000),
                    "fixed finest prepared target 0.002 was missed"
                );
                finest.push(error);
            }
        }
        drop(prepared);
        if shape == [36, 40, 44] {
            state
                .prepare(
                    op.force(f.clone()).unwrap(),
                    0.1,
                    limits(&op),
                    &mut budget(),
                )
                .unwrap()
                .commit();
            let prepared = state
                .prepare(op.force(f).unwrap(), 0.1, limits(&op), &mut budget())
                .unwrap();
            for axis in AXES {
                let observed = prepared
                    .candidate()
                    .stress_flux()
                    .patch_traction(patch(axis, false, false), resources(), &mut budget())
                    .unwrap();
                let error = physical_error(&observed, "prepared-two");
                eprintln!(
                    "two-step patch {shape:?} {axis:?}: error upper {:.9e}",
                    oracle::diagnostic(&error).sqrt()
                );
                assert!(
                    error <= r(1, 250_000),
                    "fixed finest two-step target 0.002 was missed"
                );
            }
        }
    }
    assert_eq!(finest.len(), 3);
}

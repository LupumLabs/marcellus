use super::momentum::{complete_row_oracle, force_values, source_values, stored_coefficients};
use super::{budget, limits, operator, state_snapshot};
use navier::cartesian::{
    MomentumSquares3, MomentumSquares3Error, MomentumSquares3Outcome, PeriodicStokes3,
    PreparedStokes3, Stokes3Budget, Stokes3Cancellation, Stokes3Error, StokesFrame3, StokesState3,
};
use navier::reference::Register;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use proptest::prelude::*;

const SHAPE: [usize; 3] = [3, 4, 5];
const LENGTHS: [f64; 3] = [1.7, 3.1, 6.2];
const VISCOSITY: f64 = 0.37;
const TIMESTEP: f64 = 0.13;

#[derive(Debug, PartialEq, Eq)]
struct FrameImage {
    velocity: Vec<u64>,
    pressure: Vec<u64>,
    velocity_pointer: usize,
    pressure_pointer: usize,
    time: u64,
    step: u64,
}

#[derive(Debug, PartialEq, Eq)]
struct DiagnosticsImage {
    momentum: Vec<u64>,
    divergence: Vec<u64>,
    mean_velocity: [u64; 3],
    pressure_mean: u64,
    velocity_imaginary: u64,
    pressure_imaginary: u64,
    work: [u64; 8],
}

#[derive(Debug, PartialEq, Eq)]
struct PreparedImage {
    source: FrameImage,
    candidate: FrameImage,
    force: Vec<u64>,
    force_pointer: usize,
    timestep: u64,
    source_time: u64,
    endpoint_time: u64,
    step: u64,
    limits: (usize, [u64; 5]),
    operations: u64,
    workspace_values: usize,
    diagnostics: DiagnosticsImage,
}

fn words(values: &[f64]) -> Vec<u64> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn frame_image(frame: &StokesFrame3<'_>) -> FrameImage {
    FrameImage {
        velocity: words(frame.velocity().as_slice()),
        pressure: words(frame.pressure().as_slice()),
        velocity_pointer: frame.velocity().as_slice().as_ptr() as usize,
        pressure_pointer: frame.pressure().as_slice().as_ptr() as usize,
        time: frame.time().to_bits(),
        step: frame.step(),
    }
}

fn prepared_image(prepared: &PreparedStokes3<'_, '_>) -> PreparedImage {
    let receipt = prepared.receipt();
    let limits = receipt.limits();
    let diagnostics = receipt.diagnostics();
    let work = diagnostics.work();
    PreparedImage {
        source: frame_image(prepared.source()),
        candidate: frame_image(prepared.candidate()),
        force: words(receipt.force().as_slice()),
        force_pointer: receipt.force().as_slice().as_ptr() as usize,
        timestep: receipt.timestep().to_bits(),
        source_time: receipt.source_time().to_bits(),
        endpoint_time: receipt.endpoint_time().to_bits(),
        step: receipt.step(),
        limits: (
            limits.workspace_values,
            [
                limits.momentum.to_bits(),
                limits.divergence.to_bits(),
                limits.velocity_imaginary.to_bits(),
                limits.pressure_imaginary.to_bits(),
                limits.work_balance.to_bits(),
            ],
        ),
        operations: receipt.operations(),
        workspace_values: receipt.workspace_values(),
        diagnostics: DiagnosticsImage {
            momentum: words(diagnostics.momentum_residual()),
            divergence: words(diagnostics.divergence()),
            mean_velocity: diagnostics.mean_velocity().map(f64::to_bits),
            pressure_mean: diagnostics.pressure_mean().to_bits(),
            velocity_imaginary: diagnostics.velocity_imaginary().to_bits(),
            pressure_imaginary: diagnostics.pressure_imaginary().to_bits(),
            work: [
                work.old_energy.to_bits(),
                work.energy.to_bits(),
                work.temporal_dissipation.to_bits(),
                work.viscous_dissipation.to_bits(),
                work.force_work.to_bits(),
                work.residual_work.to_bits(),
                work.pressure_work.to_bits(),
                work.defect.to_bits(),
            ],
        },
    }
}

fn prepare_state<'s, 'a>(
    op: &'a PeriodicStokes3,
    state: &'s mut StokesState3<'a>,
    force: Vec<f64>,
    timestep: f64,
    allowance: &mut Stokes3Budget,
) -> PreparedStokes3<'s, 'a> {
    state
        .prepare(op.force(force).unwrap(), timestep, limits(op), allowance)
        .unwrap()
}

fn zero_rational() -> BigRational {
    BigRational::from_integer(BigInt::from(0_u8))
}

fn exact_sum(prepared: &PreparedStokes3<'_, '_>, through: usize) -> BigRational {
    let (inverse, rates) = stored_coefficients(prepared.source().velocity().operator());
    (0..through).fold(zero_rational(), |sum, face| {
        let row = complete_row_oracle(prepared, inverse, rates, face);
        sum + row.clone() * row
    })
}

// Decode the public 198-limb readout by bytes, independently of Register's
// arithmetic operations, then compare it on the declared 2^-6444 lattice.
fn register_fraction(register: &Register<198>) -> BigRational {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    let numerator = BigInt::from_bytes_le(Sign::Plus, &bytes);
    BigRational::new(numerator, BigInt::from(1_u8) << 6444)
}

fn assert_prefix<'r, 's, 'a>(
    prefix: &MomentumSquares3<'r, 's, 'a>,
    prepared: &PreparedStokes3<'s, 'a>,
    expected_count: usize,
    expected: &BigRational,
) {
    assert!(std::ptr::eq(prefix.prepared(), prepared));
    assert_eq!(prefix.count(), expected_count as u64);
    assert_eq!(
        prefix.face_count(),
        prepared.source().velocity().operator().grid().face_count() as u64
    );
    assert_eq!(register_fraction(prefix.numerator()), *expected);
}

fn assert_complete<'r, 's, 'a>(
    complete: &navier::cartesian::CompleteMomentumSquares3<'r, 's, 'a>,
    prepared: &PreparedStokes3<'s, 'a>,
    expected: &BigRational,
) {
    assert!(std::ptr::eq(complete.prepared(), prepared));
    let faces = prepared.source().velocity().operator().grid().face_count();
    assert_eq!(complete.count(), faces as u64);
    assert_eq!(complete.face_count(), faces as u64);
    assert_eq!(register_fraction(complete.numerator()), *expected);
}

fn complete_by_schedule<'r, 's, 'a>(
    prepared: &'r PreparedStokes3<'s, 'a>,
    chunks: &[usize],
) -> navier::cartesian::CompleteMomentumSquares3<'r, 's, 'a> {
    let faces = prepared.source().velocity().operator().grid().face_count();
    let mut prefix = prepared.momentum_squares().unwrap();
    let mut allowance = Stokes3Budget::new(faces as u64 + 13);
    for &quota in chunks {
        let prior_count = prefix.count();
        let prior_credit = allowance.remaining();
        prefix.advance(quota, &mut allowance).unwrap();
        assert_eq!(
            prefix.count() - prior_count,
            quota.min(faces - prior_count as usize) as u64
        );
        assert_eq!(
            allowance.remaining(),
            prior_credit - (prefix.count() - prior_count)
        );
    }
    while prefix.count() < faces as u64 {
        prefix.advance(usize::MAX, &mut allowance).unwrap();
    }
    let before_noop = allowance.remaining();
    prefix.advance(usize::MAX, &mut allowance).unwrap();
    assert_eq!(allowance.remaining(), before_noop);
    assert_eq!(allowance.remaining(), 13);
    match prefix.finish() {
        MomentumSquares3Outcome::Complete(complete) => complete,
        MomentumSquares3Outcome::Pending(_) => panic!("all prepared faces were advanced"),
    }
}

#[test]
fn every_anisotropic_face_prefix_matches_the_independent_coordinate_oracle() {
    let op = operator(SHAPE, LENGTHS, VISCOSITY);
    let cells = op.grid().cells();
    let mut state = op
        .state(source_values(3 * cells), vec![0.0; cells], 1.0)
        .unwrap();
    let prior_state = state_snapshot(&state);
    {
        let mut preparation_allowance = budget();
        let prepared = prepare_state(
            &op,
            &mut state,
            force_values(3 * cells),
            TIMESTEP,
            &mut preparation_allowance,
        );
        let before = prepared_image(&prepared);
        let faces = op.grid().face_count();
        let mut prefix = prepared.momentum_squares().unwrap();
        let mut allowance = Stokes3Budget::new(faces as u64 + 7);
        let mut expected = zero_rational();
        assert_prefix(&prefix, &prepared, 0, &expected);
        assert_eq!(register_fraction(prefix.numerator()), zero_rational());

        let (inverse, rates) = stored_coefficients(&op);
        for face in 0..faces {
            let prior_credit = allowance.remaining();
            prefix.advance(1, &mut allowance).unwrap();
            assert_eq!(allowance.remaining(), prior_credit - 1);
            let row = complete_row_oracle(&prepared, inverse, rates, face);
            expected += row.clone() * row;
            assert_prefix(&prefix, &prepared, face + 1, &expected);
        }

        let credits_at_completion = allowance.remaining();
        prefix.advance(usize::MAX, &mut allowance).unwrap();
        assert_eq!(allowance.remaining(), credits_at_completion);
        let complete = match prefix.finish() {
            MomentumSquares3Outcome::Complete(complete) => complete,
            MomentumSquares3Outcome::Pending(_) => panic!("all faces were advanced"),
        };
        assert_complete(&complete, &prepared, &expected);
        assert_eq!(prepared_image(&prepared), before);
    }
    assert_eq!(state_snapshot(&state), prior_state);
}

#[test]
fn zero_rows_and_chunk_schedules_preserve_count_and_exact_total() {
    {
        let op = operator(SHAPE, LENGTHS, VISCOSITY);
        let cells = op.grid().cells();
        let mut state = op
            .state(vec![0.0; 3 * cells], vec![0.0; cells], 0.0)
            .unwrap();
        let mut preparation_allowance = budget();
        let prepared = prepare_state(
            &op,
            &mut state,
            vec![0.0; 3 * cells],
            TIMESTEP,
            &mut preparation_allowance,
        );
        let faces = op.grid().face_count();
        let (inverse, rates) = stored_coefficients(&op);
        for face in 0..faces {
            assert_eq!(
                complete_row_oracle(&prepared, inverse, rates, face),
                zero_rational()
            );
        }
        let mut zero_prefix = prepared.momentum_squares().unwrap();
        let mut zero_budget = Stokes3Budget::new(faces as u64);
        zero_prefix.advance(usize::MAX, &mut zero_budget).unwrap();
        assert_eq!(zero_budget.remaining(), 0);
        assert_prefix(&zero_prefix, &prepared, faces, &zero_rational());
        let zero_complete = match zero_prefix.finish() {
            MomentumSquares3Outcome::Complete(complete) => complete,
            MomentumSquares3Outcome::Pending(_) => {
                panic!("zero rows still count as accepted faces")
            }
        };
        assert_complete(&zero_complete, &prepared, &zero_rational());
    }

    let op = operator(SHAPE, LENGTHS, VISCOSITY);
    let cells = op.grid().cells();
    let mut state = op
        .state(source_values(3 * cells), vec![0.0; cells], 1.0)
        .unwrap();
    let mut preparation_allowance = budget();
    let prepared = prepare_state(
        &op,
        &mut state,
        force_values(3 * cells),
        TIMESTEP,
        &mut preparation_allowance,
    );
    let faces = op.grid().face_count();
    let expected = exact_sum(&prepared, faces);
    let baseline = {
        let one_at_a_time = complete_by_schedule(&prepared, &vec![1; faces]);
        assert_complete(&one_at_a_time, &prepared, &expected);
        one_at_a_time.numerator().clone()
    };

    for chunks in [
        vec![0, 2, 1, 5, 0, 17, 3, usize::MAX, 4],
        vec![usize::MAX],
        vec![0, 0, 0, 11, 9, 1],
        vec![7; faces.div_ceil(7)],
    ] {
        let complete = complete_by_schedule(&prepared, &chunks);
        assert_complete(&complete, &prepared, &expected);
        assert_eq!(complete.numerator(), &baseline);
    }
}

#[test]
fn short_budget_retains_prefix_and_finish_resumes_with_fresh_budget() {
    let op = operator(SHAPE, LENGTHS, VISCOSITY);
    let cells = op.grid().cells();
    let mut state = op
        .state(source_values(3 * cells), vec![0.0; cells], 1.0)
        .unwrap();
    let mut preparation_allowance = budget();
    let prepared = prepare_state(
        &op,
        &mut state,
        force_values(3 * cells),
        TIMESTEP,
        &mut preparation_allowance,
    );
    let before = prepared_image(&prepared);
    let faces = op.grid().face_count();
    let full_expected = exact_sum(&prepared, faces);
    let mut prefix = prepared.momentum_squares().unwrap();
    let mut short = Stokes3Budget::new(7);
    assert!(matches!(
        prefix.advance(11, &mut short),
        Err(MomentumSquares3Error::Budget {
            face: 7,
            source: Stokes3Error::Work
        })
    ));
    assert_eq!(short.remaining(), 0);
    assert_prefix(&prefix, &prepared, 7, &exact_sum(&prepared, 7));

    let mut fresh = Stokes3Budget::new(5);
    prefix.advance(5, &mut fresh).unwrap();
    assert_eq!(fresh.remaining(), 0);
    assert_prefix(&prefix, &prepared, 12, &exact_sum(&prepared, 12));

    let mut prefix = match prefix.finish() {
        MomentumSquares3Outcome::Pending(prefix) => prefix,
        MomentumSquares3Outcome::Complete(_) => panic!("only twelve faces were advanced"),
    };
    assert_prefix(&prefix, &prepared, 12, &exact_sum(&prepared, 12));
    let mut resumed = Stokes3Budget::new((faces - 12) as u64);
    prefix.advance(usize::MAX, &mut resumed).unwrap();
    assert_eq!(resumed.remaining(), 0);
    let complete = match prefix.finish() {
        MomentumSquares3Outcome::Complete(complete) => complete,
        MomentumSquares3Outcome::Pending(_) => panic!("fresh budget completed the remaining faces"),
    };
    assert_complete(&complete, &prepared, &full_expected);

    assert_eq!(prepared_image(&prepared), before);
}

#[test]
fn cancellation_precedes_work_but_zero_quota_and_completed_calls_are_noops() {
    let op = operator(SHAPE, LENGTHS, VISCOSITY);
    let cells = op.grid().cells();
    let mut state = op
        .state(source_values(3 * cells), vec![0.0; cells], 1.0)
        .unwrap();
    let mut preparation_allowance = budget();
    let prepared = prepare_state(
        &op,
        &mut state,
        force_values(3 * cells),
        TIMESTEP,
        &mut preparation_allowance,
    );
    let faces = op.grid().face_count();
    let mut prefix = prepared.momentum_squares().unwrap();
    let cancelled = Stokes3Cancellation::default();
    cancelled.cancel();
    let mut no_credit = Stokes3Budget::with_cancellation(0, cancelled.clone());
    assert!(matches!(
        prefix.advance(1, &mut no_credit),
        Err(MomentumSquares3Error::Budget {
            face: 0,
            source: Stokes3Error::Cancelled
        })
    ));
    assert_eq!(no_credit.remaining(), 0);
    assert_prefix(&prefix, &prepared, 0, &zero_rational());

    let mut zero_quota = Stokes3Budget::with_cancellation(9, cancelled.clone());
    prefix.advance(0, &mut zero_quota).unwrap();
    assert_eq!(zero_quota.remaining(), 9);
    assert_prefix(&prefix, &prepared, 0, &zero_rational());

    let mut full_allowance = Stokes3Budget::new(faces as u64);
    prefix.advance(usize::MAX, &mut full_allowance).unwrap();
    assert_eq!(full_allowance.remaining(), 0);
    assert_prefix(&prefix, &prepared, faces, &exact_sum(&prepared, faces));
    let mut after_complete = Stokes3Budget::with_cancellation(0, cancelled);
    prefix.advance(usize::MAX, &mut after_complete).unwrap();
    assert_eq!(after_complete.remaining(), 0);
    let complete = match prefix.finish() {
        MomentumSquares3Outcome::Complete(complete) => complete,
        MomentumSquares3Outcome::Pending(_) => panic!("all faces were advanced"),
    };
    assert_complete(&complete, &prepared, &exact_sum(&prepared, faces));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(8))]

    #[test]
    fn bounded_finite_chunk_schedules_match_independent_exact_total(
        chunks in prop::collection::vec(0_usize..8, 0..12)
    ) {
        let shape = [3, 3, 3];
        let op = operator(shape, [1.25, 2.5, 4.5], 0.2);
        let cells = op.grid().cells();
        let mut state = op.state(source_values(3 * cells), vec![0.0; cells], 1.0).unwrap();
        let mut preparation_allowance = budget();
        let prepared = prepare_state(
            &op,
            &mut state,
            force_values(3 * cells),
            0.125,
            &mut preparation_allowance,
        );
        let faces = op.grid().face_count();
        let expected = exact_sum(&prepared, faces);
        let complete = complete_by_schedule(&prepared, &chunks);
        assert_complete(&complete, &prepared, &expected);
    }
}

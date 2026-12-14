//! Six fixed translated queries; signed absolute reference boxes and one ball.
use super::{AXES, DT, Decision, History, Paired, STEPS, Work, oracle, patch, reference};
use navier::cartesian::{Axis3, PatchOrientation3, PeriodicPatch3, RationalTurn3};
use num_rational::BigRational as R;
use oracle::r;

#[path = "translated_fixture.rs"]
mod fixture;

// Normalized global XYZ offsets, fixed before either history is observed.
const OFFSETS: [[[i64; 2]; 3]; 6] = [
    [[0, 1], [0, 1], [0, 1]],
    [[1, 4], [0, 1], [0, 1]],
    [[0, 1], [1, 4], [0, 1]],
    [[0, 1], [0, 1], [1, 4]],
    [[1, 8], [3, 8], [5, 8]],
    [[-1, 8], [1, 8], [-1, 8]],
];

fn shifted(base: RationalTurn3, [n, d]: [i64; 2]) -> RationalTurn3 {
    assert!(d > 0);
    let denominator = i64::from(base.denominator()).checked_mul(d).unwrap();
    let numerator = i64::from(base.numerator())
        .checked_mul(d)
        .unwrap()
        .checked_add(n.checked_mul(i64::from(base.denominator())).unwrap())
        .unwrap()
        .rem_euclid(denominator);
    RationalTurn3::new(
        u32::try_from(numerator).unwrap(),
        u32::try_from(denominator).unwrap(),
    )
    .unwrap()
}

fn query(axis: Axis3, delta: [[i64; 2]; 3]) -> PeriodicPatch3 {
    let base = patch(axis);
    let a = axis.index();
    let starts = base.starts();
    PeriodicPatch3::new(
        axis,
        PatchOrientation3::Positive,
        shifted(base.plane(), delta[a]),
        [
            shifted(starts[0], delta[(a + 1) % 3]),
            shifted(starts[1], delta[(a + 2) % 3]),
        ],
        base.spans(),
    )
}

struct Target {
    finite: [(R, R); 3],
    ball: R,
}

// Selection is by the actual complete physical query AND exact frame schedule.
// A translated patch can never silently select the original patch's boxes.
fn select(time: f64, step: u64, actual: PeriodicPatch3) -> Option<Target> {
    let age = [reference::Age::Comparison, reference::Age::HeldOut]
        .into_iter()
        .find(|age| age.time().to_bits() == time.to_bits() && age.step() == step)?;
    let axis = actual.axis();
    let offset = OFFSETS
        .into_iter()
        .position(|delta| query(axis, delta) == actual)?;
    let bins = fixture::FINITE_BINS[age.index() * 18 + offset * 3 + axis.index()];
    Some(Target {
        finite: std::array::from_fn(|component| {
            (
                r(bins[2 * component], fixture::FINITE_SCALE),
                r(bins[2 * component + 1], fixture::FINITE_SCALE),
            )
        }),
        ball: r(
            fixture::BALL_AT_1E18[age.index()][axis.index()],
            1_000_000_000_000_000_000,
        ),
    })
}

fn target(pair: &Paired<'_, '_, '_>) -> Target {
    let frame = pair.fine.actual.frame();
    assert_eq!(frame.step(), pair.age.step());
    assert_eq!(frame.time().to_bits(), pair.age.time().to_bits());
    select(frame.time(), frame.step(), pair.fine.actual.patch()).unwrap()
}

#[test]
fn global_translation_and_seam_coordinates() {
    let as_pair = |turn: RationalTurn3| [turn.numerator(), turn.denominator()];
    for axis in AXES {
        assert_eq!(query(axis, OFFSETS[0]), patch(axis));
        let expected = [
            [[19, 40], [11, 40], [101, 200]],
            [[29, 40], [21, 40], [1, 200]],
            [[39, 40], [1, 40], [51, 200]],
        ][axis.index()];
        let actual = query(axis, OFFSETS[4]);
        assert_eq!(as_pair(actual.plane()), expected[0]);
        assert_eq!(actual.starts().map(as_pair), [expected[1], expected[2]]);
        assert_eq!(actual.spans(), patch(axis).spans());
        assert_eq!(
            query(axis, OFFSETS[5]),
            query(axis, [[7, 8], [1, 8], [7, 8]])
        );
        assert_eq!(query(axis, [[1, 1]; 3]), patch(axis));
    }
}

#[test]
fn translated_reference_requires_complete_patch_and_exact_schedule() {
    for age in [reference::Age::Comparison, reference::Age::HeldOut] {
        for axis in AXES {
            for delta in OFFSETS {
                let actual = query(axis, delta);
                assert!(select(age.time(), age.step(), actual).is_some());
                assert!(select(age.time().next_up(), age.step(), actual).is_none());
                assert!(select(age.time(), age.step() + 1, actual).is_none());
                let reversed = PeriodicPatch3::new(
                    axis,
                    PatchOrientation3::Negative,
                    actual.plane(),
                    actual.starts(),
                    actual.spans(),
                );
                assert!(select(age.time(), age.step(), reversed).is_none());
            }
            assert!(
                select(
                    age.time(),
                    age.step(),
                    query(axis, [[1, 3], [0, 1], [0, 1]])
                )
                .is_none()
            );
            let original = patch(axis);
            let changed = PeriodicPatch3::new(
                axis,
                original.orientation(),
                original.plane(),
                original.starts(),
                [navier::cartesian::TurnSpan3::full(), original.spans()[1]],
            );
            assert!(select(age.time(), age.step(), changed).is_none());
            let base = select(age.time(), age.step(), patch(axis)).unwrap();
            let translated = select(age.time(), age.step(), query(axis, OFFSETS[4])).unwrap();
            assert_ne!(base.finite, translated.finite);
        }
    }
}

#[test]
fn paired_record_refuses_mismatched_translated_query_and_initial_age() {
    let co = super::operator([9, 10, 11], oracle::LENGTHS, 0.05);
    let fi = super::operator([18, 20, 22], oracle::LENGTHS, 0.05);
    let coarse = History::new(&co);
    let fine = History::new(&fi);
    let mut work = Work::new();
    let expected = query(Axis3::X, OFFSETS[1]);
    let c = coarse.sample_query(expected, &mut work);
    let wrong = fine.sample_query(query(Axis3::X, OFFSETS[2]), &mut work);
    assert!(matches!(
        Paired::for_query(&c, &wrong, expected, &mut work),
        Err(super::PairError::Query)
    ));
    let f = fine.sample_query(expected, &mut work);
    assert!(matches!(
        Paired::for_query(&c, &f, expected, &mut work),
        Err(super::PairError::Schedule)
    ));
    assert_eq!(work.scalar_operations, 0);
}

#[test]
#[ignore = "explicit release: six translated patches, two nonlinear histories, two ages"]
fn six_translations_meet_at_both_ages() {
    let co = super::operator([9, 10, 11], oracle::LENGTHS, 0.05);
    let fi = super::operator([18, 20, 22], oracle::LENGTHS, 0.05);
    let mut coarse = History::new(&co);
    let mut fine = History::new(&fi);
    let mut history_work = Work::new();
    let clock = std::time::Instant::now();
    let mut observations = 0;
    let mut observation_operations = 0;
    let mut scalar_operations = 0;
    let mut observation_seconds = 0.0;
    for step in 1..=STEPS {
        coarse.advance(&mut history_work);
        fine.advance(&mut history_work);
        if step == 8 || step == 12 {
            let start = std::time::Instant::now();
            for delta in OFFSETS {
                // Each fixed three-axis query group owns its existing bounded
                // native/scalar work account; the RN guard remains unchanged.
                let mut work = Work::new();
                for axis in AXES {
                    let expected = query(axis, delta);
                    let c = coarse.sample_query(expected, &mut work);
                    let f = fine.sample_query(expected, &mut work);
                    let pair = Paired::for_query(&c, &f, expected, &mut work).unwrap();
                    let reference = target(&pair);
                    assert_eq!(
                        reference::decision_for(pair.centers, &reference.finite, &reference.ball),
                        Decision::Meets,
                        "step={step} axis={axis:?} delta={delta:?}",
                    );
                    observations += 1;
                }
                assert_eq!(work.scalar_operations, 27);
                scalar_operations += work.scalar_operations;
                observation_operations += 100_000_000 - work.native.remaining();
            }
            observation_seconds += start.elapsed().as_secs_f64();
            eprintln!(
                "STOKES3_TRANSLATED step={step} age={} observations={observations} meets={observations} seconds={:.6} solves={:.6} observations_seconds={observation_seconds:.6} solve_operations={} observation_operations={observation_operations} scalar_operations={scalar_operations}",
                step as f64 * DT,
                clock.elapsed().as_secs_f64(),
                coarse.solve_seconds + fine.solve_seconds,
                coarse.solve_operations + fine.solve_operations,
            );
        }
    }
    assert_eq!(observations, 36);
    assert_eq!(scalar_operations, 324);
}

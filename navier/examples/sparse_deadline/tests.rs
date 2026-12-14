use proptest::prelude::*;

use super::*;
use model::{AdmissionError, DeadlineError, OutsideCube, SCALE};

#[test]
fn deadline_and_actual_firings_are_distinct() {
    main();
}

#[test]
fn each_pair_of_queries_can_miss_all_its_guards() {
    let schedule = Schedule::admit(&SAMPLES).unwrap();
    let all = witness();
    for ([i, j], point) in [([0, 1], [-1, -1]), ([0, 2], [-1, 8]), ([1, 2], [8, -1])] {
        assert!(matches!(
            schedule.certify_deadline(Tick(3), &[all[i], all[j]]),
            Err(DeadlineError::Inconclusive { .. })
        ));
        let subset = [SAMPLES[i], SAMPLES[j]];
        let mut episode = Episode::new(Schedule::admit(&subset).unwrap(), point).unwrap();
        for sample in subset {
            assert!(matches!(
                episode.observe(sample.at).unwrap(),
                Observation::Absent(at) if at == sample.at
            ));
        }
        assert!(matches!(
            episode.observe(Tick(3)),
            Err(SampleError::Complete)
        ));
    }
}

#[test]
fn one_sided_radii_can_use_up_the_margin_without_disproving_the_deadline() {
    let schedule = Schedule::admit(&SAMPLES).unwrap();
    let mut terms = witness().map(|term| Term { radius: 1, ..term });
    let certified = schedule.certify_deadline(Tick(3), &terms).unwrap();
    assert_eq!(certified.margin(), (0, 24));

    terms[0].radius = 2;
    assert_eq!(
        schedule.certify_deadline(Tick(3), &terms).unwrap_err(),
        DeadlineError::Inconclusive {
            numerator: -1,
            denominator: 24
        }
    );
    let mut episode = Episode::new(schedule, [-1, 1]).unwrap();
    assert!(matches!(
        episode.observe(Tick(1)),
        Ok(Observation::Absent(Tick(1)))
    ));
    let Observation::Ready(first) = episode.observe(Tick(2)).unwrap() else {
        panic!("the witness failure does not prevent the actual hit");
    };
    assert_eq!(first.commit(), Tick(2));
}

#[test]
fn a_foreign_row_or_unpaid_coefficient_error_cannot_supply_the_deadline() {
    let mut weaker = SAMPLES;
    weaker[2].row.offset = -3;
    let schedule = Schedule::admit(&weaker).unwrap();
    let mut terms = witness();
    assert_eq!(
        schedule.certify_deadline(Tick(3), &terms).unwrap_err(),
        DeadlineError::UnsoundRow(Tick(3))
    );
    terms[2].radius = 6;
    assert_eq!(
        schedule.certify_deadline(Tick(3), &terms).unwrap_err(),
        DeadlineError::Inconclusive {
            numerator: -3,
            denominator: 24
        }
    );
    let mut misses = Episode::new(schedule, [-1, -1]).unwrap();
    for sample in weaker {
        assert!(matches!(
            misses.observe(sample.at).unwrap(),
            Observation::Absent(at) if at == sample.at
        ));
    }

    let original = Schedule::admit(&SAMPLES).unwrap();
    let mut terms = witness();
    terms[0].estimate.coefficients = [9, -1];
    terms[0].radius = 1;
    assert_eq!(
        original.certify_deadline(Tick(3), &terms).unwrap_err(),
        DeadlineError::UnsoundRow(Tick(1))
    );
}

#[test]
fn a_dropped_inclusive_authorization_stays_pending_on_its_owner() {
    let schedule = Schedule::admit(&SAMPLES).unwrap();
    let mut episode = Episode::new(schedule, [0, 8]).unwrap();

    {
        let Observation::Ready(_pending) = episode.observe(Tick(1)).unwrap() else {
            panic!("zero is an inclusive hit");
        };
    }
    assert!(matches!(
        episode.observe(Tick(2)),
        Err(SampleError::OutOfOrder {
            expected: Tick(1),
            at: Tick(2)
        })
    ));
    let Observation::Ready(first) = episode.observe(Tick(1)).unwrap() else {
        panic!("the owner still awaits its first firing");
    };
    assert_eq!(first.commit(), Tick(1));
    assert!(matches!(
        episode.observe(Tick(2)),
        Err(SampleError::AlreadyFired(Tick(1)))
    ));
}

#[test]
fn validates_chronology_cube_and_bounded_support() {
    let schedule = Schedule::admit(&SAMPLES).unwrap();
    let [a, b, c] = witness();
    for (terms, through, error) in [
        (&[][..], Tick(3), DeadlineError::Support { actual: 0 }),
        (
            &[a, b, c, c][..],
            Tick(3),
            DeadlineError::Support { actual: 4 },
        ),
        (
            &[a, a][..],
            Tick(3),
            DeadlineError::TermOrder {
                previous: Tick(1),
                at: Tick(1),
            },
        ),
        (
            &[a, b, c][..],
            Tick(2),
            DeadlineError::AfterDeadline(Tick(3)),
        ),
        (
            &[Term { at: Tick(4), ..c }][..],
            Tick(4),
            DeadlineError::UnknownSample(Tick(4)),
        ),
    ] {
        assert_eq!(
            schedule.certify_deadline(through, terms).unwrap_err(),
            error
        );
    }

    assert_eq!(
        Schedule::admit(&[]).unwrap_err(),
        AdmissionError::SampleCount { actual: 0 }
    );
    assert_eq!(
        Schedule::admit(&[SAMPLES[0]; 17]).unwrap_err(),
        AdmissionError::SampleCount { actual: 17 }
    );
    assert_eq!(
        Schedule::admit(&[SAMPLES[1], SAMPLES[0]]).unwrap_err(),
        AdmissionError::SampleOrder {
            previous: Tick(2),
            at: Tick(1)
        }
    );
    assert_eq!(
        Episode::new(schedule, [0, i32::MIN]).unwrap_err(),
        OutsideCube {
            coordinate: 1,
            numerator: i32::MIN
        }
    );
}

#[test]
fn widened_arithmetic_handles_maximum_weights_and_signed_coefficients() {
    let coefficients = [[i32::MIN, i32::MAX], [i32::MAX, i32::MIN], [1, 1]];
    let samples: [Sample; 3] = std::array::from_fn(|i| Sample {
        at: Tick(i as u16),
        row: Row {
            coefficients: coefficients[i],
            offset: i32::MAX,
        },
    });
    let terms = samples.map(|sample| Term {
        at: sample.at,
        weight: NonZeroU32::MAX,
        estimate: sample.row,
        radius: 0,
    });
    let margin = Schedule::admit(&samples)
        .unwrap()
        .certify_deadline(Tick(2), &terms)
        .unwrap()
        .margin();
    let weight = 3 * u64::from(u32::MAX);
    assert_eq!(
        margin,
        (
            u128::from(weight) * i32::MAX as u128,
            weight * u64::from(SCALE)
        )
    );
}

#[test]
fn a_true_inclusive_deadline_can_outgrow_the_weight_word() {
    const M: u32 = 65_537;
    let coefficients = [[M as i32, 0], [0, M as i32 - 1], [-1, -1]];
    let samples: [Sample; 3] = std::array::from_fn(|i| Sample {
        at: Tick(i as u16),
        row: Row {
            coefficients: coefficients[i],
            offset: 0,
        },
    });
    let schedule = Schedule::admit(&samples).unwrap();
    for x in -8..=8 {
        for y in -8..=8 {
            let mut episode = Episode::new(schedule, [x, y]).unwrap();
            let mut first = None;
            for sample in samples {
                if let Observation::Ready(prepared) = episode.observe(sample.at).unwrap() {
                    first = Some(prepared.commit());
                    break;
                }
            }
            assert!(first.is_some());
        }
    }

    // A nonnegative lower model requires the true weighted row to cancel.
    // Its third weight must be a common multiple of the coprime M and M - 1.
    let third = u64::from(M) * u64::from(M - 1);
    assert!(third > u64::from(u32::MAX));
    let weights = [M - 1, M, u32::MAX];
    let terms: [Term; 3] = std::array::from_fn(|i| Term {
        at: samples[i].at,
        weight: NonZeroU32::new(weights[i]).unwrap(),
        estimate: samples[i].row,
        radius: 0,
    });
    assert_eq!(
        schedule.certify_deadline(Tick(2), &terms).unwrap_err(),
        DeadlineError::Inconclusive {
            numerator: -131_074,
            denominator: weights.into_iter().map(u64::from).sum::<u64>() * u64::from(SCALE)
        }
    );
}

proptest! {
    #[test]
    fn weighted_lower_bound_agrees_with_all_four_cube_corners(
        rows in prop::array::uniform3((any::<i32>(), any::<i32>(), any::<i32>())),
        weights in prop::array::uniform3(1..=u32::MAX),
        radii in prop::array::uniform3(any::<u32>()),
    ) {
        let samples: [Sample; 3] = std::array::from_fn(|i| {
            let (a, b, c) = rows[i];
            Sample { at: Tick(i as u16), row: Row { coefficients: [a, b], offset: c } }
        });
        let terms: [Term; 3] = std::array::from_fn(|i| Term {
            at: samples[i].at,
            weight: NonZeroU32::new(weights[i]).unwrap(),
            estimate: samples[i].row,
            radius: radii[i],
        });
        let mut minimum = i128::MAX;
        for [x, y] in [[-1_i128, -1_i128], [-1, 1], [1, -1], [1, 1]] {
            let mut sum = 0_i128;
            for (i, (a, b, c)) in rows.into_iter().enumerate() {
                let score = x * i128::from(a) + y * i128::from(b) + i128::from(c);
                sum += i128::from(weights[i]) * (score - i128::from(radii[i]));
            }
            minimum = minimum.min(sum);
        }
        let denominator = weights.into_iter().map(u64::from).sum::<u64>() * u64::from(SCALE);
        let checked = Schedule::admit(&samples).unwrap().certify_deadline(Tick(2), &terms);
        if minimum >= 0 {
            prop_assert_eq!(checked.unwrap().margin(), (minimum as u128, denominator));
        } else {
            prop_assert_eq!(
                checked.unwrap_err(),
                DeadlineError::Inconclusive { numerator: minimum, denominator }
            );
        }
    }
}

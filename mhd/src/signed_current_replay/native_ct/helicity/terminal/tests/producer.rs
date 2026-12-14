use std::num::{NonZeroU16, NonZeroU32};

use super::super::stream::{
    Cutoff, Error as StreamError, PathBounds, StreamSum,
    producer::{Error, PathEvidence, Producer, RateEvidence},
};
use super::{Query, Side, SignedInterval, Subject, TimeWindow, Verdict, grid, window};

fn cutoff(numerator: u32, denominator: u32) -> Cutoff {
    Cutoff {
        numerator: NonZeroU32::new(numerator).unwrap(),
        denominator: NonZeroU32::new(denominator).unwrap(),
    }
}

fn query(tolerance: u64) -> Query {
    Query {
        subject: Subject {
            window: window(19, [0, 1], 4),
            trajectories: [21, 34],
            fine_grid: grid([2, 2, 4], 1),
            coarse_grid: grid([1, 1, 2], 2),
            fine_guide: [0, 0, 1],
            cochain_scale: NonZeroU16::MIN,
        },
        tolerance,
    }
}

fn paths(query: Query, cutoff: Cutoff, caps: [u32; 3], scale: u32) -> [PathEvidence; 2] {
    let [bilinear_norm, fluctuation_norm, integrated_current_sq] = caps;
    [Side::Fine, Side::Coarse].map(|side| PathEvidence {
        subject: query.subject,
        side,
        cutoff,
        bilinear_norm,
        fluctuation_norm,
        integrated_current_sq,
        scale: NonZeroU32::new(scale).unwrap(),
    })
}

fn rate(path: PathEvidence, window: TimeWindow, [lower, upper]: [i64; 2]) -> RateEvidence {
    RateEvidence {
        subject: path.subject,
        side: path.side,
        cutoff: path.cutoff,
        window,
        lower,
        upper,
    }
}

#[test]
fn exact_hall_trajectories_certify_opposite_signed_disjoint_intervals() {
    // HallStreamingProducerControl supplies the envelopes for the two exact
    // fine paths and the stationary coarse path. The full native band is
    // retained and both sides carry a conservative positive tail radius.
    let band = cutoff(32_768, 1);
    for (fine_id, first, second, center, lower, upper, near, far) in [
        (21, [123, 128], [108, 128], 29, 14, 44, 14, 44),
        (55, [-128, -123], [-128, -108], -31, -46, -16, 16, 46),
    ] {
        for (tolerance, verdict) in [
            (near - 1, Verdict::Disjoint),
            (near, Verdict::Unresolved),
            (far - 1, Verdict::Unresolved),
            (far, Verdict::Contained),
        ] {
            let mut query = query(tolerance);
            query.subject.trajectories[0] = fine_id;
            assert_eq!(query.helicity_denominator(), 8);

            let caps = paths(query, band, [128, 16, 128], 1);
            let [fine, coarse] = caps;
            let mut producer = Producer::new(query, caps).unwrap();
            producer
                .push(rate(fine, window(19, [0, 1], 8), first))
                .unwrap();

            // Coarse coverage is independent. Use equivalent subject and
            // cutoff representations for its rate record.
            let coarse = PathEvidence {
                subject: Subject {
                    window: window(19, [0, 3], 12),
                    ..coarse.subject
                },
                cutoff: cutoff(65_536, 2),
                ..coarse
            };
            producer
                .push(rate(coarse, window(19, [0, 2], 8), [0, 0]))
                .unwrap();
            producer
                .push(rate(fine, window(19, [2, 4], 16), second))
                .unwrap();

            let ledger = producer.finish().unwrap();
            assert_eq!(ledger.query, query);
            assert_eq!(
                ledger.paths,
                [PathBounds {
                    cutoff: band,
                    omitted_modes: 6, // The squared allowance in word units is 32.
                }; 2],
            );
            assert_eq!(
                ledger.sums,
                [
                    StreamSum {
                        center,
                        quadrature: 3
                    },
                    StreamSum::default()
                ],
            );
            assert_eq!(
                ledger.interval,
                SignedInterval {
                    center,
                    lower,
                    upper,
                    verdict
                }
            );
        }
    }
}

#[test]
fn omitted_mode_changes_the_exact_integral_in_a_two_mode_control() {
    // This synthetic rate and cap control uses z=(1,1) with squared norm
    // as the rate, projection (x,y)->(x,0), and current (x,y)->(0,2*y).
    // The cutoff 5/3 discards the second mode. The coarse model is zero.
    // The retained rate is 1, its integral is 1/4, the full integral is 1/2,
    // and the physical omitted-mode allowance is 9/10.
    let band = cutoff(5, 3);
    for (scale, tolerance, rate_word, radius, [center, lower, upper], true_exchange) in [
        (1, 6, 8_u8, 8, [2, -6, 10], 4),
        (3, 54, 72, 65, [18, -47, 83], 36),
    ] {
        let mut query = query(tolerance);
        query.subject.trajectories = [101, 102];
        query.subject.cochain_scale = NonZeroU16::new(scale).unwrap();
        query.subject.fine_guide[2] = i16::try_from(scale).unwrap();
        let [fine, _] = paths(query, band, [2, 3, 2], 2);
        let [_, coarse] = paths(query, band, [0, 0, 0], 1);
        let mut producer = Producer::new(query, [fine, coarse]).unwrap();
        producer
            .push(rate(fine, query.subject.window, [i64::from(rate_word); 2]))
            .unwrap();
        producer
            .push(rate(coarse, query.subject.window, [0, 0]))
            .unwrap();

        let ledger = producer.finish().unwrap();
        assert_eq!(ledger.query.helicity_denominator(), u64::from(rate_word));
        assert_eq!(ledger.paths.map(|path| path.omitted_modes), [radius, 0]);
        assert_eq!(
            ledger.sums[0],
            StreamSum {
                center,
                quadrature: 0
            }
        );
        assert_eq!(
            ledger.interval,
            SignedInterval {
                center,
                lower,
                upper,
                verdict: Verdict::Unresolved
            },
        );
        assert!(true_exchange > ledger.sums[0].center);
        assert!((ledger.interval.lower..=ledger.interval.upper).contains(&true_exchange));
    }
}

#[test]
fn producer_rejects_reversed_envelope_and_mismatched_metadata() {
    let query = query(1);
    let caps = paths(query, cutoff(1, 1), [0, 0, 0], 1);
    let [fine, coarse] = caps;
    assert_eq!(
        Producer::new(query, [coarse, fine]).err(),
        Some(Error::PathEvidence(Side::Fine)),
    );
    let wrong_subject = Subject {
        trajectories: [21, 89],
        ..query.subject
    };
    assert_eq!(
        Producer::new(
            query,
            [
                fine,
                PathEvidence {
                    subject: wrong_subject,
                    ..coarse
                }
            ]
        )
        .err(),
        Some(Error::PathEvidence(Side::Coarse)),
    );

    let valid = rate(fine, query.subject.window, [0, 0]);
    let mut producer = Producer::new(query, caps).unwrap();
    assert_eq!(
        producer.push(RateEvidence { lower: 1, ..valid }),
        Err(Error::RateOrder(Side::Fine)),
    );
    for wrong in [
        RateEvidence {
            subject: wrong_subject,
            ..valid
        },
        RateEvidence {
            cutoff: cutoff(2, 1),
            ..valid
        },
    ] {
        assert_eq!(
            producer.push(wrong),
            Err(Error::Stream(StreamError::UncertifiedSlab(Side::Fine))),
        );
    }
    assert_eq!(
        producer.push(RateEvidence {
            window: window(20, [0, 1], 4),
            ..valid
        }),
        Err(Error::Stream(StreamError::Clock(Side::Fine))),
    );
    producer.push(valid).unwrap();
    producer
        .push(rate(coarse, query.subject.window, [0, 0]))
        .unwrap();
    assert_eq!(
        producer.finish().unwrap().interval.verdict,
        Verdict::Contained
    );
}

#[test]
fn producer_keeps_coverage_cursors_after_rejected_slabs() {
    let query = query(0);
    let caps = paths(query, cutoff(1, 1), [0, 0, 0], 1);
    let [fine, coarse] = caps;
    let mut producer = Producer::new(query, caps).unwrap();
    let first = rate(fine, window(19, [0, 1], 8), [0, 0]);
    let second = rate(fine, window(19, [1, 2], 8), [0, 0]);
    assert_eq!(
        producer.finish(),
        Err(Error::Stream(StreamError::Incomplete(Side::Fine)))
    );
    assert_eq!(
        producer.push(second),
        Err(Error::Stream(StreamError::Gap(Side::Fine)))
    );
    producer.push(first).unwrap();
    assert_eq!(
        producer.push(first),
        Err(Error::Stream(StreamError::Overlap(Side::Fine)))
    );
    assert_eq!(
        producer.push(rate(fine, window(19, [1, 3], 8), [0, 0])),
        Err(Error::Stream(StreamError::PastEnd(Side::Fine))),
    );
    producer.push(second).unwrap();
    assert_eq!(
        producer.finish(),
        Err(Error::Stream(StreamError::Incomplete(Side::Coarse)))
    );
    producer
        .push(rate(coarse, query.subject.window, [0, 0]))
        .unwrap();
    assert_eq!(producer.finish().unwrap().sums, [StreamSum::default(); 2]);
}

#[test]
fn producer_reports_tail_slab_and_interval_overflow_at_their_boundaries() {
    let mut query = query(0);
    query.subject.window = window(19, [i64::MIN, i64::MAX], 1);
    let caps = paths(query, cutoff(1, 1), [0, 0, 0], 1);
    let [fine, coarse] = caps;
    let [_, large_tail] = paths(query, cutoff(1, u32::MAX), [u32::MAX; 3], 1);
    assert_eq!(
        Producer::new(query, [fine, large_tail]).err(),
        Some(Error::TailLimit(Side::Coarse)),
    );
    let mut producer = Producer::new(query, caps).unwrap();
    let full_window = query.subject.window;
    assert_eq!(
        producer.push(rate(fine, full_window, [i64::MIN, i64::MAX])),
        Err(Error::SlabLimit(Side::Fine)),
    );
    producer
        .push(rate(fine, full_window, [i64::MAX; 2]))
        .unwrap();
    assert_eq!(
        producer.push(rate(coarse, full_window, [-2, -1])),
        Err(Error::Stream(StreamError::IntervalLimit)),
    );
    assert_eq!(
        producer.finish(),
        Err(Error::Stream(StreamError::Incomplete(Side::Coarse)))
    );
    // Both coarse envelopes can cover the same immutable rate of -1.
    producer.push(rate(coarse, full_window, [-1, -1])).unwrap();
    let ledger = producer.finish().unwrap();
    assert_eq!(
        ledger.interval.center,
        (i128::from(i64::MAX) + 1) * i128::from(u64::MAX)
    );
    assert_eq!(ledger.interval.verdict, Verdict::Disjoint);
}

#[test]
fn equivalent_cutoffs_durations_and_cap_scales_give_the_same_tail_radius() {
    let cap = 1_u32 << 23;
    let caps = [cap, cap, 1];
    let unit = cutoff(1, 1);
    // Each encoding has D=8, K=1, duration=1, L=F=2^23 and B=1.
    // Its squared allowance is 2^100 and its radius is exactly 2^50.
    for (band, ticks_per_unit, cap_words, scale) in [
        (unit, 1, caps, 1),
        (cutoff(16_384, 16_384), 1, caps, 1),
        (unit, 1 << 28, caps, 1),
        (unit, 1, caps.map(|word| word * 256), 256),
    ] {
        let mut query = query(0);
        let span = window(19, [0, i64::from(ticks_per_unit)], ticks_per_unit);
        query.subject.window = span;
        let evidence = paths(query, band, cap_words, scale);
        let mut producer = Producer::new(query, evidence).unwrap();
        for path in evidence {
            producer.push(rate(path, span, [0, 0])).unwrap();
        }
        for path in producer.finish().unwrap().paths {
            assert_eq!(path.omitted_modes, 1 << 50);
            assert_eq!(path.cutoff.numerator, band.numerator);
            assert_eq!(path.cutoff.denominator, band.denominator);
        }
    }
}

#[test]
fn tail_limit_reports_intermediate_overflow_for_a_small_radius() {
    let mut query = query(0);
    query.subject.window = window(19, [0, 1], 1);
    let band = cutoff(1, 1);
    let [fine, _] = paths(query, band, [1; 3], 100_000_000);
    let [_, coarse] = paths(query, band, [0; 3], 1);
    // The squared bound is 256 / 10^40. Its radius is one word, but its
    // denominator exceeds u128.
    let error = Producer::new(query, [fine, coarse]).unwrap_err();
    assert_eq!(error, Error::TailLimit(Side::Fine));
    assert!(error.to_string().contains("intermediate"));
}

#[test]
fn ceiling_of_a_fitting_tail_square_must_fit_the_radius_word() {
    let mut query = query(0);
    let band = cutoff(1, 1);
    let cap = [1 << 28, 1, 1];
    query.subject.window = window(19, [i64::MIN, i64::MAX], 1);
    let [fine, _] = paths(query, band, cap, 1);
    let [_, coarse] = paths(query, band, [0, 0, 0], 1);
    // The threshold 2^64 * (2^64 - 1) fits in u128 and its ceiling root is 2^64.
    assert_eq!(
        Producer::new(query, [fine, coarse]).err(),
        Some(Error::TailLimit(Side::Fine)),
    );

    // One tick less makes the threshold (u64::MAX)^2 - 1.
    let shorter = window(19, [i64::MIN, i64::MAX - 1], 1);
    query.subject.window = shorter;
    let [fine, _] = paths(query, band, cap, 1);
    let [_, coarse] = paths(query, band, [0, 0, 0], 1);
    let mut producer = Producer::new(query, [fine, coarse]).unwrap();
    producer.push(rate(fine, shorter, [0, 0])).unwrap();
    producer.push(rate(coarse, shorter, [0, 0])).unwrap();
    assert_eq!(producer.finish().unwrap().paths[0].omitted_modes, u64::MAX);
}

#[test]
fn quadrature_accumulation_overflow_leaves_the_slab_available_for_retry() {
    let mut query = query(0);
    query.subject.window = window(19, [0, 4], 1);
    let caps = paths(query, cutoff(1, 1), [0, 0, 0], 1);
    let [fine, coarse] = caps;
    let mut producer = Producer::new(query, caps).unwrap();
    producer
        .push(rate(fine, window(19, [0, 2], 1), [i64::MIN, i64::MAX]))
        .unwrap();
    let remaining = window(19, [2, 4], 1);
    assert_eq!(
        producer.push(rate(fine, remaining, [0, 1])),
        Err(Error::Stream(StreamError::AccumulationLimit(Side::Fine))),
    );
    producer.push(rate(fine, remaining, [0, 0])).unwrap();
    producer
        .push(rate(coarse, query.subject.window, [0, 0]))
        .unwrap();
    let ledger = producer.finish().unwrap();
    assert_eq!(
        ledger.sums[0],
        StreamSum {
            center: -1,
            quadrature: u64::MAX
        }
    );
    assert_eq!(ledger.interval.verdict, Verdict::Unresolved);
}

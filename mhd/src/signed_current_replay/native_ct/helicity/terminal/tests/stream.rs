use std::num::{NonZeroU16, NonZeroU32};

use super::super::stream::{
    Certification, Cutoff, Error, PathBounds, Slab, SlabCertification, StreamSum, Verifier,
};
use super::{NativeError, Query, Side, SignedInterval, Subject, Verdict, grid, query, window};

fn cutoff(n: u32, d: u32) -> Cutoff {
    Cutoff {
        numerator: NonZeroU32::new(n).unwrap(),
        denominator: NonZeroU32::new(d).unwrap(),
    }
}

fn header(subject: Subject, omitted: [u64; 2]) -> Certification {
    Certification {
        subject,
        paths: [
            PathBounds {
                cutoff: cutoff(3, 2),
                omitted_modes: omitted[0],
            },
            PathBounds {
                cutoff: cutoff(5, 4),
                omitted_modes: omitted[1],
            },
        ],
    }
}

fn slab(ticks: [i64; 2], rate: u32, contribution: i128, quadrature: u64) -> Slab {
    Slab {
        window: window(9, ticks, rate),
        contribution,
        quadrature,
    }
}

fn record(header: &Certification, side: Side, slab: Slab) -> SlabCertification {
    let [fine, coarse] = header.paths;
    SlabCertification {
        subject: header.subject,
        side,
        cutoff: match side {
            Side::Fine => fine.cutoff,
            Side::Coarse => coarse.cutoff,
        },
        slab,
    }
}

fn append(
    stream: &mut Verifier,
    header: &Certification,
    side: Side,
    slab: Slab,
) -> Result<(), Error> {
    stream.push(side, &record(header, side, slab), slab)
}

#[test]
fn independent_partitions_add_signed_integrals_and_charge_each_radius_once() {
    for (sign, trajectories) in [(1_i128, [21, 34]), (-1, [55, 89])] {
        for (tolerance, verdict) in [
            (10, Verdict::Disjoint),
            (11, Verdict::Unresolved),
            (70, Verdict::Unresolved),
            (71, Verdict::Contained),
        ] {
            let base = query(tolerance);
            let query = Query {
                subject: Subject {
                    trajectories,
                    ..base.subject
                },
                ..base
            };
            let reference = header(
                Subject {
                    window: window(9, [9, 15], 6),
                    ..query.subject
                },
                [7, 8],
            );
            let [fine, coarse] = reference.paths;
            let paths = [
                PathBounds {
                    cutoff: cutoff(6, 4),
                    ..fine
                },
                PathBounds {
                    cutoff: cutoff(15, 12),
                    ..coarse
                },
            ];
            let mut stream = Verifier::new(query, &reference, paths).unwrap();
            for (side, ticks, rate, word, radius) in [
                (Side::Fine, [6, 7], 4, 13, 1),
                (Side::Coarse, [9, 12], 6, -23, 4),
                (Side::Coarse, [8, 10], 4, 5, 5),
                (Side::Fine, [14, 18], 8, -7, 2),
                (Side::Fine, [9, 10], 4, 17, 3),
            ] {
                let submitted = slab(ticks, rate, sign * word, radius);
                let certified = slab(ticks.map(|n| n * 3), rate * 3, sign * word, radius);
                stream
                    .push(side, &record(&reference, side, certified), submitted)
                    .unwrap();
            }
            let ledger = stream.finish().unwrap();
            assert_eq!(ledger.query, query);
            assert_eq!(ledger.query.helicity_denominator(), 128);
            assert_eq!(ledger.paths, paths);
            assert_eq!(
                ledger.sums,
                [
                    StreamSum {
                        center: sign * 23,
                        quadrature: 6
                    },
                    StreamSum {
                        center: sign * -18,
                        quadrature: 9
                    },
                ]
            );
            assert_eq!(
                ledger.interval,
                SignedInterval {
                    center: sign * 41,
                    lower: sign * 41 - 30,
                    upper: sign * 41 + 30,
                    verdict,
                }
            );
        }
    }
}

#[test]
fn full_window_and_slab_certificates_bind_the_physical_subject_and_ordered_paths() {
    let query = query(0);
    let subject = query.subject;
    let reference = header(subject, [1, 2]);
    let submitted = slab([3, 5], 2, 0, 0);
    let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
    let original = record(&reference, Side::Fine, submitted);
    for other in [
        Subject {
            window: window(9, [4, 6], 2),
            ..subject
        },
        Subject {
            trajectories: [34, 21],
            ..subject
        },
        Subject {
            trajectories: [22, 34],
            ..subject
        },
        Subject {
            trajectories: [21, 35],
            ..subject
        },
        Subject {
            fine_grid: grid([2, 2, 8], 1),
            ..subject
        },
        Subject {
            coarse_grid: grid([1, 1, 2], 2),
            ..subject
        },
        Subject {
            fine_guide: [0, 0, -7],
            ..subject
        },
        Subject {
            cochain_scale: NonZeroU16::MIN,
            ..subject
        },
    ] {
        let wrong_header = Certification {
            subject: other,
            ..reference
        };
        assert_eq!(
            Verifier::new(query, &wrong_header, reference.paths).unwrap_err(),
            Error::UncertifiedSubject
        );
        let wrong_record = SlabCertification {
            subject: other,
            ..original
        };
        assert_eq!(
            stream.push(Side::Fine, &wrong_record, submitted),
            Err(Error::UncertifiedSlab(Side::Fine))
        );
    }
    // An authoritative record with the same malformed grid pair as the query
    // still has to pass the common integer nesting and box check.
    let bad_geometry = Subject {
        coarse_grid: grid([1, 1, 2], 2),
        ..subject
    };
    assert_eq!(
        Verifier::new(
            Query {
                subject: bad_geometry,
                ..query
            },
            &Certification {
                subject: bad_geometry,
                ..reference
            },
            reference.paths,
        )
        .unwrap_err(),
        Error::Geometry(NativeError::RemapGridMismatch { axis: 2 })
    );
    append(&mut stream, &reference, Side::Coarse, submitted).unwrap();
    stream.push(Side::Fine, &original, submitted).unwrap();
    assert_eq!(stream.finish().unwrap().interval.center, 0);
}

#[test]
fn a_band_or_omitted_allowance_cannot_be_substituted_on_either_path() {
    let query = query(0);
    let mut reference = header(query.subject, [7, 9]);
    let max = u32::MAX;
    reference.paths[0].cutoff = cutoff(max - 1, max);
    let near = cutoff(max - 2, max - 1); // The cross products differ by one.
    let [fine, coarse] = reference.paths;
    for (side, paths) in [
        (
            Side::Fine,
            [
                PathBounds {
                    cutoff: near,
                    ..fine
                },
                coarse,
            ],
        ),
        (
            Side::Coarse,
            [
                fine,
                PathBounds {
                    cutoff: fine.cutoff,
                    ..coarse
                },
            ],
        ),
        (
            Side::Fine,
            [
                PathBounds {
                    omitted_modes: 0,
                    ..fine
                },
                coarse,
            ],
        ),
        (
            Side::Coarse,
            [
                fine,
                PathBounds {
                    omitted_modes: 0,
                    ..coarse
                },
            ],
        ),
        (Side::Fine, [coarse, fine]),
    ] {
        assert_eq!(
            Verifier::new(query, &reference, paths).unwrap_err(),
            Error::UncertifiedBounds(side)
        );
    }
    let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
    let submitted = slab([3, 5], 2, 11, 1);
    for (side, other) in [(Side::Fine, near), (Side::Coarse, fine.cutoff)] {
        let original = record(&reference, side, submitted);
        let wrong_band = SlabCertification {
            cutoff: other,
            ..original
        };
        assert_eq!(
            stream.push(side, &wrong_band, submitted),
            Err(Error::UncertifiedSlab(side))
        );
        stream.push(side, &original, submitted).unwrap();
    }
    assert_eq!(stream.finish().unwrap().interval.lower, -18);
}

#[test]
fn slab_records_bind_both_words_side_and_clock_endpoints_before_advancing() {
    let query = query(0);
    let reference = header(query.subject, [0, 0]);
    let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
    let side = Side::Fine;
    let submitted = slab([3, 5], 2, -4, 3);
    let original = record(&reference, side, submitted);
    let shifted = Slab {
        window: window(9, [4, 6], 2),
        ..submitted
    };
    for wrong in [
        SlabCertification {
            side: Side::Coarse,
            ..original
        },
        SlabCertification {
            slab: shifted,
            ..original
        },
        SlabCertification {
            slab: Slab {
                contribution: 4,
                ..submitted
            },
            ..original
        },
        SlabCertification {
            slab: Slab {
                quadrature: 2,
                ..submitted
            },
            ..original
        },
    ] {
        assert_eq!(
            stream.push(side, &wrong, submitted),
            Err(Error::UncertifiedSlab(side))
        );
    }
    assert_eq!(
        stream.push(side, &original, shifted),
        Err(Error::UncertifiedSlab(side))
    );
    let wrong_clock = window(10, [3, 5], 2);
    let wrong_subject = Subject {
        window: wrong_clock,
        ..query.subject
    };
    let wrong_window = Slab {
        window: wrong_clock,
        ..submitted
    };
    let wrong_header = Certification {
        subject: wrong_subject,
        ..reference
    };
    assert_eq!(
        Verifier::new(query, &wrong_header, reference.paths).unwrap_err(),
        Error::UncertifiedSubject
    );
    for (evidence, payload) in [
        (original, wrong_window),
        (
            SlabCertification {
                slab: wrong_window,
                ..original
            },
            submitted,
        ),
        (
            SlabCertification {
                subject: wrong_subject,
                ..original
            },
            submitted,
        ),
    ] {
        assert_eq!(
            stream.push(side, &evidence, payload),
            Err(Error::Clock(side))
        );
    }
    stream.push(side, &original, submitted).unwrap();
    append(&mut stream, &reference, Side::Coarse, slab([3, 5], 2, 2, 0)).unwrap();
    assert_eq!(
        stream.finish().unwrap().interval,
        SignedInterval {
            center: -6,
            lower: -9,
            upper: -3,
            verdict: Verdict::Disjoint,
        }
    );
}

#[test]
fn missing_duplicate_and_overrunning_slabs_leave_each_cursor_retryable() {
    let query = query(0);
    let reference = header(query.subject, [0, 0]);
    let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
    let fine = Side::Fine;
    let coarse = Side::Coarse;
    assert_eq!(stream.finish(), Err(Error::Incomplete(fine)));
    let first = slab([6, 8], 4, 7, 0);
    let second = slab([4, 5], 2, -7, 0);
    append(&mut stream, &reference, fine, first).unwrap();
    for (wrong, error) in [
        (first, Error::Overlap(fine)),
        (slab([7, 10], 4, -7, 0), Error::Overlap(fine)),
        (slab([9, 10], 4, -7, 0), Error::Gap(fine)),
        (slab([8, 11], 4, -7, 0), Error::PastEnd(fine)),
    ] {
        assert_eq!(append(&mut stream, &reference, fine, wrong), Err(error));
    }
    append(&mut stream, &reference, fine, second).unwrap();
    assert_eq!(stream.finish(), Err(Error::Incomplete(coarse)));
    assert_eq!(
        append(&mut stream, &reference, coarse, second),
        Err(Error::Gap(coarse))
    );
    append(&mut stream, &reference, coarse, first).unwrap();
    assert_eq!(stream.finish(), Err(Error::Incomplete(coarse)));
    append(&mut stream, &reference, coarse, second).unwrap();
    let done = stream.finish().unwrap();
    assert_eq!(
        done.interval,
        SignedInterval {
            center: 0,
            lower: 0,
            upper: 0,
            verdict: Verdict::Contained
        }
    );
    assert_eq!(
        append(&mut stream, &reference, coarse, second),
        Err(Error::Overlap(coarse))
    );
    assert_eq!(stream.finish(), Ok(done));
}

#[test]
fn tick_order_is_exact_at_both_signed_limits() {
    let base = query(0);
    for first in [i64::MIN, i64::MAX - 3] {
        let ticks = [first, first + 3];
        let subject = Subject {
            window: window(9, ticks, u32::MAX),
            ..base.subject
        };
        let reference = header(subject, [0, 0]);
        let mut stream =
            Verifier::new(Query { subject, ..base }, &reference, reference.paths).unwrap();
        let second = slab([first + 1, first + 3], u32::MAX, 0, 0);
        assert_eq!(
            append(&mut stream, &reference, Side::Fine, second),
            Err(Error::Gap(Side::Fine))
        );
        append(
            &mut stream,
            &reference,
            Side::Fine,
            slab([first, first + 1], u32::MAX, 0, 0),
        )
        .unwrap();
        append(&mut stream, &reference, Side::Fine, second).unwrap();
        append(
            &mut stream,
            &reference,
            Side::Coarse,
            slab(ticks, u32::MAX, 0, 0),
        )
        .unwrap();
        assert_eq!(
            stream.finish().unwrap().interval.verdict,
            Verdict::Contained
        );
    }
}

#[test]
fn running_overflows_preserve_cursor_and_sums_then_widen_four_maximal_radii() {
    let query = query(u64::MAX);
    let reference = header(query.subject, [u64::MAX; 2]);
    let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
    let fine = Side::Fine;
    let coarse = Side::Coarse;
    append(
        &mut stream,
        &reference,
        fine,
        slab([3, 4], 2, i128::MAX, u64::MAX - 2),
    )
    .unwrap();
    // Both estimates on each second slab cover the same retained integral, -1.
    // Only the signed sum overflows on the fine path.
    assert_eq!(
        append(&mut stream, &reference, fine, slab([4, 5], 2, 1, 2)),
        Err(Error::AccumulationLimit(fine))
    );
    append(&mut stream, &reference, fine, slab([4, 5], 2, -1, 2)).unwrap();
    append(
        &mut stream,
        &reference,
        coarse,
        slab([3, 4], 2, i128::MAX, u64::MAX),
    )
    .unwrap();
    // The coarse radius overflows after a representable signed addition.
    assert_eq!(
        append(&mut stream, &reference, coarse, slab([4, 5], 2, -3, 2)),
        Err(Error::AccumulationLimit(coarse))
    );
    append(&mut stream, &reference, coarse, slab([4, 5], 2, -1, 0)).unwrap();
    let radius = 4 * i128::from(u64::MAX);
    assert_eq!(
        stream.finish().unwrap().interval,
        SignedInterval {
            center: 0,
            lower: -radius,
            upper: radius,
            verdict: Verdict::Unresolved,
        }
    );
}

#[test]
fn unrepresentable_center_or_either_endpoint_rejects_only_the_completing_slab() {
    let query = query(0);
    for (fine, rejected, omitted, accepted, center) in [
        (i128::MAX, -1, 0, 0, i128::MAX),
        (i128::MAX, 0, 1, 1, i128::MAX - 1),
        (i128::MIN, 0, 1, -1, i128::MIN + 1),
    ] {
        let reference = header(query.subject, [omitted, 0]);
        let mut stream = Verifier::new(query, &reference, reference.paths).unwrap();
        append(
            &mut stream,
            &reference,
            Side::Fine,
            slab([3, 5], 2, fine, 0),
        )
        .unwrap();
        let coarse = Side::Coarse;
        // The rejected estimate still covers the exact coarse word used on retry.
        assert_eq!(
            append(
                &mut stream,
                &reference,
                coarse,
                slab([3, 5], 2, rejected, 1)
            ),
            Err(Error::IntervalLimit)
        );
        assert_eq!(stream.finish(), Err(Error::Incomplete(coarse)));
        append(
            &mut stream,
            &reference,
            coarse,
            slab([3, 5], 2, accepted, 0),
        )
        .unwrap();
        assert_eq!(
            stream.finish().unwrap().interval,
            SignedInterval {
                center,
                lower: center - i128::from(omitted),
                upper: center + i128::from(omitted),
                verdict: Verdict::Disjoint,
            }
        );
    }
}

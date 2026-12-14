use std::num::{NonZeroU8, NonZeroU16, NonZeroU32};

use super::super::{GuideHistory, MAX_SITES, RemapReceipt, verify_remap};
use super::{
    Bounds, Certification, Checkpoint, Endpoint, Error, Grid, Ledger, NativeError, Query, Receipt,
    Side, SignedInterval, Subject, TimeWindow, Trajectory, Verdict, kernel, verify,
};

mod producer;

mod stream;

fn window(clock: u64, ticks: [i64; 2], scale: u32) -> TimeWindow {
    TimeWindow::from_ticks(clock, ticks, NonZeroU32::new(scale).unwrap()).unwrap()
}

fn grid(extents: [usize; 3], length: u8) -> Grid {
    Grid::new(extents, [NonZeroU8::new(length).unwrap(); 3], MAX_SITES).unwrap()
}

fn query(tolerance: u64) -> Query {
    Query {
        subject: Subject {
            window: window(9, [3, 5], 2),
            trajectories: [21, 34],
            fine_grid: grid([2, 2, 6], 1),
            coarse_grid: grid([1, 1, 3], 2),
            fine_guide: [0, 0, 7],
            cochain_scale: NonZeroU16::new(4).unwrap(),
        },
        tolerance,
    }
}

fn replay(query: Query, receipt: Receipt<'_>) -> Result<Ledger, Error> {
    let certification = Certification {
        subject: query.subject,
        receipt,
    };
    verify(query, &certification, receipt)
}

// Integrate the three signed face rows around z to obtain a primitive. Fine
// rows occur on both halves of each layer and four times in the cross-section.
fn triangle(
    p: i16,
    q: i16,
    guide: i16,
    half: usize,
    columns: usize,
) -> (Vec<[i16; 3]>, Vec<[i16; 3]>) {
    axial(
        [[p, 0, guide], [0, q, guide], [-p, -q, guide]]
            .into_iter()
            .flat_map(|row| std::iter::repeat_n(row, half)),
        columns,
    )
}

fn axial(
    layers: impl IntoIterator<Item = [i16; 3]>,
    columns: usize,
) -> (Vec<[i16; 3]>, Vec<[i16; 3]>) {
    let mut a = [0; 3];
    let mut flux = Vec::new();
    let mut potential = Vec::new();
    for row in layers {
        flux.extend(std::iter::repeat_n(row, columns));
        potential.extend(std::iter::repeat_n(a, columns));
        a[0] += row[1];
        a[1] -= row[0];
    }
    assert_eq!(a, [0; 3]);
    (flux, potential)
}

fn checkpoint((flux, potential): &(Vec<[i16; 3]>, Vec<[i16; 3]>), history: i128) -> Checkpoint<'_> {
    Checkpoint {
        flux,
        potential,
        history: GuideHistory::from_sixteenths(history),
    }
}

#[test]
fn four_signed_endpoints_and_all_ten_radii_contribute() {
    // One triangle gives -8 p q eighths. Splitting each layer in two and
    // replicating the cross-section multiplies the fine readout by 16. The
    // added oscillation in the middle fine pair changes only fine helicity.
    for (sign, fine_id, coarse_id) in [(1_i16, 21, 34), (-1, 23, 35)] {
        let context_for = |tolerance| {
            let base = query(tolerance);
            Query {
                subject: Subject {
                    trajectories: [fine_id, coarse_id],
                    ..base.subject
                },
                ..base
            }
        };
        let f0 = axial(
            [
                [sign, 0, 7],
                [sign, 0, 7],
                [sign, 2, 7],
                [-sign, 2, 7],
                [-sign, -2, 7],
                [-sign, -2, 7],
            ],
            4,
        );
        let f1 = triangle(sign * 3, 4, 7, 2, 4);
        let c0 = triangle(sign * 4, 8, 28, 1, 1);
        let c1 = triangle(sign * 2, 5, 28, 1, 1);
        let subject = context_for(0).subject;
        verify_remap(
            subject.fine_grid,
            subject.coarse_grid,
            subject.fine_guide,
            RemapReceipt {
                fine: checkpoint(&f0, 0),
                coarse: checkpoint(&c0, 0),
            },
        )
        .unwrap();
        let receipt = Receipt {
            fine: Trajectory {
                id: fine_id,
                window: window(9, [6, 10], 4),
                before: checkpoint(&f0, 17),
                after: checkpoint(&f1, -28),
                bounds: Bounds {
                    initial_endpoint: 1,
                    terminal_endpoint: 2,
                    time_discretization: 3,
                    initial_omitted_modes: 4,
                    terminal_omitted_modes: 5,
                },
            },
            coarse: Trajectory {
                id: coarse_id,
                window: window(9, [9, 15], 6),
                before: checkpoint(&c0, 49),
                after: checkpoint(&c1, -3),
                bounds: Bounds {
                    initial_endpoint: 6,
                    terminal_endpoint: 7,
                    time_discretization: 8,
                    initial_omitted_modes: 9,
                    terminal_omitted_modes: 10,
                },
            },
        };
        let sign = i128::from(sign);
        let center = sign * (-1536 + 384 + 80 - 256);
        let near_edge: u64 = (center.abs() - 55).try_into().unwrap();
        for (tolerance, verdict) in [
            (near_edge - 1, Verdict::Disjoint),
            (near_edge, Verdict::Unresolved),
            (near_edge + 109, Verdict::Unresolved),
            (near_edge + 110, Verdict::Contained),
        ] {
            let context = context_for(tolerance);
            let result = replay(context, receipt).unwrap();
            assert_eq!(result.query, context);
            assert_eq!(result.bounds, [receipt.fine.bounds, receipt.coarse.bounds]);
            assert_eq!(result.query.helicity_denominator(), 128);
            assert_eq!(
                result.fine.map(|end| end.helicity_eighths),
                [sign * -384, sign * -1536]
            );
            assert_eq!(
                result.coarse.map(|end| end.helicity_eighths),
                [sign * -256, sign * -80]
            );
            for end in result.fine.into_iter().chain(result.coarse) {
                assert_eq!(end.periods, [0, 0, 28]);
            }
            assert_eq!(
                result.interval,
                SignedInterval {
                    center,
                    lower: center - 55,
                    upper: center + 55,
                    verdict
                }
            );
        }
        let context = context_for(0);
        let certification = Certification {
            subject: context.subject,
            receipt,
        };
        let substitute = Receipt {
            coarse: Trajectory {
                after: receipt.coarse.before,
                ..receipt.coarse
            },
            ..receipt
        };
        assert_eq!(
            verify(context, &certification, substitute),
            Err(Error::UncertifiedPayload(Side::Coarse))
        );
    }
}

#[test]
fn fixed_grid_witness_retains_both_signed_exchanges() {
    // Integral words for HallTerminalFixedGrid.fineField and finePotential.
    const SCALE: i16 = 4096;
    let report = |[r, b, v]: [i16; 3]| {
        let mut flux = Vec::new();
        let mut potential = Vec::new();
        for z in 0..4 {
            let blocks = [1, 1, -1, -1][z];
            let pairs = [1, -1, -1, 1][z];
            let blocks_primitive = [0, 1, 2, 1][z];
            let pairs_primitive = [0, 1, 0, -1][z];
            for parity in [1, -1, 1, -1] {
                let alternating = parity * (-2 * SCALE * blocks + v * pairs);
                flux.push([r * pairs, SCALE * blocks + b * pairs + alternating, SCALE]);
                potential.push([
                    SCALE * blocks_primitive + b * pairs_primitive,
                    -r * pairs_primitive,
                    alternating / 2,
                ]);
            }
        }
        (flux, potential)
    };
    let context = Query {
        subject: Subject {
            window: window(9, [0, 1], 1),
            fine_grid: grid([2, 2, 4], 1),
            coarse_grid: grid([1, 1, 2], 2),
            fine_guide: [0, 0, SCALE],
            cochain_scale: NonZeroU16::new(SCALE as u16).unwrap(),
            ..query(0).subject
        },
        tolerance: 0,
    };
    let den = context.helicity_denominator();
    let center = 1441 * (den / 256);
    // Lean's rational_exchange_control proves the true positive terminal
    // helicity lies between 5.6295185 and 5.6295186. The initial and both
    // coarse helicities are exactly zero. The negative branch reflects this.
    assert!(center * 10_000_000 < 56_295_185 * den);
    let radius = (56_295_186 * den).div_ceil(10_000_000) - center;
    let c = (
        vec![[0, 4 * SCALE, 4 * SCALE], [0, -4 * SCALE, 4 * SCALE]],
        vec![[0; 3], [4 * SCALE, 0, 0]],
    );
    for (sign, fine_id, other_fine_id) in [(1_i16, 21, 22), (-1, 22, 21)] {
        let start = report([0, 0, sign * SCALE]);
        let end = report([-1441 * sign, -2650 * sign, 2772 * sign]);
        let context = Query {
            subject: Subject {
                trajectories: [fine_id, 34],
                ..context.subject
            },
            ..context
        };
        let fine = Trajectory {
            id: fine_id,
            window: context.subject.window,
            before: checkpoint(&start, 0),
            after: checkpoint(&end, 0),
            bounds: Bounds {
                terminal_endpoint: radius,
                ..Bounds::default()
            },
        };
        let coarse = Trajectory {
            id: 34,
            before: checkpoint(&c, 0),
            after: checkpoint(&c, 0),
            bounds: Bounds::default(),
            ..fine
        };
        let receipt = Receipt { fine, coarse };
        let certification = Certification {
            subject: context.subject,
            receipt,
        };
        let below = verify(
            Query {
                tolerance: center - radius - 1,
                ..context
            },
            &certification,
            receipt,
        )
        .unwrap();
        assert_eq!(below.interval.center, i128::from(sign) * i128::from(center));
        assert_eq!(below.interval.verdict, Verdict::Disjoint);
        let above = verify(
            Query {
                tolerance: center + radius,
                ..context
            },
            &certification,
            receipt,
        )
        .unwrap();
        assert_eq!(above.interval.verdict, Verdict::Contained);

        let opposite_query = Query {
            subject: Subject {
                trajectories: [other_fine_id, 34],
                ..context.subject
            },
            ..context
        };
        assert_eq!(
            verify(opposite_query, &certification, receipt),
            Err(Error::UncertifiedSubject)
        );

        // The fine start is also a valid native checkpoint with the same
        // cuts. Substituting it at the end changes the physical comparison.
        let substitute = Receipt {
            fine: Trajectory {
                after: fine.before,
                bounds: Bounds::default(),
                ..fine
            },
            coarse,
        };
        assert_eq!(
            verify(context, &certification, substitute),
            Err(Error::UncertifiedPayload(Side::Fine))
        );
        let substituted_rows = Receipt {
            fine: Trajectory {
                after: fine.before,
                ..fine
            },
            coarse,
        };
        assert_eq!(
            verify(context, &certification, substituted_rows),
            Err(Error::UncertifiedPayload(Side::Fine))
        );
        let altered_bounds = Receipt {
            fine: Trajectory {
                bounds: Bounds::default(),
                ..fine
            },
            coarse,
        };
        assert_eq!(
            verify(context, &certification, altered_bounds),
            Err(Error::UncertifiedPayload(Side::Fine))
        );
        let rescaled_query = Query {
            subject: Subject {
                cochain_scale: NonZeroU16::MIN,
                ..context.subject
            },
            ..context
        };
        assert_eq!(
            verify(rescaled_query, &certification, receipt),
            Err(Error::UncertifiedSubject)
        );
    }
}

#[test]
fn extreme_guide_history_cannot_change_the_fluctuation_comparison() {
    let context = query(0);
    let f0 = triangle(0, 0, 7, 2, 4);
    let f1 = triangle(-1, 2, 7, 2, 4);
    let c = triangle(0, 0, 28, 1, 1);
    let mut fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: checkpoint(&f0, 0),
        after: checkpoint(&f1, 0),
        bounds: Bounds::default(),
    };
    let coarse = Trajectory {
        id: 34,
        before: checkpoint(&c, 0),
        after: checkpoint(&c, 0),
        ..fine
    };
    let receipt = Receipt { fine, coarse };
    let certification = Certification {
        subject: context.subject,
        receipt,
    };
    let baseline = verify(context, &certification, receipt).unwrap();
    assert!(baseline.interval.center > 0);
    fine.after.history = GuideHistory::from_sixteenths(i128::MAX);
    assert_eq!(
        verify(context, &certification, Receipt { fine, coarse }),
        Ok(baseline)
    );
}

#[test]
fn rejects_a_different_clock_or_endpoint_time_even_at_the_same_duration() {
    let empty = Checkpoint {
        flux: &[],
        potential: &[],
        history: GuideHistory::from_sixteenths(0),
    };
    let context = query(0);
    let fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: empty,
        after: empty,
        bounds: Bounds::default(),
    };
    let coarse = Trajectory { id: 34, ..fine };
    for bad in [
        window(10, [3, 5], 2),
        window(9, [7, 11], 4),
        window(9, [6, 11], 4),
    ] {
        let receipt = Receipt {
            fine,
            coarse: Trajectory {
                window: bad,
                ..coarse
            },
        };
        assert_eq!(replay(context, receipt), Err(Error::Window(Side::Coarse)));
    }
    assert_eq!(
        replay(
            context,
            Receipt {
                fine: Trajectory { id: 34, ..fine },
                coarse
            }
        ),
        Err(Error::Trajectory(Side::Fine))
    );
    assert!(TimeWindow::from_ticks(9, [3, 3], NonZeroU32::MIN).is_none());
    assert!(TimeWindow::from_ticks(9, [4, 3], NonZeroU32::MIN).is_none());
    let extremes = window(9, [i64::MIN, i64::MAX], u32::MAX);
    assert!(extremes.matches(extremes));
    assert!(!extremes.matches(window(9, extremes.ticks(), u32::MAX - 1)));
}

#[test]
fn reference_rows_with_a_different_trajectory_or_window_are_refused() {
    let context = query(0);
    let f = triangle(0, 0, 7, 2, 4);
    let c = triangle(0, 0, 28, 1, 1);
    let fine_end = checkpoint(&f, 0);
    let coarse_end = checkpoint(&c, 0);
    let fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: fine_end,
        after: fine_end,
        bounds: Bounds::default(),
    };
    let coarse = Trajectory {
        id: 34,
        before: coarse_end,
        after: coarse_end,
        ..fine
    };
    let submitted = Receipt { fine, coarse };
    let equivalent = window(9, [6, 10], 4);
    let reference = Certification {
        subject: Subject {
            window: equivalent,
            ..context.subject
        },
        receipt: Receipt {
            fine: Trajectory {
                window: equivalent,
                ..fine
            },
            coarse: Trajectory {
                window: equivalent,
                ..coarse
            },
        },
    };
    assert_eq!(
        verify(context, &reference, submitted)
            .unwrap()
            .interval
            .verdict,
        Verdict::Contained
    );

    let shifted = window(9, [7, 11], 4);
    for (side, receipt) in [
        (
            Side::Fine,
            Receipt {
                fine: Trajectory { id: 22, ..fine },
                coarse,
            },
        ),
        (
            Side::Fine,
            Receipt {
                fine: Trajectory {
                    window: shifted,
                    ..fine
                },
                coarse,
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory { id: 35, ..coarse },
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory {
                    window: shifted,
                    ..coarse
                },
            },
        ),
    ] {
        assert_eq!(
            verify(
                context,
                &Certification {
                    receipt,
                    ..reference
                },
                submitted
            ),
            Err(Error::UncertifiedPayload(side))
        );
    }
    let wrong_window = Certification {
        subject: Subject {
            window: shifted,
            ..reference.subject
        },
        ..reference
    };
    assert_eq!(
        verify(context, &wrong_window, submitted),
        Err(Error::UncertifiedSubject)
    );
}

#[test]
fn certified_initial_endpoint_error_can_cover_inexact_encoded_restriction() {
    // The target paths are the stationary guide on each grid. The encoded
    // fine start has an extra fluctuation with helicity -256 numerator units.
    let context = query(512);
    let f0 = triangle(1, 2, 7, 2, 4);
    let f1 = triangle(0, 0, 7, 2, 4);
    let c = triangle(0, 0, 28, 1, 1);
    let fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: checkpoint(&f0, 0),
        after: checkpoint(&f1, 0),
        bounds: Bounds {
            initial_endpoint: 256,
            ..Bounds::default()
        },
    };
    let coarse_end = checkpoint(&c, 0);
    let coarse = Trajectory {
        id: 34,
        before: coarse_end,
        after: coarse_end,
        bounds: Bounds::default(),
        ..fine
    };
    assert_eq!(
        verify_remap(
            context.subject.fine_grid,
            context.subject.coarse_grid,
            context.subject.fine_guide,
            RemapReceipt {
                fine: fine.before,
                coarse: coarse.before
            }
        ),
        Err(NativeError::RemapFluxMismatch { site: 0 })
    );
    let result = replay(context, Receipt { fine, coarse }).unwrap();
    assert_eq!(result.fine[0].periods, result.coarse[0].periods);
    assert_eq!(
        result.interval,
        SignedInterval {
            center: 256,
            lower: 0,
            upper: 512,
            verdict: Verdict::Contained
        }
    );
}

#[test]
fn certification_binds_each_flux_and_primitive_independently() {
    let context = query(0);
    let fine_flux = [[0, 0, 7]; 24];
    let coarse_flux = [[0, 0, 28]; 3];
    let fine_end = Checkpoint {
        flux: &fine_flux,
        potential: &[[0; 3]; 24],
        history: GuideHistory::from_sixteenths(0),
    };
    let coarse_end = Checkpoint {
        flux: &coarse_flux,
        potential: &[[0; 3]; 3],
        ..fine_end
    };
    let fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: fine_end,
        after: fine_end,
        bounds: Bounds::default(),
    };
    let coarse = Trajectory {
        id: 34,
        before: coarse_end,
        after: coarse_end,
        ..fine
    };
    let payload = Receipt { fine, coarse };
    let certification = Certification {
        subject: context.subject,
        receipt: payload,
    };
    assert_eq!(
        verify(context, &certification, payload)
            .unwrap()
            .interval
            .verdict,
        Verdict::Contained
    );

    // A constant edge shift preserves the native curl, cuts and helicity.
    let shifted_fine = Checkpoint {
        potential: &[[1, 0, 0]; 24],
        ..fine_end
    };
    let shifted_coarse = Checkpoint {
        potential: &[[1, 0, 0]; 3],
        ..coarse_end
    };
    for (side, submitted) in [
        (
            Side::Fine,
            Receipt {
                fine: Trajectory {
                    before: shifted_fine,
                    ..fine
                },
                coarse,
            },
        ),
        (
            Side::Fine,
            Receipt {
                fine: Trajectory {
                    after: shifted_fine,
                    ..fine
                },
                coarse,
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory {
                    before: shifted_coarse,
                    ..coarse
                },
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory {
                    after: shifted_coarse,
                    ..coarse
                },
            },
        ),
    ] {
        assert_eq!(
            verify(context, &certification, submitted),
            Err(Error::UncertifiedPayload(side))
        );
    }

    // A standalone flux mutation would fail curl admission on the submitted
    // side. Change the reference while keeping the valid submitted rows fixed.
    let changed_fine = Checkpoint {
        flux: &[[0, 0, 8]; 24],
        ..fine_end
    };
    let changed_coarse = Checkpoint {
        flux: &[[0, 0, 29]; 3],
        ..coarse_end
    };
    for (side, receipt) in [
        (
            Side::Fine,
            Receipt {
                fine: Trajectory {
                    before: changed_fine,
                    ..fine
                },
                coarse,
            },
        ),
        (
            Side::Fine,
            Receipt {
                fine: Trajectory {
                    after: changed_fine,
                    ..fine
                },
                coarse,
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory {
                    before: changed_coarse,
                    ..coarse
                },
            },
        ),
        (
            Side::Coarse,
            Receipt {
                fine,
                coarse: Trajectory {
                    after: changed_coarse,
                    ..coarse
                },
            },
        ),
    ] {
        assert_eq!(
            verify(
                context,
                &Certification {
                    receipt,
                    ..certification
                },
                payload
            ),
            Err(Error::UncertifiedPayload(side))
        );
    }
}

#[test]
fn rejects_a_different_box_or_a_forged_checkpoint() {
    let context = query(0);
    let good_fine = triangle(0, 0, 7, 2, 4);
    let forged_fine = triangle(0, 0, 8, 2, 4);
    let good_coarse = triangle(0, 0, 28, 1, 1);
    let fine = Trajectory {
        id: 21,
        window: context.subject.window,
        before: checkpoint(&good_fine, 2),
        after: checkpoint(&forged_fine, 0),
        bounds: Bounds::default(),
    };
    let coarse_end = checkpoint(&good_coarse, 0);
    let coarse = Trajectory {
        id: 34,
        before: coarse_end,
        after: coarse_end,
        ..fine
    };
    let receipt = Receipt { fine, coarse };
    let nonnested = Query {
        subject: Subject {
            fine_grid: grid([3; 3], 2),
            coarse_grid: grid([2; 3], 3),
            ..context.subject
        },
        ..context
    };
    assert_eq!(
        replay(nonnested, receipt),
        Err(Error::Geometry(NativeError::RemapGridMismatch { axis: 0 }))
    );
    assert_eq!(
        replay(
            Query {
                subject: Subject {
                    coarse_grid: grid([1, 1, 3], 1),
                    ..context.subject
                },
                ..context
            },
            receipt
        ),
        Err(Error::Geometry(NativeError::RemapGridMismatch { axis: 0 }))
    );
    assert_eq!(
        replay(context, receipt),
        Err(Error::Checkpoint {
            side: Side::Fine,
            endpoint: Endpoint::After,
            source: NativeError::InvalidPrimitive {
                endpoint: Endpoint::After,
                site: 0
            }
        })
    );
    let point = replay(
        context,
        Receipt {
            fine: Trajectory {
                after: fine.before,
                ..fine
            },
            coarse,
        },
    )
    .unwrap();
    assert_eq!(
        point.interval,
        SignedInterval {
            center: 0,
            lower: 0,
            upper: 0,
            verdict: Verdict::Contained
        }
    );
}

#[test]
fn extreme_bounds_widen_exactly_and_overflow_fails_closed() {
    let full = Bounds {
        initial_endpoint: u64::MAX,
        terminal_endpoint: u64::MAX,
        time_discretization: u64::MAX,
        initial_omitted_modes: u64::MAX,
        terminal_omitted_modes: u64::MAX,
    };
    let wide = kernel::enclose(0, 0, 0, 0, full, full, u64::MAX).unwrap();
    assert_eq!(wide.upper, 10 * i128::from(u64::MAX));
    assert_eq!(wide.lower, -wide.upper);
    assert_eq!(wide.verdict, Verdict::Unresolved);
    let zero = Bounds::default();
    assert!(kernel::enclose(i128::MIN, i128::MAX, 0, 0, zero, zero, 0).is_none());
    assert!(kernel::enclose(0, i128::MAX, 0, -1, zero, zero, 0).is_none());
    assert!(kernel::enclose(0, i128::MAX, 0, 0, full, zero, 0).is_none());
    assert!(kernel::enclose(0, i128::MIN, 0, 0, zero, full, 0).is_none());
}

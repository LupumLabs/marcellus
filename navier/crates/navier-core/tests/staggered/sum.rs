//! Sums of accelerations whose strong terms cancel.
use navier_core::staggered::{
    Drag, Faces, FacesSum, LayoutMismatch, Scalar, Side, Velocity, add_buoyancy, add_drag,
};

use super::*;

/// Asserts that each face's four parts are compacted (zeros only at the tail) and
/// pairwise non-overlapping (`a + b == a` in `f64`).
fn assert_nonoverlapping<const D: usize>(parts: &[Faces<D>; 4]) {
    let [p0, p1, p2, p3] = parts;
    let rows = p0.rows().zip(p1.rows()).zip(p2.rows().zip(p3.rows()));
    for (((_, r0), (_, r1)), ((_, r2), (_, r3))) in rows {
        for at in 0..r0.len() {
            let vals = [r0[at], r1[at], r2[at], r3[at]];
            let mut seen_zero = false;
            for v in vals {
                assert!(v.is_finite(), "non-finite part {vals:?}");
                if v == 0.0 {
                    seen_zero = true;
                } else {
                    assert!(!seen_zero, "non-zero after zero: {vals:?}");
                }
            }
            for pair in vals.windows(2) {
                let [hi, lo] = [pair[0], pair[1]];
                if lo != 0.0 {
                    assert!(lo.abs() < hi.abs(), "parts out of order: {vals:?}");
                    let sum = hi + lo;
                    let added = sum - hi;
                    let rem = (hi - (sum - added)) + (lo - added);
                    assert_eq!((sum, rem), (hi, lo), "overlapping parts: {vals:?}");
                }
            }
        }
    }
}

/// The faces that move, as one field.
fn total<const D: usize>(sum: FacesSum<D>) -> Velocity<D> {
    let parts = sum.into_parts();
    assert_nonoverlapping(&parts);
    let [mut total, second, third, fourth] = parts;
    let rest = second.rows().zip(third.rows()).zip(fourth.rows());
    for ((_, total), (((_, second), (_, third)), (_, fourth))) in total.rows_mut().zip(rest) {
        for (at, total) in total.iter_mut().enumerate() {
            *total += second[at] + (third[at] + fourth[at]);
        }
    }
    total.close()
}

fn difference<const D: usize>(a: &Velocity<D>, b: &Velocity<D>) -> f64 {
    let rows = a.faces().rows().zip(b.faces().rows());
    let pairs = rows.flat_map(|((_, a), (_, b))| a.iter().zip(b));
    pairs.fold(0.0, |most, (a, b)| {
        let gap = (a - b).abs();
        assert!(gap.is_finite(), "{a} vs {b}");
        most.max(gap)
    })
}

fn insulated<const D: usize>(cells: &Cells<D>) -> Scalar<D> {
    let mut scalar = Scalar::zeros(cells.layout(), |_, _| Side::Insulated).unwrap();
    scalar.set(cells).unwrap();
    scalar
}

fn strong_terms_leave_a_weak_one<const D: usize>(
    (layout, seed): (Layout<D>, u64),
    order: &[usize; 7],
    powers: [i32; 3],
) {
    let mut noise = noise(seed);
    let weak = rough(&layout, &mut noise);
    let strong = [(); 2].map(|()| rough(&layout, &mut noise).faces().clone());
    let push = from_fn(|_| noise() * 2.0_f64.powi(powers[2]));
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    for part in order {
        let sign = if part % 2 == 0 { 1.0 } else { -1.0 };
        match part {
            6 => sum.add(weak.faces()).unwrap(),
            4 | 5 => sum.add_uniform(push.map(|push| sign * push)),
            _ => {
                let mut term = strong[part / 2].clone();
                let size = sign * 2.0_f64.powi(powers[part / 2]);
                let rows = term.rows_mut().flat_map(|(_, row)| row);
                rows.for_each(|term| *term *= size);
                sum.add(&term).unwrap();
            }
        }
    }
    let off = difference(&total(sum), &weak);
    assert!(off < 1e-15, "{off:e}");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn strong_terms_that_cancel_in_any_order_leave_a_weak_one(
        plane in case([3..7, 3..20]),
        space in case([3..7, 3..7, 3..20]),
        order in Just([0, 1, 2, 3, 4, 5, 6]).prop_shuffle(),
        powers in proptest::array::uniform(0..=150),
    ) {
        strong_terms_leave_a_weak_one(plane, &order, powers);
        strong_terms_leave_a_weak_one(space, &order, powers);
    }

    #[test]
    fn pushes_are_those_that_a_field_takes((layout, seed) in case([3..7, 3..20])) {
        let mut noise = noise(seed);
        let velocity = rough(&layout, &mut noise);
        let rate = |_, _| (3.0 * noise()).max(0.0) + f64::MIN_POSITIVE;
        let drag = Drag::sample(&layout, rate, |a, x| x[a]).unwrap();
        let scalar = insulated(&cells(&layout, &mut noise));
        let per_unit = [noise(), noise()];
        let mut field = zeros(&layout);
        add_drag(&velocity, &drag, &mut field).unwrap();
        add_buoyancy(&scalar, per_unit, 0.0, &mut field).unwrap();
        let mut sum = FacesSum::new(zeros(&layout)).unwrap();
        sum.add_buoyancy(&scalar, per_unit).unwrap();
        sum.add_drag(&velocity, &drag).unwrap();
        prop_assert!(difference(&total(sum), &field.close()) < 1e-14);
    }
}

/// `(2²⁷ + 1)²` and `(2²⁷ + 1) (2⁵³ + 1)` need more digits than `f64` has.
#[test]
fn a_drag_and_a_buoyancy_lose_no_digit() {
    let layout = Layout::new([3, 4], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    let (odd, huge) = (2.0_f64.powi(27) + 1.0, 2.0_f64.powi(53));
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    let velocity = Faces::sample(&layout, |_, _| -1.0).unwrap().close();
    let drag = Drag::sample(&layout, |_, _| odd, |_, _| huge).unwrap();
    sum.add_drag(&velocity, &drag).unwrap();
    let scalar = insulated(&cells(&layout, || odd));
    sum.add_buoyancy(&scalar, [odd, 0.0]).unwrap();
    // Together `(2²⁷ + 1) 2⁵³ + 2²⁷ + 1` along both axes, and `2⁵⁴ + 2²⁸ + 1` along the first.
    for power in [80, 53, 27] {
        sum.add_uniform([-2.0_f64.powi(power); 2]);
    }
    for power in [54, 28] {
        sum.add_uniform([-2.0_f64.powi(power), 0.0]);
    }
    assert_eq!(sum.take_uniform(), [2.0, 1.0]);
    assert_eq!(difference(&total(sum), &zeros(&layout).close()), 0.0);
}

#[test]
fn what_all_moving_faces_share_is_taken_out() {
    for ends in [
        [walls([0.0, 1.0], [0.0; 2]), Ends::Periodic],
        [Ends::Periodic; 2],
    ] {
        let layout = Layout::new([3, 4], [1.0; 2], ends).unwrap();
        // Zero in a wall, which is not theirs to share.
        let faces = |a: usize, x: [f64; 2]| if a == 0 { 3.0 + x[1] } else { x[0] - 0.4 };
        let mut sum = FacesSum::new(Faces::sample(&layout, faces).unwrap()).unwrap();
        // This buries all of that, and leaves again.
        sum.add_uniform([1e30, -1e30]);
        sum.add_uniform([-1e30, 1e30]);
        let lowest = 3.0 + 0.125;
        assert_eq!(sum.take_uniform(), [lowest, 0.0]);
        let rest = |a, x: [f64; 2]| faces(a, x) - if a == 0 { lowest } else { 0.0 };
        let rest = Faces::sample(&layout, rest).unwrap().close();
        assert_eq!(difference(&total(sum), &rest), 0.0);
    }
}

/// Adjacent scalar cells that cancel add zero buoyancy and leave weaker terms intact.
#[test]
fn cancelling_scalar_neighbors_leave_a_weak_acceleration() {
    let layout = Layout::new([4, 3], [4.0, 3.0], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    let strong = [2.0_f64.powi(180), 2.0_f64.powi(120), 2.0_f64.powi(60)];
    for term in strong {
        sum.add_uniform([term, 0.0]);
    }
    sum.add_uniform([1.0, 0.0]);
    let huge = 2.0_f64.powi(240);
    let cells = Cells::sample(&layout, |[x, _]| if x % 2.0 < 1.0 { huge } else { -huge }).unwrap();
    let scalar = insulated(&cells);
    sum.add_buoyancy(&scalar, [2.0, 0.0]).unwrap();
    for term in strong {
        sum.add_uniform([-term, 0.0]);
    }
    assert_eq!(sum.take_uniform(), [1.0, 0.0]);
    assert_eq!(difference(&total(sum), &zeros(&layout).close()), 0.0);
}

/// Cancelled leading terms are compacted away instead of crowding out later weak terms.
#[test]
fn cancelled_leading_terms_do_not_consume_precision() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    let terms = [
        2.0_f64.powi(211),
        2.0_f64.powi(158),
        2.0_f64.powi(158),
        2.0_f64.powi(158),
        -2.0_f64.powi(211),
        -3.0 * 2.0_f64.powi(158),
        2.0_f64.powi(106),
        2.0_f64.powi(53),
        1.0,
        -2.0_f64.powi(106),
        -2.0_f64.powi(53),
    ];
    for term in terms {
        sum.add_uniform([term, 0.0]);
    }
    assert_eq!(sum.take_uniform(), [1.0, 0.0]);
    assert_eq!(difference(&total(sum), &zeros(&layout).close()), 0.0);
}

/// Multi-scale cancellations compact to strictly non-overlapping parts in `into_parts`.
#[test]
fn into_parts_outputs_compacted_nonoverlapping_terms() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    for term in [
        -5.0 * 2.0_f64.powi(161),
        3.0 * 2.0_f64.powi(54),
        3.0,
        5.0 * 2.0_f64.powi(107),
        2.0_f64.powi(163),
    ] {
        sum.add_uniform([term, 0.0]);
    }
    let parts = sum.into_parts();
    assert_nonoverlapping(&parts);
    let sample = parts.map(|p| p.get(0, [0, 0]).unwrap());
    assert_eq!(sample[2], 3.0);
    assert_eq!(sample[3], 0.0);
}

/// Extreme finite factors whose product is zero or normal never overflow Veltkamp splitting.
#[test]
fn extreme_finite_factors_produce_finite_exact_sums() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    let zero_scalar = insulated(&cells(&layout, || 0.0));
    sum.add_buoyancy(&zero_scalar, [f64::MAX; 2]).unwrap();
    let rest = zeros(&layout).close();
    let huge_drag = Drag::sample(&layout, |_, _| 1e305, |_, _| 0.0).unwrap();
    sum.add_drag(&rest, &huge_drag).unwrap();
    assert_eq!(difference(&total(sum), &rest), 0.0);

    // Opposite extreme exponents whose product is unit scale retain full precision.
    let mut mixed = FacesSum::new(zeros(&layout)).unwrap();
    let tiny_scalar = insulated(&cells(&layout, || 2.0_f64.powi(-1013)));
    mixed
        .add_buoyancy(&tiny_scalar, [2.0_f64.powi(1013), 0.0])
        .unwrap();
    mixed.add_uniform([-1.0, 0.0]);
    assert_eq!(difference(&total(mixed), &rest), 0.0);

    // Non-power-of-two extreme factors (1e305 * 1e-305) stay finite and keep the
    // exact signed rounding remainder beyond f64::EPSILON on every face.
    let mut decimal = FacesSum::new(zeros(&layout)).unwrap();
    let dec_scalar = insulated(&cells(&layout, || 1e-305));
    decimal.add_buoyancy(&dec_scalar, [1e305, 0.0]).unwrap();
    decimal.add_uniform([-1.0, 0.0]);
    let expected = 1e305_f64.mul_add(1e-305, -1.0);
    let field = total(decimal);
    for (axis, row) in field.faces().rows() {
        let want = if axis == 0 { expected } else { 0.0 };
        for &got in row {
            assert_eq!(got, want, "signed decimal remainder on axis {axis}");
        }
    }

    // Adjacent 2^1023 scalar values with per_unit = 2^-1022 yield exact buoyancy 2.0
    // without overflowing the intermediate sum.
    let mut huge_buoy = FacesSum::new(zeros(&layout)).unwrap();
    let max_scalar = insulated(&cells(&layout, || 2.0_f64.powi(1023)));
    huge_buoy
        .add_buoyancy(&max_scalar, [2.0_f64.powi(-1022), 0.0])
        .unwrap();
    assert_eq!(huge_buoy.take_uniform(), [2.0, 0.0]);
    assert_eq!(difference(&total(huge_buoy), &rest), 0.0);

    // Opposite 2^1023 held/fluid velocities with rate 2^-1022 yield exact drag 4.0
    // without overflowing the intermediate difference.
    let mut huge_drag_sum = FacesSum::new(zeros(&layout)).unwrap();
    let neg_vel = Faces::sample(&layout, |_, _| -2.0_f64.powi(1023))
        .unwrap()
        .close();
    let opp_drag = Drag::sample(
        &layout,
        |_, _| 2.0_f64.powi(-1022),
        |_, _| 2.0_f64.powi(1023),
    )
    .unwrap();
    huge_drag_sum.add_drag(&neg_vel, &opp_drag).unwrap();
    assert_eq!(huge_drag_sum.take_uniform(), [4.0, 4.0]);
    assert_eq!(difference(&total(huge_drag_sum), &rest), 0.0);

    // Minimum positive subnormal per_unit against 2^1000 scalar preserves exact 2^-74.
    let mut sub_buoy = FacesSum::new(zeros(&layout)).unwrap();
    let big_scalar = insulated(&cells(&layout, || 2.0_f64.powi(1000)));
    sub_buoy
        .add_buoyancy(&big_scalar, [f64::from_bits(1), 0.0])
        .unwrap();
    assert_eq!(sub_buoy.take_uniform(), [2.0_f64.powi(-74), 0.0]);
    assert_eq!(difference(&total(sub_buoy), &rest), 0.0);
}

/// A multi-term drag or buoyancy update merges all of its terms before truncating so an
/// cancelling term inside the update frees its slot before a weak term is dropped.
#[test]
fn multi_term_drag_update_cancels_before_truncating() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    for term in [2.0_f64.powi(180), 2.0_f64.powi(120), 2.0_f64.powi(60), 1.0] {
        sum.add_uniform([term, 0.0]);
    }
    let velocity = Faces::sample(
        &layout,
        |axis, _| {
            if axis == 0 { 2.0_f64.powi(180) } else { 0.0 }
        },
    )
    .unwrap()
    .close();
    let drag = Drag::sample(
        &layout,
        |axis, _| if axis == 0 { 1.0 } else { 0.0 },
        |axis, _| if axis == 0 { 2.0_f64.powi(240) } else { 0.0 },
    )
    .unwrap();
    sum.add_drag(&velocity, &drag).unwrap();
    for term in [-2.0_f64.powi(240), -2.0_f64.powi(120), -2.0_f64.powi(60)] {
        sum.add_uniform([term, 0.0]);
    }
    assert_eq!(sum.take_uniform(), [1.0, 0.0]);
    assert_eq!(difference(&total(sum), &zeros(&layout).close()), 0.0);
}

/// Exact half-ulp ties in `take_uniform` break according to the sign of lower parts
/// without double-rounding.
#[test]
fn take_uniform_breaks_half_ulp_ties_without_double_rounding() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    sum.add_uniform([1.0, 0.0]);
    sum.add_uniform([2.0_f64.powi(-53), 0.0]);
    sum.add_uniform([2.0_f64.powi(-107), 0.0]);
    assert_eq!(sum.take_uniform(), [1.0 + 2.0_f64.powi(-52), 0.0]);
    let residual = sum.into_parts()[0].get(0, [0, 0]).unwrap();
    assert!(
        residual < 0.0,
        "expected negative residual, got {residual:e}"
    );
}

/// Subnormal low-order products below `f64::MIN_POSITIVE` underflow cleanly to zero
/// without producing non-finite values.
#[test]
fn subnormal_low_product_underflows_to_zero_without_nan() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let mut sum = FacesSum::new(zeros(&layout)).unwrap();
    let velocity = Faces::sample(
        &layout,
        |axis, _| {
            if axis == 0 { -f64::from_bits(1) } else { 0.0 }
        },
    )
    .unwrap()
    .close();
    let drag = Drag::sample(
        &layout,
        |axis, _| if axis == 0 { 0.5 } else { 0.0 },
        |axis, _| if axis == 0 { 2.0 } else { 0.0 },
    )
    .unwrap();
    sum.add_drag(&velocity, &drag).unwrap();
    sum.add_drag(&velocity, &drag).unwrap();
    sum.add_uniform([-2.0, 0.0]);
    assert_eq!(difference(&total(sum), &zeros(&layout).close()), 0.0);
}

/// For unequal all-negative totals, `take_uniform` extracts the value closest to zero
/// and leaves the non-positive residuals intact.
#[test]
fn take_uniform_extracts_closest_to_zero_for_unequal_negative_totals() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let faces = |axis: usize, [x, _]: [f64; 2]| {
        if axis == 0 {
            if x < 1.0 { -5.0 } else { -2.0 }
        } else {
            -3.0
        }
    };
    let mut sum = FacesSum::new(Faces::sample(&layout, faces).unwrap()).unwrap();
    assert_eq!(sum.take_uniform(), [-2.0, -3.0]);
    let expected = Faces::sample(&layout, |axis, x| {
        faces(axis, x) - if axis == 0 { -2.0 } else { -3.0 }
    })
    .unwrap()
    .close();
    assert_eq!(difference(&total(sum), &expected), 0.0);
}

/// Adding `-3 * 2^970` and `f64::MAX` in either order yields finite non-overlapping parts
/// `[f64::MAX.next_down(), -2^970]` without overflowing the error-free sum subtraction.
#[test]
fn extreme_magnitude_sum_keeps_finite_remainder_in_both_orders() {
    let layout = Layout::new([3, 3], [3.0; 2], [Ends::Periodic; 2]).unwrap();
    let x = -3.0 * 2.0_f64.powi(970);
    let y = f64::MAX;
    for [first, second] in [[x, y], [y, x]] {
        let start = Faces::sample(&layout, |axis, _| if axis == 0 { first } else { 0.0 }).unwrap();
        let mut sum = FacesSum::new(start).unwrap();
        sum.add_uniform([second, 0.0]);
        let parts = sum.into_parts();
        assert_nonoverlapping(&parts);
        let sample = parts.map(|p| p.get(0, [0, 0]).unwrap());
        assert_eq!(sample, [f64::MAX.next_down(), -2.0_f64.powi(970), 0.0, 0.0]);
    }
}

#[test]
fn a_sum_refuses_the_fields_of_another_layout() {
    let [own, other] = [4, 5].map(|n| Layout::new([n, 4], [1.0; 2], [Ends::Periodic; 2]).unwrap());
    let velocities = [&own, &other].map(|layout| zeros(layout).close());
    let drags = [&own, &other].map(|layout| Drag::sample(layout, |_, _| 1.0, |_, _| 1.0).unwrap());
    let mut sum = FacesSum::new(zeros(&own)).unwrap();
    assert_eq!(sum.add(&zeros(&other)), Err(LayoutMismatch));
    let scalar = insulated(&cells(&other, || 1.0));
    assert_eq!(sum.add_buoyancy(&scalar, [1.0; 2]), Err(LayoutMismatch));
    for (velocity, drag) in [(0, 1), (1, 0), (1, 1)] {
        let added = sum.add_drag(&velocities[velocity], &drags[drag]);
        assert_eq!(added, Err(LayoutMismatch));
    }
    assert_eq!(difference(&total(sum), &velocities[0]), 0.0);
}

/// On a walled axis, `push_exact` reports per-term work baselines (`force`, `buoyancy`,
/// `drag`) while subtracting the combined exact `walled_uniform` offset only from `total`
/// (and `out`), and lossless `ExactSum` accumulation preserves weak terms across six
/// exponent scales of cancelling drags and spatial forces.
#[test]
fn push_exact_walled_axis_subtracts_combined_hydrostatic_offset_from_total_only() {
    use navier_core::staggered::{ExactSum, MergedDrags, push_exact, walled_push_bounds};

    let ends = [
        Ends::Periodic,
        Ends::Walls {
            lower: [0.0; 2],
            upper: [0.0; 2],
        },
    ];
    let layout = Layout::new([4, 4], [4.0, 4.0], ends).unwrap();
    let rest = zeros(&layout).close();
    let zero_bf = zeros(&layout);
    let drag = Drag::sample(
        &layout,
        |axis, _| if axis == 1 { 1.0 } else { 0.0 },
        |axis, _| if axis == 1 { 1.0 } else { 0.0 },
    )
    .unwrap();
    let merged = MergedDrags::new(&layout, std::slice::from_ref(&drag)).unwrap();

    let bounds =
        walled_push_bounds(&rest, &zero_bf, [false, true], None, Some(&merged), 0..4).unwrap();
    let walled_uniform = bounds.map(|b| b.common_offset());
    assert_eq!(walled_uniform[0].total(), 0.0);
    assert_eq!(walled_uniform[1].total(), 1.0);

    let mut out = zeros(&layout);
    let mut saw_walled_face = false;
    push_exact(
        &rest,
        [0.0, 0.0],
        &zero_bf,
        [0.0, 0.0],
        [false, true],
        &walled_uniform,
        None,
        Some(&merged),
        &mut out,
        |terms| {
            assert_eq!(terms.velocity, 0.0);
            assert_eq!(terms.force.total(), 0.0);
            assert_eq!(terms.buoyancy.total(), 0.0);
            assert_eq!(terms.total.total(), 0.0);
            if terms.drag.total() != 0.0 {
                saw_walled_face = true;
                assert_eq!(terms.drag.total(), 1.0);
            }
        },
    )
    .unwrap();
    assert!(saw_walled_face);
    assert_eq!(difference(&out.close(), &rest), 0.0);

    // Direct 6-scale non-uniform cancellation in `ExactSum` / `push_exact`:
    // 2^130, 2^75, 2^20, 2^-35, -2^-35, -2^20, -2^75, -2^130 plus alternating ±2^-90
    // spatial force preserves ±2^-90 to the exact bit.
    let scales = [
        2.0_f64.powi(130),
        2.0_f64.powi(75),
        2.0_f64.powi(20),
        2.0_f64.powi(-35),
        -2.0_f64.powi(-35),
        -2.0_f64.powi(20),
        -2.0_f64.powi(75),
        -2.0_f64.powi(130),
    ];
    let drags: Vec<_> = scales
        .into_iter()
        .map(|v| {
            Drag::sample(
                &layout,
                |axis, _| if axis == 1 { 1.0 } else { 0.0 },
                move |axis, _| if axis == 1 { v } else { 0.0 },
            )
            .unwrap()
        })
        .collect();
    let merged_six = MergedDrags::new(&layout, &drags).unwrap();
    let weak = 2.0_f64.powi(-90);
    let alt_bf = Faces::sample(&layout, |axis, [x, _]| {
        if axis == 1 {
            if (x.floor() as usize).is_multiple_of(2) {
                weak
            } else {
                -weak
            }
        } else {
            0.0
        }
    })
    .unwrap();
    let six_bounds = walled_push_bounds(
        &rest,
        &alt_bf,
        [false, false],
        None,
        Some(&merged_six),
        0..4,
    )
    .unwrap();
    let six_uniform = six_bounds.map(|b| b.common_offset());
    assert_eq!(six_uniform[1].total(), 0.0);
    let mut six_out = zeros(&layout);
    push_exact(
        &rest,
        [0.0, 0.0],
        &alt_bf,
        [0.0, 0.0],
        [false, false],
        &six_uniform,
        None,
        Some(&merged_six),
        &mut six_out,
        |_| {},
    )
    .unwrap();
    assert_eq!(difference(&six_out.close(), &alt_bf.close()), 0.0);

    // ExactSum exact sign, rebalancing, overflow midpoint, tie-breaking, and extreme
    // triple-product boundaries.
    let mut acc = ExactSum::new();
    for s in scales {
        acc.add(s);
    }
    acc.add(weak);
    assert_eq!(acc.sign(), 1);
    assert_eq!(acc.total(), weak);

    // Round 9 P1 regression: repeated merge doubling + sparse additions stay bounded across
    // bands without panicking (32 finite rounds reaching 2^760, and 64 total rounds).
    let mut doubled = ExactSum::new();
    doubled.add(2.0_f64.powi(-1000));
    for _ in 0..32 {
        for _ in 0..55 {
            let copy = doubled;
            doubled.merge(&copy);
        }
        doubled.add(2.0_f64.powi(-1000));
    }
    assert_eq!(doubled.total(), 2.0_f64.powi(760));
    for _ in 0..32 {
        for _ in 0..55 {
            let copy = doubled;
            doubled.merge(&copy);
        }
        doubled.add(2.0_f64.powi(-1000));
    }
    assert_eq!(doubled.total(), f64::INFINITY);

    // Round 9 P2 regression 1: overflow midpoint `f64::MAX + 2^970` respects low-band
    // perturbations of both signs (including subnormal and 2^-1000).
    let half_ulp_max = 2.0_f64.powi(970);
    for (perturb, expected) in [
        (-0.5, f64::MAX),
        (-2.0_f64.powi(-1000), f64::MAX),
        (-f64::from_bits(1), f64::MAX),
        (0.0, f64::INFINITY),
        (2.0_f64.powi(-1000), f64::INFINITY),
        (0.5, f64::INFINITY),
    ] {
        let mut s = ExactSum::new();
        s.add(f64::MAX);
        s.add(half_ulp_max);
        s.add(perturb);
        assert_eq!(s.total(), expected, "perturb={perturb}");
    }
    let mut neg_mid = ExactSum::new();
    neg_mid.add(-f64::MAX);
    neg_mid.add(-half_ulp_max);
    neg_mid.add(0.5);
    assert_eq!(neg_mid.total(), -f64::MAX);

    // Round 9 P2 regression 2: scaling-threshold tie-breaking never lets a discarded tail
    // outweigh a retained component, and breaks exact half-ULP ties in both signs.
    let base = 2.0_f64.powi(512);
    let half_ulp_base = 2.0_f64.powi(459);
    let next_base = base + 2.0_f64.powi(460);
    for (terms, expected) in [
        (
            &[base, half_ulp_base, 2.0_f64.powi(-510), -2.0_f64.powi(-600)][..],
            next_base,
        ),
        (
            &[base, half_ulp_base, -2.0_f64.powi(-510), 2.0_f64.powi(-600)][..],
            base,
        ),
        (&[base, half_ulp_base, 2.0_f64.powi(-600)][..], next_base),
        (&[base, half_ulp_base, -2.0_f64.powi(-600)][..], base),
        (&[base, half_ulp_base][..], base),
    ] {
        let mut s = ExactSum::new();
        for &t in terms {
            s.add(t);
        }
        assert_eq!(s.total(), expected, "terms={terms:?}");
    }

    // Subnormal half-ULP tie-breaking (`2^-1021 + 2^-1074`).
    let two_min = 2.0 * f64::MIN_POSITIVE;
    let sub_half = f64::from_bits(1);
    let mut sub_tie = ExactSum::new();
    sub_tie.add(two_min);
    sub_tie.add(sub_half);
    assert_eq!(sub_tie.total(), two_min);

    // Round 9 P2 regression 3: `add_scaled_product` balances extreme factor exponents so
    // representable final residuals survive intermediate underflow or overflow.
    let w_one = 1.0 + 2.0_f64.powi(-52);
    for (span, a, b) in [
        (w_one * 2.0_f64.powi(-1000), w_one, 2.0_f64.powi(1000)),
        (2.0_f64.powi(1000), w_one, w_one * 2.0_f64.powi(-1000)),
    ] {
        let mut prod = ExactSum::new();
        prod.add_scaled_product(span, a, b);
        prod.add(-(1.0 + 2.0_f64.powi(-51)));
        assert_eq!(prod.total(), 2.0_f64.powi(-104));
    }
    let mut sub_prod = ExactSum::new();
    sub_prod.add_scaled_product(sub_half, w_one, 2.0_f64.powi(1000));
    assert_eq!(sub_prod.total(), w_one * 2.0_f64.powi(-74));

    // Overflowing triple product with negative rounding remainder stays +inf (not NaN).
    let mut ovf_prod = ExactSum::new();
    let near_two = 2.0 - 2.0_f64.powi(-52);
    ovf_prod.add_scaled_product(
        near_two * 2.0_f64.powi(600),
        near_two * 2.0_f64.powi(600),
        1.0,
    );
    assert_eq!(ovf_prod.total(), f64::INFINITY);

    // P1 #1a: add_scaled_exact cancels overflowing high component against negative mid term.
    let mut sum_ab = ExactSum::new();
    sum_ab.add(1.0);
    sum_ab.add(-0.75);
    let mut scaled_ab = ExactSum::new();
    scaled_ab.add_scaled_exact(2.0_f64.powi(1023), &sum_ab, 2.0);
    assert_eq!(scaled_ab.total(), 2.0_f64.powi(1022));

    // P1 #1b: single triple product whose leading product rounds to 2^1024 but whose exact
    // corrected value rounds to f64::MAX.
    let t = 2.0_f64.powi(-28);
    let mut near_max_prod = ExactSum::new();
    near_max_prod.add_scaled_product(
        (1.0 + t) * 2.0_f64.powi(512),
        1.0 - 3.0 * t,
        (1.0 + 2.0 * t) * 2.0_f64.powi(512),
    );
    assert_eq!(near_max_prod.total(), f64::MAX);

    // P2 #4: subnormal rounding immediately above, at, and below 2^-1075 (min-subnormal
    // midpoint) and at the subnormal-to-normal boundary `f64::MIN_POSITIVE - 2^-1075`.
    let mut above_half_sub = ExactSum::new();
    above_half_sub.add_scaled_product(
        f64::MIN_POSITIVE,
        (1.0 + 2.0_f64.powi(-52)) * 2.0_f64.powi(-53),
        1.0 - 2.0_f64.powi(-53),
    );
    assert_eq!(above_half_sub.total(), f64::from_bits(1));

    let mut exact_half_sub = ExactSum::new();
    exact_half_sub.add_scaled_product(f64::MIN_POSITIVE, 2.0_f64.powi(-53), 1.0);
    assert_eq!(exact_half_sub.total(), 0.0);

    let mut below_half_sub = ExactSum::new();
    below_half_sub.add_scaled_product(
        f64::MIN_POSITIVE,
        (1.0 - 2.0_f64.powi(-52)) * 2.0_f64.powi(-53),
        1.0,
    );
    assert_eq!(below_half_sub.total(), 0.0);

    let mut neg_above_half_sub = ExactSum::new();
    neg_above_half_sub.add_scaled_product(
        -f64::MIN_POSITIVE,
        (1.0 + 2.0_f64.powi(-52)) * 2.0_f64.powi(-53),
        1.0 - 2.0_f64.powi(-53),
    );
    assert_eq!(neg_above_half_sub.total(), -f64::from_bits(1));

    let mut below_min_pos = ExactSum::new();
    below_min_pos.add(f64::MIN_POSITIVE);
    below_min_pos.add_scaled_product(
        -f64::MIN_POSITIVE,
        2.0_f64.powi(-53),
        1.0 + 2.0_f64.powi(-20),
    );
    assert_eq!(below_min_pos.total(), f64::MIN_POSITIVE.next_down());

    let mut tie_min_pos = ExactSum::new();
    tie_min_pos.add(f64::MIN_POSITIVE);
    tie_min_pos.add_scaled_product(-f64::MIN_POSITIVE, 2.0_f64.powi(-53), 1.0);
    assert_eq!(tie_min_pos.total(), f64::MIN_POSITIVE);

    // P1 #2: neutral-relative buoyancy with c_below = f64::MAX, c_above = -f64::MAX,
    // neutral = -f64::MAX, b_axis = 1.0 produces finite f64::MAX acceleration and finite bounds.
    let extreme_scalar_cells = Cells::sample(&layout, |[_, y]| {
        if (y.floor() as usize).is_multiple_of(2) {
            f64::MAX
        } else {
            -f64::MAX
        }
    })
    .unwrap();
    let extreme_scalar = insulated(&extreme_scalar_cells);
    let eb = walled_push_bounds(
        &rest,
        &zero_bf,
        [false, true],
        Some((&extreme_scalar, [0.0, 1.0], -f64::MAX)),
        None,
        0..4,
    )
    .unwrap();
    let eb_off = eb.map(|b| b.common_offset());
    assert_eq!(eb_off[1].total(), f64::MAX);
    let mut eb_out = zeros(&layout);
    push_exact(
        &rest,
        [0.0, 0.0],
        &zero_bf,
        [0.0, 0.0],
        [false, true],
        &[ExactSum::ZERO, ExactSum::ZERO],
        Some((&extreme_scalar, [0.0, 1.0], -f64::MAX)),
        None,
        &mut eb_out,
        |terms| {
            assert!(terms.buoyancy.total().is_finite());
            assert!(terms.total.total().is_finite());
        },
    )
    .unwrap();
    assert_eq!(eb_out.get(1, [0, 1]), Some(f64::MAX));

    // P1 #3: extreme drag with rate = (4/3)*2^1023, target = 1.5, fluid u = 2^-53 stays
    // finite and rounds to f64::MAX on both periodic and walled axes (and finite bounds).
    let per_layout = Layout::new([4, 4], [4.0, 4.0], [Ends::Periodic; 2]).unwrap();
    let u_tiny_per = Faces::sample(
        &per_layout,
        |axis, _| {
            if axis == 0 { 2.0_f64.powi(-53) } else { 0.0 }
        },
    )
    .unwrap()
    .close();
    let drag_extreme_per = Drag::sample(
        &per_layout,
        |axis, _| {
            if axis == 0 {
                (4.0 / 3.0) * 2.0_f64.powi(1023)
            } else {
                0.0
            }
        },
        |axis, _| if axis == 0 { 1.5 } else { 0.0 },
    )
    .unwrap();
    let merged_per =
        MergedDrags::new(&per_layout, std::slice::from_ref(&drag_extreme_per)).unwrap();
    let mut per_out = zeros(&per_layout);
    push_exact(
        &u_tiny_per,
        [0.0, 0.0],
        &zeros(&per_layout),
        [0.0, 0.0],
        [false, false],
        &[ExactSum::ZERO; 2],
        None,
        Some(&merged_per),
        &mut per_out,
        |terms| {
            if terms.drag.total() != 0.0 {
                assert_eq!(terms.drag.total(), f64::MAX);
                assert_eq!(terms.total.total(), f64::MAX);
            }
        },
    )
    .unwrap();
    assert_eq!(per_out.get(0, [0, 0]), Some(f64::MAX));

    let u_tiny_wall = Faces::sample(
        &layout,
        |axis, _| {
            if axis == 1 { 2.0_f64.powi(-53) } else { 0.0 }
        },
    )
    .unwrap()
    .close();
    let drag_extreme_wall = Drag::sample(
        &layout,
        |axis, _| {
            if axis == 1 {
                (4.0 / 3.0) * 2.0_f64.powi(1023)
            } else {
                0.0
            }
        },
        |axis, _| if axis == 1 { 1.5 } else { 0.0 },
    )
    .unwrap();
    let merged_wall = MergedDrags::new(&layout, std::slice::from_ref(&drag_extreme_wall)).unwrap();
    let wb_ext = walled_push_bounds(
        &u_tiny_wall,
        &zero_bf,
        [false, true],
        None,
        Some(&merged_wall),
        0..4,
    )
    .unwrap();
    let wb_ext_off = wb_ext.map(|b| b.common_offset());
    assert_eq!(wb_ext_off[1].total(), f64::MAX);

    // Non-blocking coverage: slab-wise WalledBounds::merge, FacesPart output equivalence,
    // periodic buoyancy, Faces::resample on non-zero field, and LayoutMismatch rejection.
    let mut resampled = Faces::sample(&layout, |axis, [x, y]| 10.0 + axis as f64 + x + y).unwrap();
    resampled.resample(|axis, [x, y]| {
        if axis == 1 {
            2.0 + x - 0.5 * y
        } else {
            0.25 * y
        }
    });
    let fresh = Faces::sample(&layout, |axis, [x, y]| {
        if axis == 1 {
            2.0 + x - 0.5 * y
        } else {
            0.25 * y
        }
    })
    .unwrap();
    // Independently check moving faces and wall-normal zeros BEFORE calling `close()`.
    for x in 0..4 {
        assert_eq!(resampled.get(1, [x, 0]), Some(0.0));
        for y in 0..4 {
            let p0 = layout.face_position(0, [x, y]);
            assert_eq!(resampled.get(0, [x, y]), Some(0.25 * p0[1]));
            if y > 0 {
                let p1 = layout.face_position(1, [x, y]);
                assert_eq!(resampled.get(1, [x, y]), Some(2.0 + p1[0] - 0.5 * p1[1]));
            }
        }
    }
    assert_eq!(difference(&resampled.close(), &fresh.clone().close()), 0.0);

    let lin_scalar = insulated(&Cells::sample(&layout, |[_, y]| y).unwrap());
    let b_lo = walled_push_bounds(
        &rest,
        &fresh,
        [false, false],
        Some((&lin_scalar, [0.0, 0.5], 2.0)),
        Some(&merged),
        0..2,
    )
    .unwrap();
    let b_hi = walled_push_bounds(
        &rest,
        &fresh,
        [false, false],
        Some((&lin_scalar, [0.0, 0.5], 2.0)),
        Some(&merged),
        2..4,
    )
    .unwrap();
    let b_all = walled_push_bounds(
        &rest,
        &fresh,
        [false, false],
        Some((&lin_scalar, [0.0, 0.5], 2.0)),
        Some(&merged),
        0..4,
    )
    .unwrap();
    let mut b_merged = b_lo;
    for (dst, src) in b_merged.iter_mut().zip(b_hi) {
        dst.merge(src);
    }
    let off_merged = b_merged.map(|b| b.common_offset());
    let off_all = b_all.map(|b| b.common_offset());
    assert_eq!(off_merged[1].total(), off_all[1].total());

    let mut whole_out = zeros(&layout);
    push_exact(
        &rest,
        [0.5, 0.0],
        &fresh,
        [0.0, 0.0],
        [false, false],
        &off_all,
        Some((&lin_scalar, [0.0, 0.5], 2.0)),
        Some(&merged),
        &mut whole_out,
        |_| {},
    )
    .unwrap();
    let mut part_out = zeros(&layout);
    for part in part_out.parts_mut(2) {
        push_exact(
            &rest,
            [0.5, 0.0],
            &fresh,
            [0.0, 0.0],
            [false, false],
            &off_all,
            Some((&lin_scalar, [0.0, 0.5], 2.0)),
            Some(&merged),
            part,
            |_| {},
        )
        .unwrap();
    }
    assert_eq!(difference(&part_out.close(), &whole_out.close()), 0.0);

    // LayoutMismatch rejection on walled_push_bounds and push_exact.
    let other_layout = Layout::new([5, 4], [5.0, 4.0], ends).unwrap();
    let other_bf = zeros(&other_layout);
    let other_scalar = insulated(&cells(&other_layout, || 1.0));
    let other_drag = Drag::sample(&other_layout, |_, _| 1.0, |_, _| 0.0).unwrap();
    let other_merged = MergedDrags::new(&other_layout, std::slice::from_ref(&other_drag)).unwrap();
    let mut other_out = zeros(&other_layout);
    assert_eq!(
        walled_push_bounds(&rest, &other_bf, [false; 2], None, None, 0..4).unwrap_err(),
        LayoutMismatch
    );
    assert_eq!(
        walled_push_bounds(
            &rest,
            &zero_bf,
            [false; 2],
            Some((&other_scalar, [0.0; 2], 0.0)),
            None,
            0..4
        )
        .unwrap_err(),
        LayoutMismatch
    );
    assert_eq!(
        walled_push_bounds(&rest, &zero_bf, [false; 2], None, Some(&other_merged), 0..4)
            .unwrap_err(),
        LayoutMismatch
    );
    assert_eq!(
        push_exact(
            &rest,
            [0.0; 2],
            &zero_bf,
            [0.0; 2],
            [false; 2],
            &[ExactSum::ZERO; 2],
            None,
            None,
            &mut other_out,
            |_| {}
        ),
        Err(LayoutMismatch)
    );

    // Round 2 P1 #1: drag with rate = target = fluid velocity = 2^800 (and even f64::MAX)
    // cancels exactly to 0.0 without overflowing intermediate products on both kernels.
    let huge = 2.0_f64.powi(800);
    let u_huge = Faces::sample(&layout, |axis, _| if axis == 1 { huge } else { 0.0 })
        .unwrap()
        .close();
    let drag_huge = Drag::sample(
        &layout,
        |axis, _| if axis == 1 { huge } else { 0.0 },
        |axis, _| if axis == 1 { huge } else { 0.0 },
    )
    .unwrap();
    let merged_huge = MergedDrags::new(&layout, std::slice::from_ref(&drag_huge)).unwrap();
    let hb = walled_push_bounds(
        &u_huge,
        &zero_bf,
        [false, true],
        None,
        Some(&merged_huge),
        0..4,
    )
    .unwrap();
    let hb_off = hb.map(|b| b.common_offset());
    assert_eq!(hb_off[1].total(), 0.0);
    let mut hb_out = zeros(&layout);
    push_exact(
        &u_huge,
        [0.0, 0.0],
        &zero_bf,
        [0.0, 0.0],
        [false, true],
        &hb_off,
        None,
        Some(&merged_huge),
        &mut hb_out,
        |terms| {
            assert_eq!(terms.drag.total(), 0.0);
            assert_eq!(terms.total.total(), 0.0);
        },
    )
    .unwrap();
    assert_eq!(difference(&hb_out.close(), &rest), 0.0);

    // Round 2 P1 #2: subnormal squared drag products (`m = f64::from_bits(1)`,
    // `m * (2m - m) = 2^-2148`) break a rounding midpoint at `1 + 2^-53` to `1.0.next_up()`.
    let m_sub = f64::from_bits(1);
    let u_sub = Faces::sample(&per_layout, |axis, _| if axis == 0 { m_sub } else { 0.0 })
        .unwrap()
        .close();
    let bf_half_ulp = Faces::sample(
        &per_layout,
        |axis, _| {
            if axis == 0 { 2.0_f64.powi(-53) } else { 0.0 }
        },
    )
    .unwrap();
    let drag_sub = Drag::sample(
        &per_layout,
        |axis, _| if axis == 0 { m_sub } else { 0.0 },
        |axis, _| if axis == 0 { 2.0 * m_sub } else { 0.0 },
    )
    .unwrap();
    let merged_sub = MergedDrags::new(&per_layout, std::slice::from_ref(&drag_sub)).unwrap();
    let mut sub_out = zeros(&per_layout);
    push_exact(
        &u_sub,
        [1.0, 0.0],
        &bf_half_ulp,
        [0.0, 0.0],
        [false, false],
        &[ExactSum::ZERO; 2],
        None,
        Some(&merged_sub),
        &mut sub_out,
        |_| {},
    )
    .unwrap();
    assert_eq!(sub_out.get(0, [0, 0]), Some(1.0_f64.next_up()));

    // Round 2 P2 #3: mixed-sign extreme bounds `±(2^1535 + 0.5)` straddle zero and yield
    // zero common_offset both directly and across slab merging without overflow.
    let big_rate = 2.0_f64.powi(767);
    let big_vel = 2.0_f64.powi(768);
    let drag_mixed = Drag::sample(
        &layout,
        |axis, _| if axis == 1 { big_rate } else { 0.0 },
        |axis, [x, _]| {
            if axis == 1 {
                if (x.floor() as usize) < 2 {
                    big_vel
                } else {
                    -big_vel
                }
            } else {
                0.0
            }
        },
    )
    .unwrap();
    let merged_mixed = MergedDrags::new(&layout, std::slice::from_ref(&drag_mixed)).unwrap();
    let bf_half = Faces::sample(&layout, |axis, [x, _]| {
        if axis == 1 {
            if (x.floor() as usize) < 2 { 0.5 } else { -0.5 }
        } else {
            0.0
        }
    })
    .unwrap();
    let mb_all = walled_push_bounds(
        &rest,
        &bf_half,
        [false, false],
        None,
        Some(&merged_mixed),
        0..4,
    )
    .unwrap();
    assert_eq!(mb_all[1].common_offset().total(), 0.0);
    let mb_lo = walled_push_bounds(
        &rest,
        &bf_half,
        [false, false],
        None,
        Some(&merged_mixed),
        0..2,
    )
    .unwrap();
    let mb_hi = walled_push_bounds(
        &rest,
        &bf_half,
        [false, false],
        None,
        Some(&merged_mixed),
        2..4,
    )
    .unwrap();
    let mut mb_merged = mb_lo;
    for (dst, src) in mb_merged.iter_mut().zip(mb_hi) {
        dst.merge(src);
    }
    assert_eq!(mb_merged[1].common_offset().total(), 0.0);

    // Round 2 P2 #4: negative nonzero values rounding to zero preserve `-0.0` sign bit.
    let mut neg_mid_zero = ExactSum::new();
    neg_mid_zero.add_scaled_product(-f64::MIN_POSITIVE, 2.0_f64.powi(-53), 1.0);
    assert_eq!(neg_mid_zero.total().to_bits(), (-0.0_f64).to_bits());

    let mut neg_below_zero = ExactSum::new();
    neg_below_zero.add_scaled_product(
        -f64::MIN_POSITIVE,
        (1.0 - 2.0_f64.powi(-52)) * 2.0_f64.powi(-53),
        1.0,
    );
    assert_eq!(neg_below_zero.total().to_bits(), (-0.0_f64).to_bits());

    // IEEE-754 non-finite * 0.0 yields NaN rather than silently returning 0.0.
    let mut inf_zero = ExactSum::new();
    inf_zero.add_scaled_product(f64::INFINITY, 0.0, 1.0);
    assert!(inf_zero.total().is_nan());
    let mut exact_inf_zero = ExactSum::new();
    exact_inf_zero.add_scaled_exact(f64::INFINITY, &ExactSum::ZERO, 1.0);
    assert!(exact_inf_zero.total().is_nan());

    // Non-blocking #1: periodic axis with nonzero buoyancy and nonzero neutral ignores
    // neutral (uses full buoyancy `b * 0.5 * (c_below + c_above)`).
    let per_scalar = insulated(&Cells::sample(&per_layout, |[x, _]| 2.0 + x).unwrap());
    let mut per_buoy_out = zeros(&per_layout);
    push_exact(
        &zeros(&per_layout).close(),
        [0.0, 0.0],
        &zeros(&per_layout),
        [0.0, 0.0],
        [false, false],
        &[ExactSum::ZERO; 2],
        Some((&per_scalar, [3.0, 0.0], 100.0)),
        None,
        &mut per_buoy_out,
        |terms| {
            assert_eq!(terms.buoyancy.total(), terms.total.total());
        },
    )
    .unwrap();
    // Face (0, [1, 0]) sits between cell x=0.5 (c=2.5) and cell x=1.5 (c=3.5), avg=3.0, *3=9.0.
    assert_eq!(per_buoy_out.get(0, [1, 0]), Some(9.0));

    // Non-blocking #2: nonzero `body_force_uniform` walled baseline distinguishes
    // `FacePushTerms::force` (`f - body_force_uniform`) from `FacePushTerms::total`
    // (`f + drag - walled_uniform`).
    let bf_walled_nz = Faces::sample(
        &layout,
        |axis, [x, _]| {
            if axis == 1 { 10.0 + x } else { 0.0 }
        },
    )
    .unwrap();
    let wb_nz = walled_push_bounds(
        &rest,
        &bf_walled_nz,
        [false, false],
        None,
        Some(&merged),
        0..4,
    )
    .unwrap();
    let off_nz = wb_nz.map(|b| b.common_offset());
    // Min on axis 1 is at x=0.5: f = 10.5, drag = 1.0 -> combined min = 11.5.
    assert_eq!(off_nz[1].total(), 11.5);
    let mut nz_out = zeros(&layout);
    let mut checked_nz = false;
    push_exact(
        &rest,
        [0.0, 0.0],
        &bf_walled_nz,
        [0.0, 10.5],
        [false, false],
        &off_nz,
        None,
        Some(&merged),
        &mut nz_out,
        |terms| {
            if terms.drag.total() == 1.0 {
                checked_nz = true;
                // `force` = f - 10.5; `total` = (f + 1.0) - 11.5 = f - 10.5 == `force`,
                // while `force + drag` = f - 9.5 != `total`.
                assert_eq!(terms.total.total(), terms.force.total());
                assert_eq!(
                    terms.force.total() + terms.drag.total(),
                    terms.total.total() + 1.0
                );
            }
        },
    )
    .unwrap();
    assert!(checked_nz);

    // Round 3 P2 regression: composing 5+ tiny subnormal factors below the lowest fixed-
    // point limb (`2^-4352`) fails closed to NaN rather than silently dropping bits or
    // mis-rounding a midpoint.
    let mut tiny_triple = ExactSum::new();
    tiny_triple.add_scaled_product(m_sub, m_sub, m_sub); // 2^-3222
    let mut sub_window = ExactSum::new();
    sub_window.add_scaled_exact(m_sub, &tiny_triple, 2.0_f64.powi(-57)); // 2^-4353
    sub_window.add_scaled_exact(m_sub, &tiny_triple, 2.0_f64.powi(-57)); // 2^-4353
    assert!(!sub_window.is_finite());
    assert!(sub_window.total().is_nan());

    let mut sub_window_mid = ExactSum::new();
    sub_window_mid.add(1.0);
    sub_window_mid.add(2.0_f64.powi(-53));
    sub_window_mid.add_scaled_exact(m_sub, &tiny_triple, 2.0_f64.powi(-57));
    assert!(!sub_window_mid.is_finite());
    assert!(sub_window_mid.total().is_nan());

    // Non-blocking #1: multi-limb positive and negative sources in `add_scaled_exact`
    // retain low-order residuals through scaling and cancellation.
    let mut pos_multi = ExactSum::new();
    pos_multi.add(2.0_f64.powi(100));
    pos_multi.add(2.0_f64.powi(-100));
    let mut pos_scaled = ExactSum::new();
    pos_scaled.add_scaled_exact(3.0, &pos_multi, 0.5);
    pos_scaled.add(-1.5 * 2.0_f64.powi(100));
    assert_eq!(pos_scaled.total(), 1.5 * 2.0_f64.powi(-100));

    let mut neg_multi = ExactSum::new();
    neg_multi.add(-2.0_f64.powi(100));
    neg_multi.add(-2.0_f64.powi(-100));
    let mut neg_scaled = ExactSum::new();
    neg_scaled.add_scaled_exact(3.0, &neg_multi, 0.5);
    neg_scaled.add(1.5 * 2.0_f64.powi(100));
    assert_eq!(neg_scaled.total(), -1.5 * 2.0_f64.powi(-100));

    // Round 4 P2 regression: equivalent single-limb (P = 2^2304) and multi-limb
    // (Q = 1.5 * 2^2304) factorizations of the same upper-window-overflowing scaled product
    // both fail closed to +inf even against an opposite-sign destination (-2^4287).
    let f768 = 2.0_f64.powi(768);
    let mut src_p = ExactSum::new();
    src_p.add_scaled_product(f768, f768, f768); // 2^2304
    let mut src_q = ExactSum::new();
    src_q.add_scaled_product(1.5 * f768, f768, f768); // 1.5 * 2^2304

    let mut neg_guard = ExactSum::new();
    neg_guard.add_scaled_product(-f768, f768, f768); // -2^2304
    let mut dst_base = ExactSum::new();
    dst_base.add_scaled_exact(2.0_f64.powi(992), &neg_guard, 2.0_f64.powi(991)); // -2^4287
    assert!(dst_base.is_finite());

    let mut dst_p = dst_base;
    dst_p.add_scaled_exact(1.5 * 2.0_f64.powi(992), &src_p, 1.5 * 2.0_f64.powi(991));
    assert!(!dst_p.is_finite());
    assert_eq!(dst_p.total(), f64::INFINITY);

    let mut dst_q = dst_base;
    dst_q.add_scaled_exact(1.5 * 2.0_f64.powi(992), &src_q, 2.0_f64.powi(991));
    assert!(!dst_q.is_finite());
    assert_eq!(dst_q.total(), f64::INFINITY);

    // Round 5 P2 regression: doubling `-2^4287` to `-2^4288` fails closed to `-inf`
    // consistently across `merge`, `merge_negated`, and `add_scaled_exact`.
    let mut doubled_merge = dst_base;
    doubled_merge.merge(&dst_base);
    assert!(!doubled_merge.is_finite());
    assert_eq!(doubled_merge.total(), f64::NEG_INFINITY);

    let mut pos_4287 = ExactSum::new();
    pos_4287.add_scaled_exact(2.0_f64.powi(992), &src_p, 2.0_f64.powi(991));
    assert!(pos_4287.is_finite());
    let mut doubled_neg = dst_base;
    doubled_neg.merge_negated(&pos_4287);
    assert!(!doubled_neg.is_finite());
    assert_eq!(doubled_neg.total(), f64::NEG_INFINITY);

    let mut doubled_scaled = dst_base;
    doubled_scaled.add_scaled_exact(2.0_f64.powi(992), &neg_guard, 2.0_f64.powi(991));
    assert!(!doubled_scaled.is_finite());
    assert_eq!(doubled_scaled.total(), f64::NEG_INFINITY);

    // Non-blocking #2: non-finite factor times nonzero sub-underflow ExactSum uses exact
    // sign (`+inf`, not `NaN`).
    let mut sub_sq = ExactSum::new();
    sub_sq.add_scaled_product(m_sub, m_sub, 1.0); // 2^-2148 > 0, total() == 0.0
    assert_eq!(sub_sq.total(), 0.0);
    let mut inf_tiny = ExactSum::new();
    inf_tiny.add_scaled_exact(f64::INFINITY, &sub_sq, 1.0);
    assert_eq!(inf_tiny.total(), f64::INFINITY);

    // Non-blocking #1: 3D layout with walled first axis, overlapping drags, buoyancy, and
    // partitioned `FacesPart` output matching whole-field `push_exact` bit-for-bit.
    let ends3 = [
        Ends::Walls {
            lower: [0.0; 3],
            upper: [0.0; 3],
        },
        Ends::Periodic,
        Ends::Walls {
            lower: [0.0; 3],
            upper: [0.0; 3],
        },
    ];
    let layout3 = Layout::new([4, 3, 4], [4.0, 3.0, 4.0], ends3).unwrap();
    let u3 = Faces::sample(&layout3, |axis, [x, y, z]| {
        0.1 * (axis as f64 + 1.0) + 0.05 * x - 0.03 * y + 0.02 * z
    })
    .unwrap()
    .close();
    let bf3 = Faces::sample(&layout3, |axis, [x, y, z]| {
        if axis == 0 {
            3.0 + 0.25 * y - 0.1 * z
        } else if axis == 1 {
            0.5 * x
        } else {
            -2.0 + 0.125 * x
        }
    })
    .unwrap();
    let sc3 =
        insulated(&Cells::sample(&layout3, |[x, y, z]| 1.0 + 0.2 * x - 0.1 * y + 0.3 * z).unwrap());
    let d3_a = Drag::sample(
        &layout3,
        |axis, [x, _, _]| if axis == 0 && x < 2.5 { 1.5 } else { 0.0 },
        |axis, _| if axis == 0 { 0.4 } else { 0.0 },
    )
    .unwrap();
    let d3_b = Drag::sample(
        &layout3,
        |axis, [x, _, z]| {
            if (axis == 0 || axis == 2) && x > 1.5 && z < 3.0 {
                2.0
            } else {
                0.0
            }
        },
        |axis, _| if axis == 0 { -0.2 } else { 0.5 },
    )
    .unwrap();
    let merged3 = MergedDrags::new(&layout3, &[d3_a, d3_b]).unwrap();
    let b3_lo = walled_push_bounds(
        &u3,
        &bf3,
        [false, false, false],
        Some((&sc3, [0.4, 0.2, -0.3], 1.5)),
        Some(&merged3),
        0..2,
    )
    .unwrap();
    let b3_hi = walled_push_bounds(
        &u3,
        &bf3,
        [false, false, false],
        Some((&sc3, [0.4, 0.2, -0.3], 1.5)),
        Some(&merged3),
        2..4,
    )
    .unwrap();
    let mut b3 = b3_lo;
    for (dst, src) in b3.iter_mut().zip(b3_hi) {
        dst.merge(src);
    }
    let off3 = b3.map(|b| b.common_offset());
    let mut whole3 = zeros(&layout3);
    push_exact(
        &u3,
        [0.0, 0.7, 0.0],
        &bf3,
        [0.0, 0.0, 0.0],
        [false, false, false],
        &off3,
        Some((&sc3, [0.4, 0.2, -0.3], 1.5)),
        Some(&merged3),
        &mut whole3,
        |_| {},
    )
    .unwrap();
    let mut part3 = zeros(&layout3);
    for part in part3.parts_mut(2) {
        push_exact(
            &u3,
            [0.0, 0.7, 0.0],
            &bf3,
            [0.0, 0.0, 0.0],
            [false, false, false],
            &off3,
            Some((&sc3, [0.4, 0.2, -0.3], 1.5)),
            Some(&merged3),
            part,
            |_| {},
        )
        .unwrap();
    }
    assert_eq!(difference(&part3.close(), &whole3.close()), 0.0);
}

/// `ExactSum::scaled_total` preserves exact final scaling across unscaled overflow
/// (`> f64::MAX`), deep 5-factor underflow (`< 2^-4352`), huge-tail + small-scale
/// combinations, and subnormal / signed-zero / non-finite boundaries.
#[test]
fn exact_sum_scaled_total_handles_overflow_underflow_and_nonfinite() {
    use navier_core::staggered::ExactSum;

    let m_sub = f64::from_bits(1);
    let mut sub_sq = ExactSum::new();
    sub_sq.add_scaled_product(m_sub, m_sub, 1.0);

    let mut big_unscaled = ExactSum::new();
    big_unscaled.add(f64::MAX);
    big_unscaled.add(f64::MAX);
    assert_eq!(big_unscaled.total(), f64::INFINITY);
    assert_eq!(big_unscaled.scaled_total(0.25, 1.0), 0.5 * f64::MAX);

    let mut deep_neg_base = ExactSum::new();
    deep_neg_base.add_scaled_product(-2.0_f64.powi(-900), 2.0_f64.powi(-900), 2.0_f64.powi(-900));
    let mut deep_neg = ExactSum::new();
    deep_neg.add_scaled_exact(2.0_f64.powi(-900), &deep_neg_base, 1.0); // -2^-3600
    assert_eq!(
        deep_neg.scaled_total(2.0_f64.powi(-900), 1.0).to_bits(),
        (-0.0_f64).to_bits()
    );

    // Combining huge positive + tiny negative tail (`2^1024 - 2^-3600`) scaled by `2^-900`
    // rounds cleanly to `2^124` without hitting the fixed-point lower bound.
    let mut mixed_huge = ExactSum::new();
    mixed_huge.add(2.0_f64.powi(1023));
    mixed_huge.add(2.0_f64.powi(1023));
    mixed_huge.merge(&deep_neg);
    assert_eq!(
        mixed_huge.scaled_total(2.0_f64.powi(-900), 1.0),
        2.0_f64.powi(124)
    );

    // Subnormal rounding immediately above 2^-1075 via scaled_total.
    let mut sub_base = ExactSum::new();
    sub_base.add(1.0 + 2.0_f64.powi(-52));
    assert_eq!(
        sub_base.scaled_total(
            f64::MIN_POSITIVE,
            (1.0 - 2.0_f64.powi(-53)) * 2.0_f64.powi(-53)
        ),
        f64::from_bits(1)
    );

    // Non-finite source times tiny factors preserves infinity rather than underflowing to NaN.
    let mut inf_src = ExactSum::new();
    inf_src.add(f64::INFINITY);
    assert_eq!(inf_src.scaled_total(m_sub, m_sub), f64::INFINITY);
    assert!(inf_src.scaled_total(0.0, 1.0).is_nan());
    assert_eq!(sub_sq.scaled_total(f64::INFINITY, 1.0), f64::INFINITY);

    // Zero factors preserve IEEE-754 product sign.
    let mut neg_one = ExactSum::new();
    neg_one.add(-1.0);
    assert_eq!(
        neg_one.scaled_total(0.0, 1.0).to_bits(),
        (-0.0_f64).to_bits()
    );
    assert_eq!(neg_one.scaled_total(-0.0, 1.0).to_bits(), 0.0_f64.to_bits());
    assert_eq!(
        ExactSum::ZERO.scaled_total(-0.0, 1.0).to_bits(),
        (-0.0_f64).to_bits()
    );

    // Rational division `scaled_total_div(..., 6)` resolves exact normal and subnormal
    // halfway ties and non-terminating thirds with single IEEE-754 rounding.
    let six = core::num::NonZeroU32::new(6).unwrap();
    let three = core::num::NonZeroU32::new(3).unwrap();

    // Normal halfway ties: (6 + 3 * 2^-52) / 6 = 1 + 2^-53 -> 1.0 (even);
    // (6 + 9 * 2^-52) / 6 = 1 + 3 * 2^-53 -> 1 + 2 * 2^-52 (even).
    let mut tie_even = ExactSum::new();
    tie_even.add(6.0);
    tie_even.add(3.0 * 2.0_f64.powi(-52));
    assert_eq!(tie_even.scaled_total_div(1.0, 1.0, six), 1.0);

    let mut tie_odd = ExactSum::new();
    tie_odd.add(6.0);
    tie_odd.add(9.0 * 2.0_f64.powi(-52));
    assert_eq!(
        tie_odd.scaled_total_div(1.0, 1.0, six),
        1.0 + 2.0 * 2.0_f64.powi(-52)
    );

    // Subnormal halfway ties: (9 * 2^-1074) / 6 = 1.5 * 2^-1074 -> 2 * 2^-1074;
    // (3 * 2^-1074) / 6 = 0.5 * 2^-1074 -> 0.0;
    // ((3 + 2^-100) * 2^-1074) / 6 > 0.5 * 2^-1074 -> 1 * 2^-1074.
    let mut sub_three_halves = ExactSum::new();
    sub_three_halves.add(1.5);
    sub_three_halves.add(1.5);
    sub_three_halves.add(6.0);
    assert_eq!(
        sub_three_halves.scaled_total_div(m_sub, 1.0, six),
        f64::from_bits(2)
    );

    let mut sub_half = ExactSum::new();
    sub_half.add(3.0);
    assert_eq!(sub_half.scaled_total_div(m_sub, 1.0, six), 0.0);

    sub_half.add(2.0_f64.powi(-100));
    assert_eq!(
        sub_half.scaled_total_div(m_sub, 1.0, six),
        f64::from_bits(1)
    );

    // Repeating thirds match IEEE-754 exact rounding bit-for-bit.
    let mut one = ExactSum::new();
    one.add(1.0);
    assert_eq!(
        one.scaled_total_div(1.0, 1.0, three).to_bits(),
        (1.0_f64 / 3.0).to_bits()
    );
    assert_eq!(
        one.scaled_total_div(2.0, 1.0, three).to_bits(),
        (2.0_f64 / 3.0).to_bits()
    );
    assert_eq!(
        one.scaled_total_div(1.0, 1.0, six).to_bits(),
        (1.0_f64 / 6.0).to_bits()
    );
    assert_eq!(one.scaled_total_div(2.0, m_sub, three), f64::from_bits(1));
}

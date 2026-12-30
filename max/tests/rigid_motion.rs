//! Exact rigid-motion checks for work-compatible transfer rows.

use std::num::NonZeroU64;

use max::Axis;
use max::mesh::{
    RigidMotionChart, RigidMotionError, RigidMotionProbe, RigidMotionRow, RigidMotionSample,
    RigidMotionTerm, RigidMotionTransfer,
};

const fn sample(position: [i64; 3], axis: Axis, reversed: bool) -> RigidMotionSample {
    RigidMotionSample {
        position,
        axis,
        reversed,
    }
}

const fn term(native: usize, numerator: i64) -> RigidMotionTerm {
    RigidMotionTerm { native, numerator }
}

fn wrench(
    samples: &[RigidMotionSample],
    loads: &[i128],
    origin: [i64; 3],
) -> ([i128; 3], [i128; 3]) {
    let mut force = [0; 3];
    let mut torque = [0; 3];
    for (sample, &load) in samples.iter().zip(loads) {
        let axis = match sample.axis {
            Axis::X => 0,
            Axis::Y => 1,
            Axis::Z => 2,
        };
        let mut local_force = [0; 3];
        local_force[axis] = if sample.reversed { -load } else { load };
        for k in 0..3 {
            let a = (k + 1) % 3;
            let b = (k + 2) % 3;
            let ra = i128::from(sample.position[a]) - i128::from(origin[a]);
            let rb = i128::from(sample.position[b]) - i128::from(origin[b]);
            force[k] += local_force[k];
            torque[k] += ra * local_force[b] - rb * local_force[a];
        }
    }
    (force, torque)
}

#[test]
fn certified_transpose_preserves_work_force_and_torque_about_either_origin() {
    let native = [
        sample([0, 2, -1], Axis::Y, false),
        sample([4, -2, 3], Axis::Y, false),
    ];
    let target = sample([3, -1, 2], Axis::Y, false);
    let rows = [RigidMotionRow {
        target,
        terms: &[term(0, 1), term(1, 3)],
    }];
    let chart = RigidMotionChart::Cartesian;
    let denominator = NonZeroU64::new(4).unwrap();
    let checked = RigidMotionTransfer::check(chart, &native, denominator, &rows).unwrap();
    assert_eq!(checked.chart(), chart);
    assert_eq!(checked.denominator(), denominator);
    assert!(std::ptr::eq(checked.native(), native.as_slice()));
    assert!(std::ptr::eq(checked.rows(), rows.as_slice()));

    let velocity = [2_i128, -6];
    let load = -7;
    let mut interpolated_numerator = 0;
    let mut transferred_numerators = [0; 2];
    for term in checked.rows()[0].terms {
        let weight = i128::from(term.numerator);
        interpolated_numerator += weight * velocity[term.native];
        transferred_numerators[term.native] += weight * load;
    }
    let native_work_numerator: i128 = transferred_numerators
        .iter()
        .zip(velocity)
        .map(|(force, velocity)| force * velocity)
        .sum();
    assert_eq!(native_work_numerator, interpolated_numerator * load);

    let target_load_numerator = load * i128::from(checked.denominator().get());
    for origin in [[0, 0, 0], [10, -3, 7]] {
        assert_eq!(
            wrench(&native, &transferred_numerators, origin),
            wrench(&[target], &[target_load_numerator], origin),
        );
        let shift_origin = |mut sample: RigidMotionSample| {
            for (coordinate, origin) in sample.position.iter_mut().zip(origin) {
                *coordinate -= origin;
            }
            sample
        };
        let shifted_native = native.map(shift_origin);
        let shifted_rows = [RigidMotionRow {
            target: shift_origin(target),
            terms: rows[0].terms,
        }];
        RigidMotionTransfer::check(chart, &shifted_native, denominator, &shifted_rows).unwrap();
    }
}

#[test]
fn arithmetic_mean_keeps_work_and_force_but_loses_torque() {
    // One tick is 1/4, so the target lies at x = 3/4 between x = 0 and x = 1.
    let native = [
        sample([0, 0, 0], Axis::Y, false),
        sample([4, 0, 0], Axis::Y, false),
    ];
    let target = sample([3, 0, 0], Axis::Y, false);
    let rows = [
        RigidMotionRow {
            target: native[0],
            terms: &[term(0, 2)],
        },
        RigidMotionRow {
            target,
            terms: &[term(0, 1), term(1, 1)],
        },
    ];
    let velocity = [3, 7];
    let target_work = (velocity[0] + velocity[1]) / 2;
    assert_eq!(2 * target_work, velocity[0] + velocity[1]);
    let (native_force, native_torque) = wrench(&native, &[1, 1], [0; 3]);
    let (target_force, target_torque) = wrench(&[target], &[2], [0; 3]);
    assert_eq!(native_force, target_force);
    // The torque fractions 4/8 and 6/8 include the force and tick denominators.
    assert_eq!((native_torque[2], target_torque[2]), (4, 6));
    assert_eq!(
        RigidMotionTransfer::check(
            RigidMotionChart::Cartesian,
            &native,
            NonZeroU64::new(2).unwrap(),
            &rows,
        )
        .unwrap_err(),
        RigidMotionError::Mismatch {
            row: 1,
            probe: RigidMotionProbe::Rotation(Axis::Z),
            actual: 4,
            expected: 6,
        },
    );
}

#[test]
fn unwrapped_chart_pairs_reversed_samples_and_repeated_native_ids() {
    // In a domain of period four, unwrap x = 1 to x = 5 across the x = 4 seam.
    let native = [
        sample([3, 0, 0], Axis::Y, true),
        sample([5, 0, 0], Axis::Y, false),
    ];
    let rows = [RigidMotionRow {
        target: sample([4, 0, 0], Axis::Y, false),
        terms: &[term(0, -3), term(1, 1), term(0, 2)],
    }];
    let denominator = NonZeroU64::new(2).unwrap();
    let checked = RigidMotionTransfer::check(
        RigidMotionChart::UnwrappedPeriodic,
        &native,
        denominator,
        &rows,
    )
    .unwrap();
    assert_eq!(checked.chart(), RigidMotionChart::UnwrappedPeriodic);

    let wrapped = [native[0], sample([1, 0, 0], Axis::Y, false)];
    assert_eq!(
        RigidMotionTransfer::check(checked.chart(), &wrapped, denominator, &rows).unwrap_err(),
        RigidMotionError::Mismatch {
            row: 0,
            probe: RigidMotionProbe::Rotation(Axis::Z),
            actual: 4,
            expected: 8,
        },
    );
}

#[test]
fn reports_translation_mismatch_and_invalid_reference() {
    let native = [sample([0; 3], Axis::X, false)];
    let chart = RigidMotionChart::Cartesian;
    let denominator = NonZeroU64::new(1).unwrap();
    let wrong_orientation = [RigidMotionRow {
        target: sample([0; 3], Axis::X, true),
        terms: &[term(0, 1)],
    }];
    assert_eq!(
        RigidMotionTransfer::check(chart, &native, denominator, &wrong_orientation).unwrap_err(),
        RigidMotionError::Mismatch {
            row: 0,
            probe: RigidMotionProbe::Translation(Axis::X),
            actual: 1,
            expected: -1,
        },
    );
    let bad_reference = [RigidMotionRow {
        target: native[0],
        terms: &[term(0, 1), term(1, 0)],
    }];
    assert_eq!(
        RigidMotionTransfer::check(chart, &native, denominator, &bad_reference).unwrap_err(),
        RigidMotionError::NativeIndex {
            row: 0,
            term: 1,
            native: 1
        },
    );
    RigidMotionTransfer::check(chart, &[], denominator, &[]).unwrap();
}

#[test]
fn rejects_mixing_any_distinct_translation_axes() {
    let axes = [Axis::X, Axis::Y, Axis::Z];
    for (source, source_axis) in axes.into_iter().enumerate() {
        let native = [sample([0; 3], source_axis, false)];
        for (target, target_axis) in axes.into_iter().enumerate() {
            if source == target {
                continue;
            }
            let rows = [RigidMotionRow {
                target: sample([0; 3], target_axis, false),
                terms: &[term(0, 1)],
            }];
            let (axis, actual, expected) = if source < target {
                (source_axis, 1, 0)
            } else {
                (target_axis, 0, 1)
            };
            assert_eq!(
                RigidMotionTransfer::check(
                    RigidMotionChart::Cartesian,
                    &native,
                    NonZeroU64::MIN,
                    &rows,
                )
                .unwrap_err(),
                RigidMotionError::Mismatch {
                    row: 0,
                    probe: RigidMotionProbe::Translation(axis),
                    actual,
                    expected,
                },
            );
        }
    }
}

#[test]
fn rotation_probes_measure_the_signed_cross_product() {
    let cases = [
        (Axis::X, [0, 0, 7], Axis::Y, 7),
        (Axis::X, [0, 5, 0], Axis::Z, -5),
        (Axis::Y, [0, 0, 7], Axis::X, -7),
        (Axis::Y, [3, 0, 0], Axis::Z, 3),
        (Axis::Z, [0, 5, 0], Axis::X, 5),
        (Axis::Z, [3, 0, 0], Axis::Y, -3),
    ];
    for (axis, position, rotation, expected) in cases {
        for reversed in [false, true] {
            let native = [sample([0; 3], axis, reversed)];
            let rows = [RigidMotionRow {
                target: sample(position, axis, reversed),
                terms: &[term(0, 1)],
            }];
            assert_eq!(
                RigidMotionTransfer::check(
                    RigidMotionChart::Cartesian,
                    &native,
                    NonZeroU64::MIN,
                    &rows
                )
                .unwrap_err(),
                RigidMotionError::Mismatch {
                    row: 0,
                    probe: RigidMotionProbe::Rotation(rotation),
                    actual: 0,
                    expected: if reversed { -expected } else { expected },
                },
            );
        }
    }
}

#[test]
fn widest_products_fit_and_running_overflow_refuses() {
    let native = [sample([i64::MIN, 0, 0], Axis::Y, true)];
    let chart = RigidMotionChart::Cartesian;
    let widest = [RigidMotionRow {
        target: native[0],
        terms: &[term(0, i64::MAX), term(0, i64::MAX), term(0, 1)],
    }];
    RigidMotionTransfer::check(chart, &native, NonZeroU64::MAX, &widest).unwrap();

    let native = [sample([i64::MIN, 0, 0], Axis::Y, false)];
    let low = term(0, i64::MIN);
    let high = term(0, i64::MAX);
    // The weights add to one. The first two products in this order
    // each contribute 2^126 to the rotation numerator.
    let overflow = [RigidMotionRow {
        target: native[0],
        terms: &[low, low, high, high, term(0, 3)],
    }];
    assert_eq!(
        RigidMotionTransfer::check(chart, &native, NonZeroU64::MIN, &overflow).unwrap_err(),
        RigidMotionError::ArithmeticRange {
            row: 0,
            term: 1,
            probe: RigidMotionProbe::Rotation(Axis::Z),
        },
    );
    let reordered = [RigidMotionRow {
        target: native[0],
        terms: &[low, high, low, high, term(0, 3)],
    }];
    RigidMotionTransfer::check(chart, &native, NonZeroU64::MIN, &reordered).unwrap();
}

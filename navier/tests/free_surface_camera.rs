#![cfg(feature = "simulation")]

use navier::free_surface::camera::{
    AffineBranch, CameraAdmissionError as Error, ClosedQ32, MAX_AFFINE_BRANCHES, Q32_ONE as Q,
    TimeWindow, admit,
};
use proptest::prelude::*;

const N: u128 = 1_u128 << 96;

fn point(value: i64) -> ClosedQ32 {
    ClosedQ32::new(value, value).unwrap()
}

fn branch(values: [i64; 6], time: u64, original: u32, retained: u32) -> AffineBranch {
    AffineBranch::new(values.map(point), time, original, retained)
}

fn identity(time: u64, original: u32, retained: u32) -> AffineBranch {
    branch([Q, 0, 0, Q, 0, 0], time, original, retained)
}

#[test]
fn exact_identity_reflection_and_half_scale() {
    for (values, expected) in [
        ([Q, 0, 0, Q, 0, 0], Q as u128),
        ([-Q, 0, 0, Q, Q, 0], Q as u128),
        ([Q / 2, 0, 0, Q / 2, 0, 0], 4 * Q as u128),
    ] {
        let input = branch(values, 7, 13, 9);
        let window = TimeWindow::new(7, 7).unwrap();
        let receipt = admit(window, &[input]).unwrap();
        assert_eq!(receipt.branch_count(), 1);
        assert_eq!(receipt.branch(0), Some(input));
        assert_eq!(receipt.branch(1), None);
        assert_eq!(receipt.branch(usize::MAX), None);
        assert_eq!(receipt.window(), window);
        assert_eq!(receipt.density_cap().raw_q32(), expected);
        assert_eq!(receipt.original_mass(), 13);
        assert_eq!(receipt.retained_mass(), 9);
        assert_eq!(receipt.omitted_mass(), 4);
    }
}

#[test]
fn off_diagonal_geometry_and_mixed_sign_extrema() {
    let quarter = Q / 4;
    let window = TimeWindow::new(0, 0).unwrap();
    for (values, expected) in [
        (
            [quarter, -quarter, quarter, quarter, quarter, 0],
            8 * Q as u128,
        ),
        (
            [-quarter, quarter, quarter, quarter, quarter, 0],
            8 * Q as u128,
        ),
        ([Q / 2, quarter, 0, Q / 2, 0, 0], 4 * Q as u128),
    ] {
        let input = branch(values, 0, 1, 1);
        let receipt = admit(window, &[input]).unwrap();
        assert_eq!(receipt.branch(0), Some(input));
        assert_eq!(receipt.density_cap().raw_q32(), expected);
    }
    let diagonal = ClosedQ32::new(quarter, 2 * quarter).unwrap();
    let mixed = ClosedQ32::new(-quarter / 2, quarter / 2).unwrap();
    let boxes = [
        diagonal,
        mixed,
        mixed,
        diagonal,
        point(quarter / 2),
        point(quarter / 2),
    ];
    let input = AffineBranch::new(boxes, 0, 1, 1);
    let receipt = admit(window, &[input]).unwrap();
    let floor = (quarter as u128).pow(2) - (quarter as u128 / 2).pow(2);
    assert_eq!(receipt.density_cap().raw_q32(), N.div_ceil(floor));
    for a in [quarter, 2 * quarter] {
        for b in [-quarter / 2, quarter / 2] {
            for c in [-quarter / 2, quarter / 2] {
                for d in [quarter, 2 * quarter] {
                    let determinant = (i128::from(a) * i128::from(d)
                        - i128::from(b) * i128::from(c))
                    .unsigned_abs();
                    assert!(receipt.density_cap().raw_q32() >= N.div_ceil(determinant));
                }
            }
        }
    }
}

#[test]
fn determinant_and_chart_refusals_are_distinct() {
    let window = TimeWindow::new(0, u64::MAX).unwrap();
    assert_eq!(
        admit(window, &[branch([0; 6], 0, 1, 1)]),
        Err(Error::DeterminantUncertified { branch_index: 0 })
    );
    let mut crossing = identity(0, 1, 1).coefficients();
    crossing[0] = ClosedQ32::new(-1, Q).unwrap();
    assert_eq!(
        admit(window, &[AffineBranch::new(crossing, 0, 1, 1)]),
        Err(Error::DeterminantUncertified { branch_index: 0 })
    );
    assert_eq!(
        admit(window, &[branch([Q, 0, 0, Q, 1, 0], 0, 1, 1)]),
        Err(Error::ChartUncertified { branch_index: 0 })
    );
    assert_eq!(
        admit(window, &[branch([-Q, 0, 0, Q, 0, 0], 0, 1, 1)]),
        Err(Error::ChartUncertified { branch_index: 0 })
    );
    assert_eq!(
        admit(window, &[branch([0; 6], 0, 1, 1), identity(0, 1, 1)]),
        Err(Error::DeterminantUncertified { branch_index: 0 })
    );
    assert_eq!(
        admit(
            window,
            &[
                identity(0, 1, 1),
                identity(0, 1, 2),
                branch([0; 6], 0, 1, 1)
            ]
        ),
        Err(Error::RetentionExceedsOriginal { branch_index: 1 })
    );
}

#[test]
fn representation_and_time_endpoints_are_exact() {
    for (lo, hi) in [
        (i64::MIN, 0),
        (0, i64::MAX),
        (1, 0),
        (-Q - 1, 0),
        (0, Q + 1),
    ] {
        assert_eq!(ClosedQ32::new(lo, hi), Err(Error::InvalidCoefficient));
    }
    let endpoints = ClosedQ32::new(-Q, Q).unwrap();
    assert_eq!(endpoints.lower_q32(), -Q);
    assert_eq!(endpoints.upper_q32(), Q);
    assert_eq!(TimeWindow::new(1, 0), Err(Error::InvalidTimeWindow));
    let window = TimeWindow::new(1, u64::MAX - 1).unwrap();
    assert_eq!(window.first_q32(), 1);
    assert_eq!(window.last_q32(), u64::MAX - 1);
    assert!(admit(window, &[identity(1, 1, 1), identity(u64::MAX - 1, 1, 1)]).is_ok());
    for time in [0, u64::MAX] {
        assert_eq!(
            admit(window, &[identity(time, 1, 1)]),
            Err(Error::TimeOutsideWindow { branch_index: 0 })
        );
    }
}

#[test]
fn zero_original_skips_only_geometry() {
    let window = TimeWindow::new(5, 5).unwrap();
    let singular = branch([Q; 6], 5, 0, 0);
    let input = [singular, identity(5, 3, 0)];
    let receipt = admit(window, &input).unwrap();
    assert_eq!(receipt.branch(0), Some(singular));
    assert_eq!(receipt.original_mass(), 3);
    assert_eq!(receipt.retained_mass(), 0);
    assert_eq!(receipt.omitted_mass(), 3);
    assert_eq!(receipt.density_cap().raw_q32(), Q as u128);
    assert_eq!(
        admit(window, &[branch([0; 6], 5, 1, 0)]),
        Err(Error::DeterminantUncertified { branch_index: 0 })
    );
    assert_eq!(
        admit(window, &[identity(5, 1, 1), branch([0; 6], 4, 0, 0)]),
        Err(Error::TimeOutsideWindow { branch_index: 1 })
    );
    assert_eq!(
        admit(window, &[identity(5, 1, 1), branch([0; 6], 5, 0, 1)]),
        Err(Error::RetentionExceedsOriginal { branch_index: 1 })
    );
    assert_eq!(admit(window, &[singular]), Err(Error::ZeroOriginalMass));
    assert_eq!(admit(window, &[]), Err(Error::ZeroOriginalMass));
}

#[test]
fn repeated_atoms_preserve_original_mass_and_order() {
    let window = TimeWindow::new(0, 10).unwrap();
    let inputs = [identity(3, 7, 2), identity(3, 11, 9), identity(3, 5, 0)];
    let receipt = admit(window, &inputs).unwrap();
    for (index, input) in inputs.iter().enumerate() {
        assert_eq!(receipt.branch(index), Some(*input));
        assert_eq!(input.time_q32(), 3);
    }
    assert_eq!(receipt.original_mass(), 23);
    assert_eq!(receipt.retained_mass(), 11);
    assert_eq!(receipt.omitted_mass(), 12);
}

#[test]
fn upward_density_rounding_and_maximum_are_exact() {
    let window = TimeWindow::new(0, 0).unwrap();
    let nearly_one = branch([Q - 1, 0, 0, Q, 0, 0], 0, 1, 1);
    assert_eq!(
        admit(window, &[nearly_one])
            .unwrap()
            .density_cap()
            .raw_q32(),
        Q as u128 + 2
    );
    let tiny = branch([1, 0, 0, 1, 0, 0], 0, 1, 1);
    assert_eq!(
        admit(window, &[identity(0, 1, 1), tiny])
            .unwrap()
            .density_cap()
            .raw_q32(),
        N
    );
    let maximum = [identity(0, u32::MAX, u32::MAX); MAX_AFFINE_BRANCHES];
    let receipt = admit(window, &maximum).unwrap();
    assert_eq!(
        receipt.original_mass(),
        MAX_AFFINE_BRANCHES as u64 * u64::from(u32::MAX)
    );
    assert_eq!(receipt.original_mass(), receipt.retained_mass());
    assert_eq!(receipt.omitted_mass(), 0);
    assert_eq!(
        admit(window, &[identity(0, 1, 1); MAX_AFFINE_BRANCHES + 1]),
        Err(Error::WorkLimit)
    );
}

proptest! {
    #[test]
    fn diagonal_choices_have_the_independent_exact_cap(
        a in 1_i64..=Q, d in 1_i64..=Q,
        reflect_x in any::<bool>(), reflect_y in any::<bool>(),
        original in 1_u32..=u32::MAX, retained_fraction in any::<u32>(),
        time in any::<u64>(),
    ) {
        let values = [if reflect_x { -a } else { a }, 0, 0,
            if reflect_y { -d } else { d }, if reflect_x { a } else { 0 },
            if reflect_y { d } else { 0 }];
        let retained = retained_fraction.min(original);
        let input = branch(values, time, original, retained);
        let receipt = admit(TimeWindow::new(time, time).unwrap(), &[input]).unwrap();
        let determinant = (i128::from(values[0]) * i128::from(values[3])).unsigned_abs();
        let cap = receipt.density_cap().raw_q32();
        prop_assert!(cap * determinant >= N);
        prop_assert!((cap - 1) * determinant < N);
        prop_assert_eq!(receipt.branch(0), Some(input));
        prop_assert_eq!(receipt.original_mass(), u64::from(original));
        prop_assert_eq!(receipt.retained_mass(), u64::from(retained));
        prop_assert_eq!(receipt.original_mass(), receipt.retained_mass() + receipt.omitted_mass());
    }

    #[test]
    fn diagonal_boxes_enclose_all_endpoint_selections(
        a0 in 1_i64..=Q, a1 in 1_i64..=Q, d0 in 1_i64..=Q, d1 in 1_i64..=Q,
    ) {
        let a = ClosedQ32::new(a0.min(a1), a0.max(a1)).unwrap();
        let d = ClosedQ32::new(d0.min(d1), d0.max(d1)).unwrap();
        let input = AffineBranch::new([a, point(0), point(0), d, point(0), point(0)], 0, 1, 1);
        let cap = admit(TimeWindow::new(0, 0).unwrap(), &[input]).unwrap().density_cap().raw_q32();
        for x in [a0, a1] {
            for y in [d0, d1] {
                prop_assert!(cap >= N.div_ceil(x as u128 * y as u128));
            }
        }
    }
}

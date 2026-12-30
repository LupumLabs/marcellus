//! Public affine motion admission and exact refusal controls.

use std::num::NonZeroU16;

use max::mesh::{TetrahedronMotion, TetrahedronMotionError, TickTetrahedron};

const UNIT: TickTetrahedron = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]];

fn grid(count: u16) -> NonZeroU16 {
    NonZeroU16::new(count).expect("nonzero test grid")
}

#[test]
fn retains_the_ordered_endpoints_for_either_orientation() {
    let mut start = UNIT;
    let mut end = [[2, 3, 4], [4, 3, 4], [2, 6, 4], [2, 3, 8]];
    for _ in 0..2 {
        let motion = TetrahedronMotion::new(start, end, grid(1)).unwrap();
        assert_eq!(motion.start(), &start);
        assert_eq!(motion.end(), &end);
        assert_eq!(motion.subdivisions(), grid(1));
        start.swap(1, 2);
        end.swap(1, 2);
    }
}

#[test]
fn finer_grid_certifies_the_quarter_turn() {
    // At time t the signed determinant is (1-t)^2 + t^2.
    let end = [[0, 0, 0], [0, 1, 0], [-1, 0, 0], [0, 0, 1]];
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(1)),
        Err(TetrahedronMotionError::UncertifiedInterval { interval: 0 })
    );
    assert!(TetrahedronMotion::new(UNIT, end, grid(2)).is_ok());
}

#[test]
fn rejects_inversion_between_positive_start_midpoint_and_end() {
    let start = [[0, 0, 0], [2, 1, 1], [4, 4, 8], [6, 9, 27]];
    let end = [[0, 0, 0], [-4, -3, 1], [-8, -12, 8], [-12, -27, 27]];
    assert_eq!(
        TetrahedronMotion::new(start, end, grid(2)),
        Err(TetrahedronMotionError::UncertifiedInterval { interval: 0 })
    );
    for count in 1..=24 {
        assert!(TetrahedronMotion::new(start, end, grid(count)).is_err());
    }
}

#[test]
fn rejects_inversion_with_only_the_final_mixed_sign_reversed() {
    let end = [[0, 0, 0], [1, 3, 0], [3, 1, 1], [3, 0, 1]];
    // Both endpoint determinants and the first five mixed determinants are 1.
    // The final mixed determinant is -8 and the midpoint determinant is -1/8.
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(1)),
        Err(TetrahedronMotionError::UncertifiedInterval { interval: 0 })
    );
}

#[test]
fn detects_a_touch_without_a_sign_change() {
    let end = [[0, 0, 0], [-1, 0, 0], [0, -1, 0], [0, 0, 1]];
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(2)),
        Err(TetrahedronMotionError::OrientationAtGridPoint { point: 1 })
    );
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(3)),
        Err(TetrahedronMotionError::UncertifiedInterval { interval: 1 })
    );
}

#[test]
fn checks_endpoints_before_interior_intervals() {
    let mut end = UNIT;
    end.swap(1, 2);
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(3)),
        Err(TetrahedronMotionError::OrientationAtGridPoint { point: 3 })
    );
    end[1] = end[2];
    assert_eq!(
        TetrahedronMotion::new(UNIT, end, grid(3)),
        Err(TetrahedronMotionError::OrientationAtGridPoint { point: 3 })
    );
    assert_eq!(
        TetrahedronMotion::new(end, UNIT, grid(3)),
        Err(TetrahedronMotionError::DegenerateStart)
    );
}

#[test]
fn covers_the_full_tick_and_grid_ranges() {
    let low = i16::MIN;
    let high = i16::MAX;
    let vertices = [
        [low, low, low],
        [high, low, low],
        [low, high, low],
        [low, low, high],
    ];
    assert!(TetrahedronMotion::new(vertices, vertices, grid(u16::MAX)).is_ok());
}

#[test]
fn a_strictly_oriented_shear_can_exceed_the_grid_limit() {
    let start = [[0, 0, 0], [1, 0, 0], [0, 3, 1], [1, -1, 0]];
    let end = [[0, 0, 0], [1, 0, 32767], [0, 3, 1], [1, -1, 32767]];
    // The mixed determinant is 1 + 98301 * (time_3 - time_1).
    assert_eq!(
        TetrahedronMotion::new(start, end, grid(u16::MAX)),
        Err(TetrahedronMotionError::UncertifiedInterval { interval: 0 })
    );
}

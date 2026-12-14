use super::checked_sign;

#[test]
fn checked_square_distinguishes_resolved_and_touching_intervals() {
    assert_eq!(checked_sign(2, 4, 6, 8), Some(1));
    assert_eq!(checked_sign(-2, -4, 6, 8), Some(-1));
    assert_eq!(checked_sign(1, 0, 4, 4), Some(0));
    assert_eq!(checked_sign(-1, 0, 4, 4), Some(0));
    assert_eq!(checked_sign(0, 0, 1, 1), Some(0));
    assert_eq!(checked_sign(0, 0, i128::MAX, 0), Some(2));
}

#[test]
fn each_checked_arithmetic_boundary_refuses() {
    assert_eq!(checked_sign(0, 0, -1, 0), None);
    assert_eq!(checked_sign(i128::MAX, 0, 0, 0), None);
    assert_eq!(checked_sign(i128::MAX / 4, 4, 0, 0), None);
    assert_eq!(checked_sign(i128::MAX / 4, 0, 1, 1), None);
    assert_eq!(checked_sign(1, 0, i128::MAX, i128::MAX), None);
    assert_eq!(checked_sign(i128::MAX / 4, 0, 0, i128::MAX), Some(1));
}

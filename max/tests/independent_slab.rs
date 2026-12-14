//! Exact native moment and signed action controls for the independent slabs.

#[path = "../verification/independent_slab.rs"]
mod independent_slab;

use independent_slab::{emit_height_dependent_row, emit_row};

#[test]
fn each_owner_selection_has_the_exact_two_column_row() {
    let expected = [
        (false, false, (0, 1), (0, 1)),
        (true, false, (7, 8), (-3, 28)),
        (false, true, (7, 8), (-9, 14)),
        (true, true, (7, 4), (-3, 4)),
    ];
    for (left, right, (a_top, a_bottom), (b_top, b_bottom)) in expected {
        let (denominator, a_numerator, b_numerator) = emit_row(left, right);
        assert_eq!(denominator, 336);
        assert_eq!(a_numerator * a_bottom, denominator * a_top);
        assert_eq!(b_numerator * b_bottom, denominator * b_top);
    }
}

#[test]
fn signed_work_agrees_in_both_action_orders() {
    let current = -4_i64;
    let field = [2_i64, -7];
    for (left, right, work) in [
        (false, false, 0),
        (true, false, -10),
        (false, true, -25),
        (true, true, -35),
    ] {
        let (denominator, a_numerator, b_numerator) = emit_row(left, right);
        let a = i64::from(a_numerator);
        let b = i64::from(b_numerator);
        let voltage = a * field[0] + b * field[1];
        let weak_load = [a * current, b * current];
        let expected = work * i64::from(denominator);
        assert_eq!(current * voltage, expected);
        assert_eq!(weak_load[0] * field[0] + weak_load[1] * field[1], expected);
    }
}

#[test]
fn each_owner_selection_has_the_exact_height_dependent_row() {
    for (left, right, a, b) in [
        (false, false, 0, 0),
        (true, false, 42, -11),
        (false, true, 42, -7),
        (true, true, 84, -18),
    ] {
        assert_eq!(emit_height_dependent_row(left, right), (48, a, b));
    }
}

#[test]
fn signed_height_dependent_work_agrees_in_both_action_orders() {
    let current = -4_i64;
    let field = [2_i64, -7];
    for (left, right, work_numerator) in [
        (false, false, 0),
        (true, false, -161),
        (false, true, -133),
        (true, true, -294),
    ] {
        let (denominator, a_numerator, b_numerator) = emit_height_dependent_row(left, right);
        let a = i64::from(a_numerator);
        let b = i64::from(b_numerator);
        let voltage = a * field[0] + b * field[1];
        let weak_load = [a * current, b * current];
        // The exact work is work_numerator / 12 in both orders.
        let expected = work_numerator * i64::from(denominator);
        assert_eq!(12 * current * voltage, expected);
        assert_eq!(
            12 * (weak_load[0] * field[0] + weak_load[1] * field[1]),
            expected
        );
    }
}

//! Exact two-coordinate rows for the independent curved slab fixture.
#![forbid(unsafe_code)]

/// Returns the common denominator and the numerators for field coordinates
/// `a` and `b` on the selected physical halves, in that order.
pub fn emit_row(keep_left: bool, keep_right: bool) -> (i32, i32, i32) {
    let denominator = 336_i32;
    let half_denominator = denominator / 2;
    // With u = |x|, the overlap width on either half is 1 - u^3 / 2.
    // Integrate 1, u^2 and u^3 against that width, scaled by the denominator.
    let constant_moment = denominator - half_denominator / 4;
    let square_moment = denominator / 3 - half_denominator / 6;
    let cubic_magnitude = denominator / 4 - half_denominator / 7;

    let left = if keep_left { 1 } else { 0 };
    let right = if keep_right { 1 } else { 0 };
    let count = left + right;
    let cubic_balance = right - left;
    let a_numerator = constant_moment * count;
    // The cubic moment changes sign on the left. Both scaled moments are even,
    // so the factor -3/2 in the density gives an exact integer numerator.
    let b_numerator = -3 * (square_moment * count + cubic_magnitude * cubic_balance) / 2;
    (denominator, a_numerator, b_numerator)
}

/// Returns the denominator and the numerators for `(a, 0, b * t_X)` in the
/// field reference coordinates, restricted to the selected physical halves.
pub fn emit_height_dependent_row(keep_left: bool, keep_right: bool) -> (i32, i32, i32) {
    let denominator = 48_i32;
    // Integrating the overlap width on each half gives 7/8.
    let constant_moment = denominator - denominator / 8;
    // Integrating out t_X gives -3*x^2/4 + 3*x^8/16 on the left and
    // -3*x^2/4 + 3*x^5/4 - 3*x^8/16 on the right. The integrated term
    // magnitudes are 1/4, 1/8, and 1/48 for degrees 2, 5, and 8.
    let square_moment = denominator / 4;
    let fifth_moment = denominator / 8;
    let eighth_moment = denominator / 48;
    let left_moment = eighth_moment - square_moment;
    let right_moment = fifth_moment - square_moment - eighth_moment;

    let left = if keep_left { 1 } else { 0 };
    let right = if keep_right { 1 } else { 0 };
    let a_numerator = constant_moment * (left + right);
    let b_numerator = left_moment * left + right_moment * right;
    (denominator, a_numerator, b_numerator)
}

//! Integer data for the centered quarter-period footprint.

pub(crate) const PI_LOWER_NUMERATOR: i128 = 314_159_265_358_979_323_846;
pub(crate) const PI_UPPER_NUMERATOR: i128 = 314_159_265_358_979_323_847;
pub(crate) const PI_DENOMINATOR: i128 = 100_000_000_000_000_000_000;

/// The normalized axis multiplier is (a + b sqrt(2)) / (denominator * pi^power).
pub(crate) fn axis_weight(index: i32) -> (u32, i32, i32, i64) {
    let index = i64::from(index);
    let n = if index < 0 { -index } else { index };
    if n == 0 {
        return (0, 1, 0, 1);
    }
    // The sine numerator is 4 sin(n pi / 4). The multiplier is even in n.
    let (a, b) = match n % 8 {
        1 | 3 => (0, 2),
        2 => (4, 0),
        5 | 7 => (0, -2),
        6 => (-4, 0),
        _ => (0, 0),
    };
    (1, a, b, n)
}

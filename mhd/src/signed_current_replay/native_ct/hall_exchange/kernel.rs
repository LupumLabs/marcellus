//! Integer contractions and enclosures shared by replay and extraction.

pub(super) fn checkpoint(x0: i16, x1: i16, x2: i16, y0: i16, y1: i16, y2: i16) -> (i64, i64, i64) {
    let x0 = x0 as i64;
    let x1 = x1 as i64;
    let x2 = x2 as i64;
    let y0 = y0 as i64;
    let y1 = y1 as i64;
    let y2 = y2 as i64;
    let mass = x0 * x0 + x1 * x1 + x2 * x2 + y0 * y0 + y1 * y1 + y2 * y2;
    let a = (x0 * x0 - x2 * x2) + 2 * x1 * (x2 - x0) + (y0 * y0 - y2 * y2) + 2 * y1 * (y2 - y0);
    let b = 2 * (x0 * (y2 - y1) + x1 * (y0 - y2) + x2 * (y1 - y0));
    (mass, a, b)
}

pub(super) fn native_numerators(a: i64, b: i64) -> (i128, i128) {
    let a = a as i128;
    let b = b as i128;
    // Outward bounds on sin(1/2) and cos(1/2) − 1, in millionths.
    let (s_lower, s_upper) = if a < 0 {
        (479_426, 479_425)
    } else {
        (479_425, 479_426)
    };
    let (c_lower, c_upper) = if b < 0 {
        (-122_417, -122_418)
    } else {
        (-122_418, -122_417)
    };
    (a * s_lower + b * c_lower, a * s_upper + b * c_upper)
}

pub(super) fn midpoint_numerator(a: i64, b: i64) -> i128 {
    2528 * a as i128 - 512 * b as i128
}

pub(super) fn native_record_fits(candidate: i32, tolerance: u32) -> bool {
    let candidate = candidate as i64;
    let bias = if candidate < 0 { -candidate } else { candidate };
    // The sharp radius is strictly above 428516 and at most 428517 millionths.
    tolerance as i64 - bias >= 428_517
}

//! Extracted integer operations for the fixed restart observation replay.

/// Relation between a heat interval and a closed candidate tolerance band.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The band contains the entire interval, including both edges.
    Certified,
    /// The interval lies strictly to one side of the band.
    DefinitelyOutside,
    /// The interval meets the band and extends outside it.
    Unresolved,
}

pub(super) fn meter_contains(m: i16, scale: u16, slack: u32) -> bool {
    let m = m as i64;
    let scale = scale as i64;
    let slack = slack as i64;
    let squared = m * m;
    let scale_squared = scale * scale;
    let lower = scale_squared - slack;
    let upper = scale_squared + slack;
    lower <= squared && squared <= upper
}

pub(super) fn owner_heat(z0: i16, z1: i16, z2: i16) -> i64 {
    let z0 = z0 as i64;
    let z1 = z1 as i64;
    let z2 = z2 as i64;
    let d01 = z0 - z1;
    let d12 = z1 - z2;
    let d20 = z2 - z0;
    d01 * d01 + d12 * d12 + d20 * d20
}

pub(super) fn bound_numerators(scale: u16, slack: u32) -> (i64, i64) {
    let scale = scale as i64;
    let upper_square = scale * scale + slack as i64;
    (8 * upper_square, 9 * upper_square)
}

pub(super) fn interval_verdict(lower: i64, upper: i64, candidate: i64, tolerance: u64) -> Verdict {
    let candidate = candidate as i128;
    let residual_lower = lower as i128 - candidate;
    let residual_upper = upper as i128 - candidate;
    let tolerance = tolerance as i128;
    let negative_tolerance = -tolerance;

    if negative_tolerance <= residual_lower && residual_upper <= tolerance {
        Verdict::Certified
    } else if residual_upper < negative_tolerance || tolerance < residual_lower {
        Verdict::DefinitelyOutside
    } else {
        Verdict::Unresolved
    }
}

pub(super) fn shared_record(p0: i32, p1: i32, q0: i32, q1: i32, radius: u32) -> bool {
    let first = p0 as i64 - q0 as i64;
    let second = p1 as i64 - q1 as i64;
    let total = first + second;
    let lower = if first < 0 { first } else { 0 };
    let lower = if total < lower { total } else { lower };
    let upper = if first > 0 { first } else { 0 };
    let upper = if total > upper { total } else { upper };
    upper - lower <= 4 * radius as i64
}

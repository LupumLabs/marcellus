//! Bounded integer arithmetic for the native Hall streaming producer.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SlabWords {
    pub(super) center: i128,
    pub(super) quadrature: u64,
}

// Both divisors are positive. Rust's signed division truncates toward zero.
fn floor_div(n: i128, d: i128) -> i128 {
    let q = n / d;
    if n % d < 0 { q - 1 } else { q }
}

fn ceil_div(n: i128, d: i128) -> i128 {
    let q = n / d;
    if n % d > 0 { q + 1 } else { q }
}

/// Integrate a whole-slab enclosure in helicity words per clock unit.
#[allow(clippy::question_mark)] // Keep Option's control flow explicit for extraction.
pub(super) fn slab_words(
    lower: i64,
    upper: i64,
    ticks: u64,
    ticks_per_unit: u32,
) -> Option<SlabWords> {
    if lower > upper || ticks == 0 || ticks_per_unit == 0 {
        return None;
    }
    // An i64 times a u64 fits in i128, including both signed limits.
    let d = ticks_per_unit as i128;
    let lo = floor_div(lower as i128 * ticks as i128, d);
    let hi = ceil_div(upper as i128 * ticks as i128, d);
    let Some(width) = hi.checked_sub(lo) else {
        return None;
    };
    let half = width / 2;
    let quadrature = width - half;
    if quadrature > 0xffff_ffff_ffff_ffff_i128 {
        return None;
    }
    Some(SlabWords {
        center: lo + half,
        quadrature: quadrature as u64,
    })
}

#[allow(clippy::question_mark)]
fn square_times(value: u128, factor: u128) -> Option<u128> {
    let Some(square) = value.checked_mul(value) else {
        return None;
    };
    square.checked_mul(factor)
}

// The quotient can be u128::MAX only when the remainder is zero.
#[allow(clippy::manual_is_multiple_of)] // Extract the scalar remainder operation.
fn ceil_ratio(n: u128, d: u128) -> u128 {
    let q = n / d;
    if n % d == 0 { q } else { q + 1 }
}

/// Ceiling of the squared omitted-mode bound in helicity words.
/// L, F and B have common positive denominator `scale`. K = k_num/k_den.
#[allow(clippy::too_many_arguments, clippy::question_mark)]
pub(super) fn tail_square_threshold(
    l: u32,
    f: u32,
    b: u32,
    scale: u32,
    k_num: u32,
    k_den: u32,
    ticks: u64,
    ticks_per_unit: u32,
    helicity_den: u64,
) -> Option<u128> {
    if scale == 0
        || k_num == 0
        || k_den == 0
        || ticks == 0
        || ticks_per_unit == 0
        || helicity_den == 0
    {
        return None;
    }
    if l == 0 || f == 0 || b == 0 {
        return Some(0);
    }
    // (2 D L F / K)^2 * dt * B, with L=l/S, F=f/S, B=b/S.
    // Each unchecked product below has at most 96 significant bits.
    let coefficients = l as u128 * f as u128 * k_den as u128;
    let Some(gain) = (2 * helicity_den as u128).checked_mul(coefficients) else {
        return None;
    };
    let Some(numerator) = square_times(gain, ticks as u128 * b as u128) else {
        return None;
    };
    let s = scale as u128;
    let Some(denominator) = square_times(s * s * k_num as u128, ticks_per_unit as u128 * s) else {
        return None;
    };
    Some(ceil_ratio(numerator, denominator))
}

/// Check the proposed radius against the squared threshold without overflow.
pub(super) fn covers_radius(threshold: u128, radius: u64) -> bool {
    let r = radius as u128;
    r * r >= threshold
}

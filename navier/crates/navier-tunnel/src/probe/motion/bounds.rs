//! Outward-rounded bounds for affine flights and the represented clock.

use crate::grid::precision::{Compensated, SUBNORMAL_SCALE};

#[derive(Clone, Copy)]
struct Interval {
    lower: f64,
    upper: f64,
}

impl Interval {
    fn point(value: f64) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    fn enclose(value: Compensated) -> Self {
        let rounded = value.rounded();
        let residual = value.residual();
        Self {
            lower: if residual < 0.0 {
                rounded.next_down()
            } else {
                rounded
            },
            upper: if residual > 0.0 {
                rounded.next_up()
            } else {
                rounded
            },
        }
    }

    fn enclose_rate(value: Compensated) -> Self {
        let rounded = value.rounded();
        if rounded <= f64::MIN_POSITIVE {
            // A subnormal endpoint rate can lose its entire residual.
            return Self {
                lower: rounded.next_down(),
                upper: rounded.next_up(),
            };
        }
        Self::enclose(value)
    }

    fn add(self, rhs: Self) -> Self {
        Self {
            lower: (self.lower + rhs.lower).next_down(),
            upper: (self.upper + rhs.upper).next_up(),
        }
    }

    fn sub(self, rhs: Self) -> Self {
        Self {
            lower: (self.lower - rhs.upper).next_down(),
            upper: (self.upper - rhs.lower).next_up(),
        }
    }

    // These two operations are used only with nonnegative operands and
    // strictly positive divisors. Clip an outward-rounded zero to zero.
    fn multiply(self, rhs: Self) -> Self {
        Self {
            lower: (self.lower * rhs.lower).next_down().max(0.0),
            upper: (self.upper * rhs.upper).next_up(),
        }
    }

    fn divide(self, rhs: Self) -> Self {
        Self {
            lower: (self.lower / rhs.upper).next_down().max(0.0),
            upper: (self.upper / rhs.lower).next_up(),
        }
    }
}

/// Bounds atanh(z)/z for 0 <= z <= 1/3. After 18 terms the remainder
/// is at most (z*z)^18 / (37 * (1 - z*z)), so the tail coefficient is < 1.
fn atanh_ratio(z: Interval) -> Interval {
    let square = z.multiply(z);
    let mut sum = Interval {
        lower: 0.0,
        upper: 1.0,
    };
    for i in (0..18).rev() {
        let odd = Interval::point(f64::from(2 * i + 1));
        let coefficient = Interval::point(1.0).divide(odd);
        sum = coefficient.add(square.multiply(sum));
    }
    sum
}

fn binary_parts(value: f64) -> (f64, i32) {
    if value.is_subnormal() {
        let (mantissa, exponent) = binary_parts(value * 4_503_599_627_370_496.0);
        return (mantissa, exponent - 52);
    }
    let bits = value.to_bits();
    let exponent = ((bits >> 52) as i32) - 1023;
    let mantissa = f64::from_bits((bits & ((1 << 52) - 1)) | 1.0_f64.to_bits());
    (mantissa, exponent)
}

fn log_mantissa(mantissa: f64) -> Interval {
    if mantissa == 1.0 {
        return Interval::point(0.0);
    }
    let m = Interval::point(mantissa);
    let one = Interval::point(1.0);
    let z = m.sub(one).divide(m.add(one));
    Interval::point(2.0).multiply(z).multiply(atanh_ratio(z))
}

fn log_ratio(high: f64, low: f64) -> Interval {
    let (hi_m, hi_e) = binary_parts(high);
    let (lo_m, lo_e) = binary_parts(low);
    let log_two = Interval {
        lower: core::f64::consts::LN_2.next_down(),
        upper: core::f64::consts::LN_2.next_up(),
    };
    Interval::point(f64::from(hi_e - lo_e))
        .multiply(log_two)
        .add(log_mantissa(hi_m))
        .sub(log_mantissa(lo_m))
}

fn travel_time(distance_m: f64, first: f64, last: f64) -> Interval {
    let distance = Interval::point(distance_m);
    let (low, high) = (first.min(last), first.max(last));
    if low == high {
        return distance.divide(Interval::point(high));
    }
    if 2.0 * low >= high {
        // The inverse logarithmic mean is atanh(z)/z divided by the
        // arithmetic mean. Scale by the larger speed to avoid overflow.
        let high = Interval::point(high);
        let one = Interval::point(1.0);
        let ratio = Interval::point(low).divide(high);
        let sum = one.add(ratio);
        let z = one.sub(ratio).divide(sum);
        let average_scaled = Interval::point(0.5).multiply(sum);
        distance
            .divide(high)
            .divide(average_scaled)
            .multiply(atanh_ratio(z))
    } else {
        let change = Interval::point(high).sub(Interval::point(low));
        distance.divide(change).multiply(log_ratio(high, low))
    }
}

/// Enclose the time for this cell span independently of the platform `ln`,
/// including the represented low words of the distance and endpoint rates.
pub(super) fn flight_error(
    mut distance_m: Compensated,
    first: Compensated,
    last: Compensated,
    mut speed_scale_m_s: f64,
    estimated_s: Compensated,
) -> f64 {
    if speed_scale_m_s < 1.0
        && distance_m.rounded() / first.rounded().max(last.rounded()) < f64::MIN_POSITIVE
    {
        distance_m = distance_m.scaled_by(SUBNORMAL_SCALE);
        speed_scale_m_s *= SUBNORMAL_SCALE;
    }
    let distance = Interval::enclose(distance_m);
    let first = Interval::enclose_rate(first);
    let last = Interval::enclose_rate(last);
    if distance.lower < 0.0 || first.lower <= 0.0 || last.lower <= 0.0 {
        return f64::INFINITY;
    }
    let scale = Interval::point(speed_scale_m_s);
    // The integral of the reciprocal speed decreases as either positive
    // endpoint speed increases. The distance scales it linearly.
    let lower = travel_time(distance.lower, first.upper, last.upper)
        .divide(scale)
        .lower;
    let upper = travel_time(distance.upper, first.lower, last.lower)
        .divide(scale)
        .upper;
    let estimated = Interval::enclose(estimated_s);
    if !upper.is_finite() || !lower.is_finite() {
        return f64::INFINITY;
    }
    (estimated.upper - lower)
        .max(upper - estimated.lower)
        .max(0.0)
        .next_up()
}

/// Sum a fixed number of binary64 terms without dropping cancelled low bits.
/// The last nonzero component gives the sign of the nonoverlapping expansion.
pub(super) fn exact_sum<const N: usize>(terms: [f64; N]) -> (f64, f64) {
    let mut expansion = [0.0; N];
    let mut len = 0;
    for mut term in terms.into_iter().filter(|&term| term != 0.0) {
        let mut next = 0;
        for i in 0..len {
            let sum = Compensated::sum(term, expansion[i]);
            term = sum.rounded();
            if !term.is_finite() || !sum.residual().is_finite() {
                return (f64::NAN, f64::INFINITY);
            }
            if sum.residual() != 0.0 {
                expansion[next] = sum.residual();
                next += 1;
            }
        }
        if term != 0.0 {
            expansion[next] = term;
            next += 1;
        }
        len = next;
    }
    let sign = expansion[..len].last().copied().unwrap_or(0.0);
    let magnitude = expansion[..len]
        .iter()
        .fold(0.0, |bound, term| add_upper(bound, term.abs()));
    (sign, magnitude)
}

pub(super) fn sum_error(a: Compensated, b: Compensated, sum: Compensated) -> f64 {
    exact_sum([
        a.rounded(),
        a.residual(),
        b.rounded(),
        b.residual(),
        -sum.rounded(),
        -sum.residual(),
    ])
    .1
}

pub(super) fn positive_sum_upper<const N: usize>(terms: [f64; N]) -> f64 {
    let (sign, magnitude) = exact_sum(terms);
    if sign <= 0.0 { 0.0 } else { magnitude }
}

/// One subnormal quantum encloses the unrepresented part of a rounded
/// product or of its FMA residual. Products on the binary64 lattice have
/// an exact two-word product and need no enclosure term.
pub(super) fn product_error(a: f64, b: f64) -> f64 {
    use crate::grid::precision::rounding::{MIN_EXPONENT, least_bit};
    if a != 0.0 && b != 0.0 && least_bit(a) + least_bit(b) < MIN_EXPONENT {
        f64::from_bits(1)
    } else {
        0.0
    }
}

pub(super) fn add_upper(a: f64, b: f64) -> f64 {
    if a == 0.0 {
        b
    } else if b == 0.0 {
        a
    } else {
        (a + b).next_up()
    }
}

pub(super) fn multiply_upper(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        0.0
    } else {
        (a * b).next_up()
    }
}

pub(super) fn divide_upper(a: f64, b: f64) -> f64 {
    if a == 0.0 { 0.0 } else { (a / b).next_up() }
}

pub(super) fn exp_upper(exponent: f64) -> f64 {
    if exponent == 0.0 {
        return 1.0;
    }
    if exponent.abs() <= 0.25 {
        // exp(x) * (1 - x) <= 1. This is tighter than a power-of-two
        // ceiling when many short flights propagate the same uncertainty.
        return (1.0 / (1.0 - exponent).next_down()).next_up();
    }
    let ln_two = core::f64::consts::LN_2;
    let denominator = if exponent < 0.0 {
        ln_two.next_up()
    } else {
        ln_two.next_down()
    };
    let power = (exponent / denominator).next_up().ceil();
    let coarse = if power > 1023.0 {
        f64::INFINITY
    } else if power >= -1022.0 {
        f64::from_bits(((power as i32 + 1023) as u64) << 52)
    } else {
        f64::from_bits(1 << (power.max(-1074.0) as i32 + 1074))
    };
    if exponent.abs() <= 1.0 {
        // Apply the same bound in four shorter intervals so that it
        // remains sharp close to an observation boundary.
        let quarter = exp_upper(exponent * 0.25);
        let half = multiply_upper(quarter, quarter);
        coarse.min(multiply_upper(half, half))
    } else {
        coarse
    }
}

/// Enclose exp(-x) from a rounded positive exponent. Keep the powers of two
/// separate through squaring so a positive attenuation cannot round to zero.
pub(super) fn decay_attenuation(exponent: f64) -> Option<[(f64, i32); 2]> {
    let endpoint = |mut exponent: f64, upper: bool| {
        if !exponent.is_finite() || exponent <= 0.0 {
            return None;
        }
        let mut halvings = 0;
        while exponent > 0.125 {
            exponent *= 0.5;
            halvings += 1;
        }
        // In exp(x) = 1 + x/1*(1 + x/2*(...)), the remaining
        // positive series factor is between 1 and 2 for x <= 1/8.
        let one = Interval::point(1.0);
        let x = Interval::point(exponent);
        let mut series = Interval {
            lower: 1.0,
            upper: 2.0,
        };
        for n in (1..=18).rev() {
            series = one.add(x.divide(Interval::point(f64::from(n))).multiply(series));
        }
        let base = one.divide(series);
        let mut factor = if upper { base.upper } else { base.lower };
        let mut power = 0_i32;
        for _ in 0..halvings {
            let square = factor * factor;
            factor = if upper {
                square.next_up()
            } else {
                square.next_down()
            };
            power = power.checked_mul(2)?;
            if factor < 0.5 {
                factor *= 2.0;
                power = power.checked_sub(1)?;
            }
        }
        Some((factor, power))
    };
    Some([
        endpoint(exponent.next_up(), false)?,
        endpoint(exponent.next_down(), true)?,
    ])
}

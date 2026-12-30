//! Absolute roundoff bounds for one circuit step, starting at the stored state.

use std::ops::{Add, Div, Mul, Sub};

#[derive(Clone, Copy, Debug)]
pub(super) struct Estimate {
    pub value: f64,
    radius: f64,
}

pub(super) fn exact(value: f64) -> Estimate {
    Estimate { value, radius: 0.0 }
}

/// Compare against sqrt(EPSILON) times a finite scale. Scaling the error
/// up by 2^26 is exact until overflow, which always exceeds the scale.
/// Scaling the limit down could round it up by half a subnormal unit.
pub(super) fn within_tolerance(error: f64, scale: f64) -> bool {
    scale.is_finite() && error.abs() * f64::from(1_u32 << 26) <= scale
}

impl Estimate {
    /// Both expressions must denote the same exact quantity. A second
    /// evaluation can avoid cancellation between correlated operands.
    pub fn tighten(self, other: Self) -> Self {
        let separation = (self.value - other.value).abs();
        let distance = if separation == 0.0 {
            0.0
        } else {
            separation.next_up()
        };
        Self {
            value: self.value,
            radius: self.radius.min(sum(distance, other.radius)),
        }
    }

    /// Retain half a significand at the requested scale. A zero scale
    /// admits only a certified zero.
    pub fn resolved(self, scale: f64) -> bool {
        within_tolerance(self.radius, scale)
    }
}

// Outward rounding for nonnegative bounds. Keep an exact zero exact.
fn sum(x: f64, y: f64) -> f64 {
    if x == 0.0 || y == 0.0 {
        x + y
    } else {
        (x + y).next_up()
    }
}

fn product(x: f64, y: f64) -> f64 {
    if x == 0.0 || y == 0.0 {
        0.0
    } else {
        (x * y).next_up()
    }
}

/// Bound |a b - c| with one rounding, including a residual lost to underflow.
fn discrepancy(a: f64, b: f64, c: f64) -> f64 {
    let residual = a.mul_add(b, -c).abs();
    // A binary64 product has at most 106 bits. Above this threshold
    // even its lowest bit is an integer multiple of the least subnormal.
    const SAFE: f64 = f64::MIN_POSITIVE * (1_u64 << 54) as f64;
    if residual == 0.0 && (a == 0.0 || b == 0.0 || c.abs() >= SAFE) {
        0.0
    } else {
        residual.next_up()
    }
}

impl Add for Estimate {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        let (x, y) = (self.value, rhs.value);
        let value = x + y;
        // Ordered FastTwoSum gives the exact residual of a finite sum.
        let tail = if x.abs() >= y.abs() {
            (x - value) + y
        } else {
            (y - value) + x
        };
        Self {
            value,
            radius: sum(sum(self.radius, rhs.radius), tail.abs()),
        }
    }
}

impl Sub for Estimate {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self.add(Self {
            value: -rhs.value,
            ..rhs
        })
    }
}

impl Mul for Estimate {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        let (x, y) = (self.value, rhs.value);
        let value = x * y;
        let linear = sum(product(x.abs(), rhs.radius), product(y.abs(), self.radius));
        let cross = product(self.radius, rhs.radius);
        Self {
            value,
            radius: sum(sum(linear, cross), discrepancy(x, y, value)),
        }
    }
}

impl Div for Estimate {
    type Output = Self;

    fn div(self, rhs: Self) -> Self {
        let value = self.value / rhs.value;
        // Bound |x - q y| for the computed quotient q, then divide by
        // a lower bound on the magnitude of the exact denominator.
        let residual = discrepancy(value, rhs.value, self.value);
        let numerator = sum(sum(residual, self.radius), product(value.abs(), rhs.radius));
        let floor = if rhs.radius == 0.0 {
            rhs.value.abs()
        } else {
            (rhs.value.abs() - rhs.radius).next_down()
        };
        let radius = if floor <= 0.0 {
            f64::INFINITY
        } else if numerator == 0.0 {
            0.0
        } else {
            (numerator / floor).next_up()
        };
        Self { value, radius }
    }
}

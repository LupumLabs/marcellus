use crate::LocalVelocityBounds;
use crate::grid::precision::{Compensated, rounding::least_bit};

#[derive(Clone, Copy, Debug)]
pub(super) struct Interval {
    pub(super) lower: f64,
    pub(super) upper: f64,
}

impl Interval {
    pub(super) const fn point(value: f64) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    pub(super) fn new(lower: f64, upper: f64) -> Option<Self> {
        (lower.is_finite() && upper.is_finite() && lower <= upper).then_some(Self { lower, upper })
    }

    pub(super) fn from_velocity_numerator(numerator: i128) -> Option<Self> {
        // Local velocity numerators fit this range, so the conversion back to
        // i128 cannot saturate. The denominator is exactly representable.
        if numerator.unsigned_abs() > u128::from(u64::MAX) {
            return None;
        }
        let rounded = numerator as f64;
        use core::cmp::Ordering;
        let numerator = match (rounded as i128).cmp(&numerator) {
            Ordering::Less => Self::new(rounded, rounded.next_up())?,
            Ordering::Equal => Self::point(rounded),
            Ordering::Greater => Self::new(rounded.next_down(), rounded)?,
        };
        numerator.div(Self::point(LocalVelocityBounds::DENOMINATOR as f64))
    }

    pub(super) fn endpoints(self) -> [f64; 2] {
        [self.lower, self.upper]
    }

    pub(super) fn hull(self, other: Self) -> Self {
        Self {
            lower: self.lower.min(other.lower),
            upper: self.upper.max(other.upper),
        }
    }

    pub(super) fn clip(self, lower: f64, upper: f64) -> Option<Self> {
        Self::new(self.lower.max(lower), self.upper.min(upper))
    }

    pub(super) fn neg(self) -> Self {
        Self {
            lower: -self.upper,
            upper: -self.lower,
        }
    }

    pub(super) fn magnitude(self) -> f64 {
        self.lower.abs().max(self.upper.abs())
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        let lower = Compensated::sum(self.lower, other.lower);
        let upper = Compensated::sum(self.upper, other.upper);
        Self::new(
            with_residual(lower.rounded(), lower.residual())?.lower,
            with_residual(upper.rounded(), upper.residual())?.upper,
        )
    }

    pub(super) fn sub(self, other: Self) -> Option<Self> {
        self.add(other.neg())
    }

    pub(super) fn mul(self, other: Self) -> Option<Self> {
        self.corners(other, product)
    }

    pub(super) fn div(self, other: Self) -> Option<Self> {
        if other.lower <= 0.0 && other.upper >= 0.0 {
            return None;
        }
        self.corners(other, quotient)
    }

    fn corners(self, other: Self, f: fn(f64, f64) -> Option<Self>) -> Option<Self> {
        let [a, b] = self.endpoints();
        let [c, d] = other.endpoints();
        Some(f(a, c)?.hull(f(a, d)?).hull(f(b, c)?).hull(f(b, d)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_third_just_after_the_cap_is_only_conditional() {
        let flow = AffineEnvelope::new([0.0, 1.0], [3.0, 3.0]).unwrap();
        // This binary64 value lies strictly below the exact root 1/3.
        let cap = f64::from_bits(0x3fd5_5555_5555_5555);
        assert_eq!(
            flow.root(0.0, 1.0, true, cap),
            Some(Some([cap, f64::INFINITY]))
        );
        assert_eq!(
            flow.root(0.0, 1.0, true, cap.next_up()),
            Some(Some([cap, cap.next_up()]))
        );
        assert_eq!(flow.root(1.0, 0.0, true, cap), None);
    }

    #[test]
    fn residual_underflow_cannot_publish_an_exact_product_or_quotient() {
        let least = f64::from_bits(1);
        let a = Interval::point(least);
        for result in [a.mul(Interval::point(0.5)), a.div(Interval::point(2.0))] {
            let out = result.unwrap();
            assert!(out.lower <= 0.0 && out.upper >= least);
        }
        let rounded = -1.0 / 3.0_f64;
        assert_eq!(
            quotient(1.0, -3.0).unwrap().endpoints(),
            [rounded.next_down(), rounded]
        );
    }

    #[test]
    fn a_nonconstant_root_beyond_the_trial_remains_possible() {
        let flow = AffineEnvelope::new([0.0, 1.0], [0.0, 1.0]).unwrap();
        // Starting at 2^-10, x' = x reaches x=1 between 4 and 10 seconds.
        let start = 1.0 / 1024.0;
        assert_eq!(flow.root(start, 1.0, true, 4.0), Some(None));
        assert_eq!(
            flow.root(start, 1.0, true, 10.0),
            Some(Some([4.0, f64::INFINITY]))
        );
    }

    #[test]
    fn large_clock_caps_support_both_extreme_time_and_rate_scales() {
        for rate in [f64::MIN_POSITIVE, f64::MIN_POSITIVE.recip()] {
            let flow = AffineEnvelope::new([0.0, 1.0], [rate, 2.0 * rate]).unwrap();
            let [lower, upper] = flow.root(0.25, 0.5, true, f64::MAX).unwrap().unwrap();
            let root = Interval::new(lower, upper).unwrap();
            let scaled = root.mul(Interval::point(rate)).unwrap();
            // The rate-scaled root is ln(6/5) in both cases. The fast root
            // has subnormal time, while the slow one takes over 10^306 s.
            assert!(lower > 0.0 && scaled.lower <= 0.18232155679395);
            assert!(scaled.upper >= 0.18232155679396);
            if rate > 1.0 {
                assert!(upper.is_subnormal());
            } else {
                assert!(lower > 1.0e306);
            }
        }

        let least = f64::from_bits(1);
        let slowest = AffineEnvelope::new([0.0, 1.0], [least, 2.0 * least]).unwrap();
        assert_eq!(slowest.root(0.25, 0.5, true, f64::MAX), Some(None));
    }
}

fn with_residual(rounded: f64, residual: f64) -> Option<Interval> {
    if !residual.is_finite() {
        return None;
    }
    Interval::new(
        if residual < 0.0 {
            rounded.next_down()
        } else {
            rounded
        },
        if residual > 0.0 {
            rounded.next_up()
        } else {
            rounded
        },
    )
}

fn product_can_lose_residual(a: f64, b: f64) -> bool {
    a != 0.0 && b != 0.0 && least_bit(a) + least_bit(b) < -1074
}

fn product(a: f64, b: f64) -> Option<Interval> {
    let rounded = a * b;
    if !rounded.is_finite() {
        return None;
    }
    let residual = a.mul_add(b, -rounded);
    // A residual with magnitude below half the subnormal quantum can round
    // to zero. Use both adjacent floats unless exact zero has been proved.
    if residual == 0.0 && product_can_lose_residual(a, b) {
        return Interval::new(rounded.next_down(), rounded.next_up());
    }
    with_residual(rounded, residual)
}

fn quotient(a: f64, b: f64) -> Option<Interval> {
    let rounded = a / b;
    if !rounded.is_finite() {
        return None;
    }
    let residual = (-rounded).mul_add(b, a);
    if residual == 0.0 && product_can_lose_residual(rounded, b) {
        return Interval::new(rounded.next_down(), rounded.next_up());
    }
    with_residual(rounded, if b < 0.0 { -residual } else { residual })
}

const MAX_AFFINE_EXPONENT: f64 = 4.0;

/// Encloses the entire analytic function `(exp(z) - 1) / z`, including at zero.
fn phi(z: Interval) -> Option<Interval> {
    if z.lower == 0.0 && z.upper == 0.0 {
        return Some(Interval::point(1.0));
    }
    let magnitude = z.magnitude();
    if magnitude > MAX_AFFINE_EXPONENT {
        return None;
    }
    let mut term = Interval::point(1.0);
    let mut sum = term;
    for denominator in 2..=33 {
        term = term.mul(z)?.div(Interval::point(f64::from(denominator)))?;
        sum = sum.add(term)?;
    }
    let magnitude = Interval::point(magnitude);
    let first_omitted = Interval::point(term.magnitude())
        .mul(magnitude)?
        .div(Interval::point(34.0))?;
    let ratio = magnitude.div(Interval::point(35.0))?;
    let tail = first_omitted.div(Interval::point(1.0).sub(ratio)?)?.upper;
    sum.add(Interval::new(-tail, tail)?)
}

#[derive(Clone, Copy)]
pub(super) struct AffineEnvelope {
    lower_x: f64,
    upper_x: f64,
    lower_rate: f64,
    upper_rate: f64,
    slope: Interval,
}

impl AffineEnvelope {
    pub(super) fn new(
        [lower_x, upper_x]: [f64; 2],
        [lower_rate, upper_rate]: [f64; 2],
    ) -> Option<Self> {
        let width = Interval::point(upper_x).sub(Interval::point(lower_x))?;
        let slope = Interval::point(upper_rate)
            .sub(Interval::point(lower_rate))?
            .div(width)?;
        Some(Self {
            lower_x,
            upper_x,
            lower_rate,
            upper_rate,
            slope,
        })
    }

    pub(super) fn velocity(self, x: f64) -> Option<Interval> {
        if x == self.upper_x {
            return Some(Interval::point(self.upper_rate));
        }
        let displacement = Interval::point(x).sub(Interval::point(self.lower_x))?;
        Interval::point(self.lower_rate).add(self.slope.mul(displacement)?)
    }

    pub(super) fn evolve(self, start: f64, duration: f64) -> Option<Interval> {
        let duration = Interval::point(duration);
        // This form avoids a division by the slope and cancellation for a
        // nearly constant velocity. It also preserves exact constant maps.
        let displacement = self
            .velocity(start)?
            .mul(duration)?
            .mul(phi(self.slope.mul(duration)?)?)?;
        Interval::point(start).add(displacement)
    }

    /// Root bounds for one directional scalar envelope. An infinite upper
    /// bound means entry could occur, but entry by the cap was not proved.
    pub(super) fn root(
        self,
        start: f64,
        target: f64,
        positive: bool,
        cap: f64,
    ) -> Option<Option<[f64; 2]>> {
        if !cap.is_finite()
            || cap < 0.0
            || (positive && start > target)
            || (!positive && start < target)
        {
            return None;
        }
        let orient = |value: Interval| if positive { value } else { value.neg() };
        let start_rate = orient(self.velocity(start)?);
        if start == target {
            return Some(if start_rate.upper < 0.0 {
                None // This is a boundary from which the trace points strictly inward.
            } else {
                Some([0.0, f64::INFINITY])
            });
        }
        let target_rate = orient(self.velocity(target)?);
        if start_rate.upper <= 0.0 || target_rate.upper <= 0.0 {
            // An autonomous affine scalar arc cannot change direction or
            // reach an equilibrium in finite time from a different point.
            return Some(None);
        }
        if self.lower_rate == self.upper_rate {
            let distance = orient(Interval::point(target).sub(Interval::point(start))?);
            let root = distance.div(start_rate)?;
            let upper = if root.upper <= cap {
                root.upper
            } else {
                f64::INFINITY
            };
            return Some((root.lower <= cap).then_some([root.lower, upper]));
        }

        let slope = self.slope.magnitude();
        let trial = if product(slope, cap).is_some_and(|z| z.upper <= MAX_AFFINE_EXPONENT) {
            cap
        } else {
            // The lower directed quotient keeps the entire trial inside the
            // Taylor domain even when the exponent at the actual cutoff overflows.
            cap.min(quotient(MAX_AFFINE_EXPONENT, slope)?.lower)
        };
        let goal = Interval::point(target);
        let error = |time| Some(orient(self.evolve(start, time)?.sub(goal)?));
        let at_trial = error(trial)?;
        if at_trial.upper < 0.0 {
            // No contact through the trial. Only omit the guard if the trial
            // covered the whole live mode through the physical clock cutoff.
            return Some((trial < cap).then_some([trial, f64::INFINITY]));
        }
        // Separate bisections preserve one proved endpoint each, including
        // when a trial root has indeterminate sign due to rounding.
        let bisect = |lower_bound: bool| {
            let [mut lower, mut upper] = [0.0, trial];
            for _ in 0..42 {
                let mid = f64::midpoint(lower, upper);
                let value = error(mid)?;
                if (lower_bound && value.upper < 0.0) || (!lower_bound && value.lower < 0.0) {
                    lower = mid;
                } else {
                    upper = mid;
                }
            }
            Some(if lower_bound { lower } else { upper })
        };
        let lower = bisect(true)?;
        let upper = if at_trial.lower >= 0.0 {
            bisect(false)?
        } else {
            f64::INFINITY
        };
        Some(Some([lower, upper]))
    }
}

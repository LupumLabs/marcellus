use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

#[derive(Clone)]
pub(crate) struct Bounds(pub [Q; 2]);

impl Bounds {
    pub(crate) const ZERO: Self = Self([Q::ZERO, Q::ZERO]);

    pub(crate) fn point(value: Q) -> Self {
        Self([value.clone(), value])
    }

    pub(crate) fn shift(&mut self, value: Q) {
        self.0[0] += &value;
        self.0[1] += value;
    }

    pub(crate) fn add_scaled(&mut self, rhs: &Self, scale: &Q) {
        if scale == &Q::ZERO {
            return;
        }
        let [mut lower, mut upper] = rhs.0.each_ref();
        if scale.numer().sign() == Sign::Minus {
            std::mem::swap(&mut lower, &mut upper);
        }
        self.0[0] += lower * scale;
        self.0[1] += upper * scale;
    }

    pub(super) fn product(&self, rhs: &Self) -> Self {
        let [a, b] = self.0.each_ref();
        let [c, d] = rhs.0.each_ref();
        let [ac, ad, bc, bd] = [a * c, a * d, b * c, b * d];
        let lower = [&ac, &ad, &bc, &bd].into_iter().min().unwrap().clone();
        let upper = ac.max(ad).max(bc).max(bd);
        Self([lower, upper])
    }

    pub(super) fn square_lower(&self) -> Q {
        let [lower, upper] = self.0.each_ref();
        if lower > &Q::ZERO {
            lower.pow(2)
        } else if upper < &Q::ZERO {
            upper.pow(2)
        } else {
            Q::ZERO
        }
    }

    pub(crate) fn square_upper(&self) -> Q {
        let [lower, upper] = self.0.each_ref();
        (lower * lower).max(upper * upper)
    }
}

pub(super) const FRACTION_BITS: u32 = 128;

/// Accumulate upper bounds on a shared grid to bound denominator growth.
#[derive(Default)]
pub(crate) struct UpperSum(BigInt);

impl UpperSum {
    pub(crate) fn add(&mut self, value: Q) {
        if value != Q::ZERO {
            self.0 += (value * (BigInt::from(1) << FRACTION_BITS))
                .ceil()
                .to_integer();
        }
    }

    pub(crate) fn total(self) -> Q {
        Q::new(self.0, BigInt::from(1) << FRACTION_BITS)
    }
}

pub(crate) fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter()
        .zip(b)
        .filter(|(a, b)| **a != Q::ZERO && **b != Q::ZERO)
        .map(|(a, b)| a * b)
        .sum()
}

/// Floor and ceiling of the root on the binary grid, using integer arithmetic.
pub(crate) fn sqrt_bounds(value: &Q) -> [Q; 2] {
    let scaled_numerator = value.numer() << (2 * FRACTION_BITS);
    let lower = (&scaled_numerator / value.denom()).sqrt();
    let upper = if &lower * &lower * value.denom() == scaled_numerator {
        lower.clone()
    } else {
        &lower + 1_u8
    };
    let denominator = BigInt::from(1) << FRACTION_BITS;
    [lower, upper].map(|endpoint| Q::new(endpoint, denominator.clone()))
}

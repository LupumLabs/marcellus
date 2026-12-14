pub(crate) mod rounding;

/// A rounded value and its residual, kept in descending order of magnitude.
/// The residual carries the low bits of grid offsets and of crossing times.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub(crate) struct Compensated {
    rounded: f64,
    residual: f64,
}

impl Compensated {
    pub(crate) const ZERO: Self = Self::from_f64(0.0);
    pub(crate) const ONE: Self = Self::from_f64(1.0);

    pub(crate) const fn from_f64(rounded: f64) -> Self {
        Self {
            rounded,
            residual: 0.0,
        }
    }

    pub(crate) fn sum(a: f64, b: f64) -> Self {
        let rounded = a + b;
        if !rounded.is_finite() {
            return Self::from_f64(rounded);
        }
        let b_part = rounded - a;
        let residual = (a - (rounded - b_part)) + (b - b_part);
        Self { rounded, residual }
    }

    pub(crate) fn product(a: f64, b: f64) -> Self {
        let rounded = a * b;
        if !rounded.is_finite() {
            return Self::from_f64(rounded);
        }
        Self {
            rounded,
            residual: a.mul_add(b, -rounded),
        }
    }

    pub(crate) fn rounded(self) -> f64 {
        self.rounded
    }

    pub(crate) fn residual(self) -> f64 {
        self.residual
    }

    pub(crate) fn plus(self, rhs: Self) -> Self {
        let high = Self::sum(self.rounded, rhs.rounded);
        let low = Self::sum(self.residual, rhs.residual);
        let result = Self::sum(high.rounded, high.residual + low.rounded);
        Self::sum(result.rounded, result.residual + low.residual)
    }

    pub(crate) fn minus(self, rhs: Self) -> Self {
        self.plus(Self {
            rounded: -rhs.rounded,
            residual: -rhs.residual,
        })
    }

    pub(crate) fn scaled_by(self, factor: f64) -> Self {
        let product = Self::product(self.rounded, factor);
        Self::sum(
            product.rounded,
            self.residual.mul_add(factor, product.residual),
        )
    }

    pub(crate) fn multiplied_by(self, rhs: Self) -> Self {
        let primary = self.scaled_by(rhs.rounded);
        if rhs.residual == 0.0 {
            primary
        } else {
            primary.plus(self.scaled_by(rhs.residual))
        }
    }

    pub(crate) fn divided_by_compensated(self, divisor: Self) -> Self {
        if divisor.residual == 0.0 {
            return self.divided_by(divisor.rounded);
        }
        let quotient = self.rounded / divisor.rounded;
        if !quotient.is_finite() {
            return Self::from_f64(quotient);
        }
        let remainder = self.minus(divisor.scaled_by(quotient));
        Self::sum(quotient, remainder.rounded / divisor.rounded)
    }

    pub(crate) fn divided_by(self, divisor: f64) -> Self {
        let quotient = self.rounded / divisor;
        if !quotient.is_finite() {
            return Self::from_f64(quotient);
        }
        let remainder = (-quotient).mul_add(divisor, self.rounded) + self.residual;
        Self::sum(quotient, remainder / divisor)
    }

    /// Evaluate `self * multiplier / divisor * scale` with the binary
    /// exponents held separately until the final rescaling. `scale` is a
    /// positive power of two, and the nonzero operands are finite.
    pub(crate) fn product_ratio(self, multiplier: Self, divisor: Self, scale: f64) -> Self {
        if self == Self::ZERO || multiplier == Self::ZERO {
            return Self::ZERO;
        }
        let (a, a_exp) = self.binary_parts();
        let (b, b_exp) = multiplier.binary_parts();
        let (d, d_exp) = divisor.binary_parts();
        let (_, scale_exp) = Self::from_f64(scale).binary_parts();
        let significand = a.multiplied_by(b).divided_by_compensated(d);
        let exponent = a_exp + b_exp - d_exp + scale_exp;
        // The normalized operands keep the significand near [1/2, 4].
        if exponent < -1077 {
            return Self::ZERO;
        }
        if exponent > 1025 {
            return Self::from_f64(f64::INFINITY.copysign(significand.rounded));
        }
        let main = exponent.clamp(-1022, 1023);
        let power = |exp: i32| f64::from_bits(((exp + 1023) as u64) << 52);
        significand
            .scaled_by(power(exponent - main))
            .scaled_by(power(main))
    }

    /// Leave the scale in the exponent so even a very small product can
    /// participate in another multiplication before it is rounded.
    pub(crate) fn normalized_scaled_product(self, rhs: Self, scale: f64) -> (Self, i32) {
        let (a, a_exp) = self.binary_parts();
        let (b, b_exp) = rhs.binary_parts();
        let (_, scale_exp) = Self::from_f64(scale).binary_parts();
        (a.multiplied_by(b), a_exp + b_exp + scale_exp)
    }

    fn binary_parts(self) -> (Self, i32) {
        let bits = self.rounded.abs().to_bits();
        let biased = ((bits >> 52) & 0x7ff) as i32;
        let (scale, exponent) = if biased == 0 {
            let bit = 63 - bits.leading_zeros() as i32;
            (f64::from_bits(1 << bit), bit - 1074)
        } else {
            (f64::from_bits((biased as u64) << 52), biased - 1023)
        };
        (
            Self::sum(self.rounded / scale, self.residual / scale),
            exponent,
        )
    }
}
pub(crate) const SUBNORMAL_SCALE: f64 =
    f64::from_bits(((1023 + rounding::WIDENED_BITS) as u64) << 52);
pub(crate) const MIN_SUBNORMAL: f64 = f64::from_bits(1);

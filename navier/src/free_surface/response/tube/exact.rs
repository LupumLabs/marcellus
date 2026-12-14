//! Exact rationals of the continuum tube: capacity-checked and counted.
//!
//! Every stored value is an exact `BigRational` whose numerator and
//! denominator fit `capacity` bits; a larger result is a refusal, never a
//! rounding. `ops` counts the rational operations, which the precharged work
//! bound must dominate. The only rounding is [`sqrt_upper`], outward.

use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational;

pub(super) type Rational = BigRational;

/// The operand capacity in bits; finite binary64 words need at most 1127.
pub(super) const CAPACITY_BITS: u64 = 1 << 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Capacity;

pub(super) fn zero() -> Rational {
    Rational::from_integer(BigInt::from(0))
}

pub(super) fn integer(value: i64) -> Rational {
    Rational::from_integer(BigInt::from(value))
}

pub(super) fn ratio(numerator: i64, denominator: u64) -> Rational {
    Rational::new(BigInt::from(numerator), BigInt::from(denominator))
}

pub(super) fn is_zero(value: &Rational) -> bool {
    value.numer().sign() == Sign::NoSign
}

pub(super) fn is_negative(value: &Rational) -> bool {
    value.numer().sign() == Sign::Minus
}

pub(super) fn magnitude(value: &Rational) -> Rational {
    if is_negative(value) {
        -value.clone()
    } else {
        value.clone()
    }
}

pub(super) fn bits(value: &Rational) -> u64 {
    value.numer().bits().max(value.denom().bits())
}

/// The exact dyadic value of a finite binary64 word; both zeros are zero.
pub(super) fn word(bits: u64) -> Option<Rational> {
    let exponent = (bits >> 52) & 0x7ff;
    if exponent == 0x7ff {
        return None;
    }
    let fraction = bits & ((1 << 52) - 1);
    let (mantissa, power) = if exponent == 0 {
        (fraction, -1074_i64)
    } else {
        (fraction | (1 << 52), exponent as i64 - 1075)
    };
    let mut value = BigInt::from(mantissa);
    if bits >> 63 != 0 {
        value = -value;
    }
    Some(if power >= 0 {
        Rational::from_integer(value << power as usize)
    } else {
        Rational::new(value, BigInt::from(1) << (-power) as usize)
    })
}

/// `s >= sqrt(x)` for `x >= 0`, with at least 64 significant bits: the
/// least `n/2^P` whose square is at least `x`, that is the integer square
/// root of `ceil(x 4^P)`, plus one unless exact, over `2^P`.
///
/// `P` depends on `floor(log2 x)` only and does not increase with `x`, so
/// for `x <= y` the grid of `y` lies in that of `x` and `s(x) <= s(y)`:
/// monotone, which every recursion over these roots relies on.
pub(super) fn sqrt_upper(value: &Rational) -> Rational {
    debug_assert!(!is_negative(value));
    if is_zero(value) {
        return zero();
    }
    let numerator = value.numer().magnitude();
    let denominator = value.denom().magnitude();
    let estimate = numerator.bits() as i64 - denominator.bits() as i64;
    // floor(log2 x) is the estimate or one below it.
    let reaches = if estimate >= 0 {
        *numerator >= denominator << estimate as usize
    } else {
        numerator << (-estimate) as usize >= *denominator
    };
    let floor_log = estimate - i64::from(!reaches);
    let gap = 130 - floor_log;
    let power = (gap.max(0) as u64).div_ceil(2) as usize;
    let scaled = numerator << (2 * power);
    let (quotient, remainder) = (&scaled / denominator, &scaled % denominator);
    let ceiling = if remainder == BigUint::from(0_u8) {
        quotient
    } else {
        quotient + 1_u8
    };
    let root = ceiling.sqrt();
    let root = if &root * &root == ceiling {
        root
    } else {
        root + 1_u8
    };
    Rational::new(
        BigInt::from_biguint(Sign::Plus, root),
        BigInt::from(1) << power,
    )
}

/// The least binary64 word `>=` the rational, or infinity; diagnostics and
/// export only. A shifted integer quotient seeds it; exact comparison settles it.
pub(super) fn upper_f64(value: &Rational) -> f64 {
    let (numerator, denominator) = (value.numer(), value.denom());
    let shift = 60_i64 - (numerator.bits() as i64 - denominator.bits() as i64);
    let scaled = if shift >= 0 {
        (numerator << shift as usize) / denominator
    } else {
        numerator / (denominator << (-shift) as usize)
    };
    let (sign, digits) = scaled.to_u64_digits();
    let lead = digits.first().copied().unwrap_or(0) as f64;
    let lead = if sign == Sign::Minus { -lead } else { lead };
    if shift > 1200 {
        // |value| < 2^-1139: the least positive word, or zero above a negative.
        return if sign == Sign::Minus {
            0.0
        } else {
            f64::from_bits(1)
        };
    }
    if shift < -1100 {
        // |value| > 2^1159: beyond every finite word.
        return if sign == Sign::Minus {
            f64::MIN
        } else {
            f64::INFINITY
        };
    }
    let half = shift / 2;
    let mut estimate = lead * 2f64.powi(-half as i32) * 2f64.powi(-(shift - half) as i32);
    while let Some(exact) = word(estimate.to_bits()) {
        if &exact >= value {
            break;
        }
        estimate = estimate.next_up();
    }
    while let Some(exact) = word(estimate.next_down().to_bits()) {
        if &exact < value {
            break;
        }
        estimate = estimate.next_down();
    }
    estimate
}

/// The checked operation context of one assessment.
#[derive(Debug)]
pub(super) struct Exact {
    pub(super) ops: u64,
    capacity: u64,
}

impl Exact {
    pub(super) const fn new(capacity: u64) -> Self {
        Self { ops: 0, capacity }
    }

    fn admit(&mut self, value: Rational) -> Result<Rational, Capacity> {
        self.ops += 1;
        if bits(&value) > self.capacity {
            Err(Capacity)
        } else {
            Ok(value)
        }
    }

    pub(super) fn add(&mut self, a: &Rational, b: &Rational) -> Result<Rational, Capacity> {
        self.admit(a + b)
    }

    pub(super) fn sub(&mut self, a: &Rational, b: &Rational) -> Result<Rational, Capacity> {
        self.admit(a - b)
    }

    pub(super) fn mul(&mut self, a: &Rational, b: &Rational) -> Result<Rational, Capacity> {
        self.admit(a * b)
    }

    /// `a / b` for a nonzero `b`; the callers divide only by positive data.
    pub(super) fn div(&mut self, a: &Rational, b: &Rational) -> Result<Rational, Capacity> {
        debug_assert!(!is_zero(b));
        self.admit(a / b)
    }

    /// `a + b c`.
    pub(super) fn fma(
        &mut self,
        a: &Rational,
        b: &Rational,
        c: &Rational,
    ) -> Result<Rational, Capacity> {
        let product = self.mul(b, c)?;
        self.add(a, &product)
    }

    pub(super) fn admitted(&mut self, value: Rational) -> Result<Rational, Capacity> {
        self.admit(value)
    }

    /// Counts one integer operation whose result has `bits` bits.
    pub(super) fn count(&mut self, bits: u64) -> Result<(), Capacity> {
        self.ops += 1;
        if bits > self.capacity {
            Err(Capacity)
        } else {
            Ok(())
        }
    }
}

/// `p(x)`, coefficients in increasing powers.
pub(super) fn evaluate(
    exact: &mut Exact,
    coefficients: &[Rational],
    x: &Rational,
) -> Result<Rational, Capacity> {
    let mut value = zero();
    for coefficient in coefficients.iter().rev() {
        let scaled = exact.mul(&value, x)?;
        value = exact.add(&scaled, coefficient)?;
    }
    Ok(value)
}

/// `int_0^1 p^2`.
pub(super) fn square_integral(
    exact: &mut Exact,
    coefficients: &[Rational],
) -> Result<Rational, Capacity> {
    let column: Vec<Vec<Rational>> = coefficients.iter().map(|c| vec![c.clone()]).collect();
    square_integral2(exact, &column)
}

fn gcd(mut a: BigUint, mut b: BigUint) -> BigUint {
    let zero = BigUint::from(0_u8);
    while b != zero {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn gcd64(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `int_0^1 int_0^1 p^2`, `p` indexed `[outer power][inner power]`, exactly.
///
/// The coefficients are put over their least common denominator `D` and the
/// symmetric square is gathered by total power in integers; the weights
/// `1/((s + 1)(j + 1))` share their least common multiple `L`. One quotient
/// `sum (L/w) C / (D^2 L)` is formed at the end. Each integer operation is
/// one counted operation within capacity.
pub(super) fn square_integral2(
    exact: &mut Exact,
    poly: &[Vec<Rational>],
) -> Result<Rational, Capacity> {
    let mut denominator = BigUint::from(1_u8);
    for value in poly.iter().flatten().filter(|v| !is_zero(v)) {
        let d = value.denom().magnitude();
        let common = gcd(denominator.clone(), d.clone());
        denominator = &denominator / &common * d;
        exact.count(bits(value).max(denominator.bits()))?;
    }
    let denominator = BigInt::from_biguint(Sign::Plus, denominator);
    let mut terms = Vec::new();
    for (t, row) in poly.iter().enumerate() {
        for (k, value) in row.iter().enumerate() {
            if !is_zero(value) {
                let scaled = value.numer() * (&denominator / value.denom());
                exact.count(scaled.bits())?;
                terms.push((t, k, scaled));
            }
        }
    }
    let rows = 2 * poly.len();
    let width = 2 * poly.first().map_or(0, Vec::len);
    let mut gathered = vec![vec![BigInt::from(0); width]; rows];
    for (n, (t, k, a)) in terms.iter().enumerate() {
        let square = a * a;
        exact.count(square.bits())?;
        gathered[2 * t][2 * k] += square;
        for (u, l, b) in &terms[n + 1..] {
            let product: BigInt = (a * b) << 1;
            exact.count(product.bits())?;
            gathered[t + u][k + l] += product;
        }
    }
    let mut common: u128 = 1;
    for s in 0..rows {
        for j in 0..width {
            let w = ((s + 1) * (j + 1)) as u128;
            common = common / gcd64(common, w) * w;
        }
    }
    let mut sum = BigInt::from(0);
    for (s, row) in gathered.iter().enumerate() {
        for (j, value) in row.iter().enumerate() {
            let factor = common / ((s + 1) * (j + 1)) as u128;
            sum += value * BigInt::from(factor);
            exact.count(sum.bits())?;
        }
    }
    let scale = &denominator * &denominator * BigInt::from(common);
    exact.admitted(Rational::new(sum, scale))
}

/// `p'`, coefficients in increasing powers.
pub(super) fn derivative(
    exact: &mut Exact,
    coefficients: &[Rational],
) -> Result<Vec<Rational>, Capacity> {
    let mut result = Vec::with_capacity(coefficients.len().saturating_sub(1));
    for (power, coefficient) in coefficients.iter().enumerate().skip(1) {
        result.push(exact.mul(coefficient, &integer(power as i64))?);
    }
    if result.is_empty() {
        result.push(zero());
    }
    Ok(result)
}

/// An exact normalised instant or depth in `[0, 1]` from its binary64 word.
pub(super) fn unit(bits: u64) -> Option<Rational> {
    let value = word(bits)?;
    (!is_negative(&value) && value <= integer(1)).then_some(value)
}

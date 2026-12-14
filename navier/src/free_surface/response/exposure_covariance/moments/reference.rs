//! Rigorous high-precision reference values for the moment tests.
//!
//! A `Real` is a closed interval of numerators over `2^PRECISION`, rounded
//! outward after every operation, so it contains the exact value it stands
//! for. `pi` comes from Machin's formula with its alternating tail, cosine
//! and sine of exact rational turns from Taylor series on `[-pi, pi]` with
//! the Lagrange remainder added, and binary64 words enter as exact
//! rationals. Nothing here shares code or method with the kernels.

use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::sync::OnceLock;

pub(super) const PRECISION: usize = 256;

pub(super) fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

pub(super) fn dyadic(n: i128, bits: u32) -> Q {
    Q::new(n.into(), BigInt::from(1) << bits)
}

fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let quotient = a / b;
    if a % b < BigInt::from(0) {
        quotient - 1
    } else {
        quotient
    }
}

fn ceil_div(a: &BigInt, b: &BigInt) -> BigInt {
    let quotient = a / b;
    if a % b > BigInt::from(0) {
        quotient + 1
    } else {
        quotient
    }
}

fn unit() -> BigInt {
    BigInt::from(1) << PRECISION
}

/// The exact rational value of a finite binary64 word.
pub(super) fn exact(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert!(exponent < 2047, "finite word");
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), exponent - 1075)
    };
    let n = BigInt::from(mantissa) * if bits >> 63 == 0 { 1 } else { -1 };
    if exponent < 0 {
        Q::new(n, BigInt::from(1) << (-exponent) as usize)
    } else {
        Q::from_integer(n << exponent as usize)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub(super) struct Real {
    lower: BigInt,
    upper: BigInt,
}

impl Real {
    pub(super) fn exact(x: &Q) -> Self {
        let numerator = x.numer() << PRECISION;
        Self {
            lower: floor_div(&numerator, x.denom()),
            upper: ceil_div(&numerator, x.denom()),
        }
    }

    pub(super) fn integer(n: i64) -> Self {
        Self::exact(&Q::from_integer(n.into()))
    }

    pub(super) fn zero() -> Self {
        Self::integer(0)
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        Self {
            lower: &self.lower + &other.lower,
            upper: &self.upper + &other.upper,
        }
    }

    pub(super) fn neg(&self) -> Self {
        Self {
            lower: -&self.upper,
            upper: -&self.lower,
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        let corners = [
            &self.lower * &other.lower,
            &self.lower * &other.upper,
            &self.upper * &other.lower,
            &self.upper * &other.upper,
        ];
        let low = corners.iter().min().unwrap();
        let high = corners.iter().max().unwrap();
        Self {
            lower: floor_div(low, &unit()),
            upper: ceil_div(high, &unit()),
        }
    }

    pub(super) fn mul_q(&self, x: &Q) -> Self {
        self.mul(&Self::exact(x))
    }

    pub(super) fn scale(&self, k: i64) -> Self {
        let k = BigInt::from(k);
        let a = &self.lower * &k;
        let b = &self.upper * &k;
        if k < BigInt::from(0) {
            Self { lower: b, upper: a }
        } else {
            Self { lower: a, upper: b }
        }
    }

    /// `x / k` for an integer `k > 0`.
    pub(super) fn div_int(&self, k: i64) -> Self {
        let k = BigInt::from(k);
        Self {
            lower: floor_div(&self.lower, &k),
            upper: ceil_div(&self.upper, &k),
        }
    }

    /// `1 / x` for `x > 0`.
    pub(super) fn recip(&self) -> Self {
        assert!(self.lower > BigInt::from(0), "positive divisor");
        let square = unit() << PRECISION;
        Self {
            lower: floor_div(&square, &self.upper),
            upper: ceil_div(&square, &self.lower),
        }
    }

    pub(super) fn div(&self, divisor: &Self) -> Self {
        self.mul(&divisor.recip())
    }

    /// Widened by `units` of `2^-PRECISION` at each end.
    fn widen(&self, units: &BigInt) -> Self {
        Self {
            lower: &self.lower - units,
            upper: &self.upper + units,
        }
    }

    /// Whether the closed word interval over `2^bits` contains this one.
    pub(super) fn inside(&self, words: [i128; 2], bits: u32) -> bool {
        let shift = PRECISION - bits as usize;
        (BigInt::from(words[0]) << shift) <= self.lower
            && self.upper <= (BigInt::from(words[1]) << shift)
    }

    /// Lower and upper ends as exact rationals.
    pub(super) fn ends(&self) -> [Q; 2] {
        [
            Q::new(self.lower.clone(), unit()),
            Q::new(self.upper.clone(), unit()),
        ]
    }

    /// The midpoint as a float, for diagnostics and coarse comparisons.
    pub(super) fn value(&self) -> f64 {
        let middle = (&self.lower + &self.upper) >> 1_usize;
        let top = &middle >> (PRECISION - 64);
        let top: i128 = top.try_into().unwrap();
        top as f64 / 2f64.powi(64)
    }
}

fn factorial(n: usize) -> BigInt {
    (1..=n).fold(BigInt::from(1), |product, k| product * BigInt::from(k))
}

/// `arctan(1 / n)` from `terms` alternating, decreasing terms and the bound
/// of the omitted tail by the next term.
fn arctan_inverse(n: i64, terms: u32) -> Real {
    let mut total = Real::zero();
    for k in 0..terms {
        let denominator = BigInt::from(2 * k + 1) * BigInt::from(n).pow(2 * k + 1);
        let term = Real::exact(&Q::new(1.into(), denominator));
        total = if k % 2 == 0 {
            total.add(&term)
        } else {
            total.sub(&term)
        };
    }
    let tail = BigInt::from(2 * terms + 1) * BigInt::from(n).pow(2 * terms + 1);
    total.widen(&Real::exact(&Q::new(1.into(), tail)).upper)
}

/// Machin: `pi = 16 arctan(1/5) - 4 arctan(1/239)`.
pub(super) fn pi() -> Real {
    static PI: OnceLock<Real> = OnceLock::new();
    PI.get_or_init(|| {
        arctan_inverse(5, 60)
            .scale(16)
            .sub(&arctan_inverse(239, 20).scale(4))
    })
    .clone()
}

pub(super) fn sqrt_two() -> Real {
    let square = BigInt::from(2) << (2 * PRECISION);
    let root = square.sqrt();
    Real {
        upper: &root + 1,
        lower: root,
    }
}

const TAYLOR_TERMS: usize = 90;

/// `(cos x, sin x)` for `|x| <= 4`, remainder `4^90 / 90!` added.
fn cos_sin(x: &Real) -> (Real, Real) {
    let mut term = Real::integer(1);
    let mut cosine = Real::zero();
    let mut sine = Real::zero();
    for k in 0..TAYLOR_TERMS {
        match k % 4 {
            0 => cosine = cosine.add(&term),
            1 => sine = sine.add(&term),
            2 => cosine = cosine.sub(&term),
            _ => sine = sine.sub(&term),
        }
        term = term.mul(x).div_int(k as i64 + 1);
    }
    let bound = Q::new(
        BigInt::from(4).pow(TAYLOR_TERMS as u32),
        factorial(TAYLOR_TERMS),
    );
    let remainder = Real::exact(&bound).upper;
    (cosine.widen(&remainder), sine.widen(&remainder))
}

/// `(cos 2 pi t, sin 2 pi t)` for an exact rational turn `t`; exact at
/// quarter turns.
pub(super) fn turn(t: &Q) -> (Real, Real) {
    let reduced = t - (t + q(1, 2)).floor();
    let quarters = &reduced * q(4, 1);
    if quarters.is_integer() {
        let [cosine, sine] = match quarters.to_integer().try_into().unwrap() {
            0_i64 => [1, 0],
            1 => [0, 1],
            -1 => [0, -1],
            _ => [-1, 0],
        };
        return (Real::integer(cosine), Real::integer(sine));
    }
    cos_sin(&pi().scale(2).mul_q(&reduced))
}

/// `sinc(pi m s / 2^64)`.
pub(super) fn sinc(multiple: u32, span: u128) -> Real {
    let product = BigInt::from(multiple) * BigInt::from(span);
    let turns = Q::new(product.clone(), BigInt::from(1) << 64);
    if multiple == 0 {
        return Real::integer(1);
    }
    if turns.is_integer() {
        return Real::zero();
    }
    let argument = pi().mul_q(&turns);
    if turns < q(1, 4) {
        // sum (-1)^k A^(2k) / (2k + 1)!, tail below A^120 / 121! < 2^-400.
        let square = argument.mul(&argument);
        let mut term = Real::integer(1);
        let mut total = Real::zero();
        for k in 0..60_i64 {
            total = if k % 2 == 0 {
                total.add(&term)
            } else {
                total.sub(&term)
            };
            term = term.mul(&square).div_int((2 * k + 2) * (2 * k + 3));
        }
        total.widen(&BigInt::from(1))
    } else {
        let (_, sine) = turn(&Q::new(product, BigInt::from(1) << 65));
        sine.div(&argument)
    }
}

//! Outward enclosures of `e^x` and `e^(-x)` for `x >= 0`.
//!
//! Both reduce `x` by `j` halvings to `y = x 2^-j <= 1`, enclose a Taylor
//! polynomial of order `n = EXP_ORDER` at `y` and square `j` times; every
//! operation is an outward [`Enclosure`] operation, so the result contains
//! the exact exponential of every point of the operand.
//!
//! ```text
//! e^y  in [T_(n-1)(y), T_(n-1)(y) + y^n (n + 1)/(n! n)]      (Mathlib Real.exp_bound')
//! e^-y in [A_(n-1)(y) - y^n/n!, A_(n-1)(y) + y^n/n!]          (alternating, 0 <= y <= 1)
//! ```
//!
//! with `T_(n-1)` the Taylor sum of `e^y` and `A_(n-1)` that of `e^-y`
//! through degree `n - 1`. The upper of `e^y` is the bound of
//! [`Dyadic::exp_upper`]; the reciprocals `1/m` are enclosed once.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{EXP_ORDER, Enclosure};

/// Largest number of halvings; an operand above `2^EXP_HALVINGS` is refused.
const EXP_HALVINGS: u32 = 64;

/// The enclosed constants `1/m`, `m < n`, `1/n` and `(n + 1)/(n n)`.
#[derive(Debug, Clone)]
pub(super) struct Exponential {
    inverses: Vec<Enclosure>,
    last: Enclosure,
    remainder: Enclosure,
}

impl Exponential {
    pub(super) fn new() -> Result<Self, CertificateRefusal> {
        let n = u128::from(EXP_ORDER);
        let mut inverses = Vec::with_capacity(EXP_ORDER as usize);
        for m in 0..n {
            // Index zero is never read.
            inverses.push(Enclosure::from_rational(&CertificateRational::new(
                1,
                m.max(1),
            )?)?);
        }
        Ok(Self {
            inverses,
            last: Enclosure::from_rational(&CertificateRational::new(1, n)?)?,
            remainder: Enclosure::from_rational(&CertificateRational::new(
                (n + 1) as i128,
                n * n,
            )?)?,
        })
    }

    /// `(y, j)` with `y = x 2^-j` and `upper(y) <= 1`. Refuses a negative
    /// lower endpoint and more than `EXP_HALVINGS` halvings.
    fn reduce(x: Enclosure) -> Result<(Enclosure, u32), CertificateRefusal> {
        if x.lower().is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let one = Enclosure::integer(1)?.upper();
        let (mut y, mut halvings) = (x, 0);
        while y.upper() > one {
            if halvings == EXP_HALVINGS {
                return Err(CertificateRefusal::Capacity);
            }
            y = y.shifted(-1)?;
            halvings += 1;
        }
        Ok((y, halvings))
    }

    fn square(mut value: Enclosure, times: u32) -> Result<Enclosure, CertificateRefusal> {
        for _ in 0..times {
            value = value.multiply(value)?;
        }
        Ok(value)
    }

    /// An enclosure of `e^x` for every `x` in `x`, `x >= 0`.
    pub(super) fn grow(&self, x: Enclosure) -> Result<Enclosure, CertificateRefusal> {
        let (y, halvings) = Self::reduce(x)?;
        let mut term = Enclosure::integer(1)?;
        let mut sum = term;
        for inverse in &self.inverses[1..] {
            term = term.multiply(y)?.multiply(*inverse)?;
            sum = sum.sum(term)?;
        }
        let tail = term.multiply(y)?.multiply(self.remainder)?.upper();
        let top = Enclosure::point(sum.upper()).sum(Enclosure::point(tail))?;
        let value = Enclosure::point(sum.lower()).hull(Enclosure::point(top.upper()));
        Self::square(value, halvings)
    }

    /// An enclosure of `e^(-x)` for every `x` in `x`, `x >= 0`.
    pub(super) fn decay(&self, x: Enclosure) -> Result<Enclosure, CertificateRefusal> {
        let (y, halvings) = Self::reduce(x)?;
        let step = y.negate();
        let mut term = Enclosure::integer(1)?;
        let mut sum = term;
        for inverse in &self.inverses[1..] {
            term = term.multiply(step)?.multiply(*inverse)?;
            sum = sum.sum(term)?;
        }
        let tail = term.multiply(step)?.multiply(self.last)?.magnitude_upper();
        let spread = Enclosure::point(tail).negate().hull(Enclosure::point(tail));
        let value = sum.sum(spread)?;
        Self::square(value, halvings)
    }

    /// An enclosure of `e^(-rate width)` for exact `rate, width >= 0`.
    pub(super) fn decay_at(
        &self,
        rate: &CertificateRational,
        width: &CertificateRational,
    ) -> Result<Enclosure, CertificateRefusal> {
        self.decay(Enclosure::from_rational(&rate.multiply(width)?)?)
    }
}

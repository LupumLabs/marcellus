//! Closed rational intervals and the coordinate scalars of a polynomial.
//!
//! A point coordinate is the degenerate interval `[x, x]`: every bound below
//! then equals its point value, which is why the box screens reproduce the
//! point screens exactly.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::verdict::admitted;
use std::cmp::Ordering;
use std::fmt::Debug;

/// A closed interval `[lo, hi]` of exact rationals, `lo <= hi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interval {
    lo: CertificateRational,
    hi: CertificateRational,
}

fn smaller(
    x: CertificateRational,
    y: CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    Ok(match x.compare(&y)? {
        Ordering::Greater => y,
        _ => x,
    })
}

impl Interval {
    /// Refuses `lo > hi` as `InvertedInterval`.
    pub fn new(
        lo: CertificateRational,
        hi: CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        if lo.compare(&hi)? == Ordering::Greater {
            return Err(CertificateRefusal::InvertedInterval);
        }
        Ok(Self { lo, hi })
    }

    /// The degenerate interval `[x, x]`.
    pub fn point(x: CertificateRational) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    pub fn lo(&self) -> &CertificateRational {
        &self.lo
    }

    pub fn hi(&self) -> &CertificateRational {
        &self.hi
    }

    pub fn contains_zero(&self) -> bool {
        (self.lo.is_negative() || self.lo.is_zero()) && !self.hi.is_negative()
    }

    /// `{-x : x in self}`.
    pub fn negate(&self) -> Self {
        Self {
            lo: self.hi.negate(),
            hi: self.lo.negate(),
        }
    }

    fn add(&self, other: &Self) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            lo: self.lo.add(&other.lo)?,
            hi: self.hi.add(&other.hi)?,
        })
    }

    /// The exact product interval: the extreme endpoint products.
    fn multiply(&self, other: &Self) -> Result<Self, CertificateRefusal> {
        let products = [
            self.lo.multiply(&other.lo)?,
            self.lo.multiply(&other.hi)?,
            self.hi.multiply(&other.lo)?,
            self.hi.multiply(&other.hi)?,
        ];
        let mut lo = products[0].clone();
        let mut hi = products[0].clone();
        for p in &products[1..] {
            lo = smaller(lo, p.clone())?;
            hi = hi.max(p)?;
        }
        Ok(Self { lo, hi })
    }

    /// `min |x|`: zero if the interval contains zero, else the smaller
    /// endpoint magnitude.
    fn magnitude_lower(&self) -> Result<CertificateRational, CertificateRefusal> {
        if self.contains_zero() {
            Ok(CertificateRational::zero())
        } else {
            smaller(self.lo.absolute(), self.hi.absolute())
        }
    }

    /// `max |x|`, the larger endpoint magnitude.
    fn magnitude_upper(&self) -> Result<CertificateRational, CertificateRefusal> {
        Ok(self.lo.absolute().max(&self.hi.absolute())?)
    }
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::CertificateRational {}
    impl Sealed for super::Interval {}
}

/// A polynomial coordinate: an exact point or an [`Interval`] enclosing one.
///
/// Sealed; the screens need only the magnitude bounds and the enclosure of
/// a product.
pub trait Scalar: sealed::Sealed + Clone + Debug + Eq {
    fn zero() -> Self;
    fn admit(&self) -> Result<(), CertificateRefusal>;
    /// A lower on `|x|` over the enclosed values.
    fn magnitude_lower(&self) -> Result<CertificateRational, CertificateRefusal>;
    /// An upper on `|x|` over the enclosed values.
    fn magnitude_upper(&self) -> Result<CertificateRational, CertificateRefusal>;
    /// The exact interval of `x y` over the enclosed values.
    fn product(&self, other: &Self) -> Result<Interval, CertificateRefusal>;
}

impl Scalar for CertificateRational {
    fn zero() -> Self {
        CertificateRational::zero()
    }
    fn admit(&self) -> Result<(), CertificateRefusal> {
        admitted(self)
    }
    fn magnitude_lower(&self) -> Result<CertificateRational, CertificateRefusal> {
        Ok(self.absolute())
    }
    fn magnitude_upper(&self) -> Result<CertificateRational, CertificateRefusal> {
        Ok(self.absolute())
    }
    fn product(&self, other: &Self) -> Result<Interval, CertificateRefusal> {
        Ok(Interval::point(self.multiply(other)?))
    }
}

impl Scalar for Interval {
    fn zero() -> Self {
        Interval::point(CertificateRational::zero())
    }
    fn admit(&self) -> Result<(), CertificateRefusal> {
        admitted(&self.lo)?;
        admitted(&self.hi)
    }
    fn magnitude_lower(&self) -> Result<CertificateRational, CertificateRefusal> {
        Interval::magnitude_lower(self)
    }
    fn magnitude_upper(&self) -> Result<CertificateRational, CertificateRefusal> {
        Interval::magnitude_upper(self)
    }
    fn product(&self, other: &Self) -> Result<Interval, CertificateRefusal> {
        self.multiply(other)
    }
}

/// An upper on `|sum_j x_j y_j|` from the exact interval of the sum, not
/// from the product of magnitude uppers.
pub(super) fn dot_upper<S: Scalar>(
    x: &[S; 3],
    y: &[S; 3],
) -> Result<CertificateRational, CertificateRefusal> {
    let mut sum = Interval::point(CertificateRational::zero());
    for (a, b) in x.iter().zip(y) {
        sum = sum.add(&a.product(b)?)?;
    }
    sum.magnitude_upper()
}

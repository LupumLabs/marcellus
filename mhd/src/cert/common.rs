//! Shared exact geometry, rational, and interval types for Tier-1 certificate checkers.
//!
//! All types in this module use exact integer arithmetic and never accept or emit `f64`.

use std::{
    cmp::Ordering,
    error::Error,
    fmt,
    num::{NonZeroU8, NonZeroU128},
};

use crate::signed_current_replay::HeatInterval;

/// Why a periodic grid shape could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PeriodicShapeError {
    /// A periodic axis has zero extent.
    EmptyAxis {
        /// Axis index in x, y, z order, starting at zero.
        axis: usize,
    },
    /// The product of the extents exceeds the host `usize` index range.
    SiteCountOverflow,
    /// The grid exceeds the caller's site limit.
    SiteLimit {
        /// Product of the extents.
        count: usize,
        /// Maximum site count admitted by the caller.
        limit: u32,
    },
}

impl fmt::Display for PeriodicShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::EmptyAxis { axis } => write!(f, "periodic axis {axis} has zero extent"),
            Self::SiteCountOverflow => {
                f.write_str("periodic site count exceeds the host index range")
            }
            Self::SiteLimit { count, limit } => {
                write!(f, "{count} periodic sites exceed the limit of {limit}")
            }
        }
    }
}

impl Error for PeriodicShapeError {}

/// A checked, nonempty 3D periodic grid shape in x-fastest site order.
///
/// The site at `(x, y, z)` has index `x + nx * (y + ny * z)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicShape {
    nx: usize,
    ny: usize,
    nz: usize,
    plane: usize,
    sites: usize,
}

impl PeriodicShape {
    /// Validate positive extents in x, y, z order against `site_limit`.
    pub fn new(extents: [usize; 3], site_limit: u32) -> Result<Self, PeriodicShapeError> {
        if let Some(axis) = extents.iter().position(|&extent| extent == 0) {
            return Err(PeriodicShapeError::EmptyAxis { axis });
        }
        let [nx, ny, nz] = extents;
        let plane = nx
            .checked_mul(ny)
            .ok_or(PeriodicShapeError::SiteCountOverflow)?;
        let sites = plane
            .checked_mul(nz)
            .ok_or(PeriodicShapeError::SiteCountOverflow)?;
        if !u32::try_from(sites).is_ok_and(|count| count <= site_limit) {
            return Err(PeriodicShapeError::SiteLimit {
                count: sites,
                limit: site_limit,
            });
        }
        Ok(Self {
            nx,
            ny,
            nz,
            plane,
            sites,
        })
    }

    /// Reconstruct a shape from already-checked dimensions within this crate.
    pub(crate) const fn from_checked_parts(
        nx: usize,
        ny: usize,
        nz: usize,
        plane: usize,
        sites: usize,
    ) -> Self {
        Self {
            nx,
            ny,
            nz,
            plane,
            sites,
        }
    }

    /// Site extents `[nx, ny, nz]` in x, y, z order.
    pub const fn extents(self) -> [usize; 3] {
        [self.nx, self.ny, self.nz]
    }

    /// Number of sites in one x-y plane (`nx * ny`).
    pub const fn plane(self) -> usize {
        self.plane
    }

    /// Total number of sites (`nx * ny * nz`).
    pub const fn site_count(self) -> usize {
        self.sites
    }

    /// Convert in-bounds `(x, y, z)` coordinates to an x-fastest site index.
    pub const fn checked_index(self, [x, y, z]: [usize; 3]) -> Option<usize> {
        if x < self.nx && y < self.ny && z < self.nz {
            Some(x + self.nx * y + self.plane * z)
        } else {
            None
        }
    }

    /// Convert an in-bounds site index to `(x, y, z)` coordinates.
    pub const fn coordinates(self, site: usize) -> Option<[usize; 3]> {
        if site < self.sites {
            Some([
                site % self.nx,
                (site / self.nx) % self.ny,
                site / self.plane,
            ])
        } else {
            None
        }
    }

    /// Return wrapped `(minus, plus)` periodic neighbors along x, y, and z for an in-bounds site.
    pub const fn neighbors(self, site: usize) -> Option<([usize; 3], [usize; 3])> {
        if site >= self.sites {
            return None;
        }
        let (xm, xp) = axis_neighbors(site, self.nx, 1);
        let (ym, yp) = axis_neighbors(site, self.ny, self.nx);
        let (zm, zp) = axis_neighbors(site, self.nz, self.plane);
        Some(([xm, ym, zm], [xp, yp, zp]))
    }
}

const fn axis_neighbors(site: usize, extent: usize, stride: usize) -> (usize, usize) {
    let last = extent - 1;
    let coord = (site / stride) % extent;
    let wrap = stride * last;
    let minus = if coord == 0 {
        site + wrap
    } else {
        site - stride
    };
    let plus = if coord == last {
        site - wrap
    } else {
        site + stride
    };
    (minus, plus)
}

/// A bounded 3D periodic grid with positive integer cell lengths.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicGrid {
    shape: PeriodicShape,
    lengths: [NonZeroU8; 3],
}

impl PeriodicGrid {
    /// Validate periodic extents and positive cell lengths in x, y, z order.
    pub fn new(
        extents: [usize; 3],
        axis_lengths: [NonZeroU8; 3],
        site_limit: u32,
    ) -> Result<Self, PeriodicShapeError> {
        let shape = PeriodicShape::new(extents, site_limit)?;
        Ok(Self {
            shape,
            lengths: axis_lengths,
        })
    }

    /// Construct a periodic grid from an already-validated shape and positive cell lengths.
    pub const fn from_parts(shape: PeriodicShape, axis_lengths: [NonZeroU8; 3]) -> Self {
        Self {
            shape,
            lengths: axis_lengths,
        }
    }

    /// Underlying periodic site shape.
    pub const fn shape(self) -> PeriodicShape {
        self.shape
    }

    /// Site extents `[nx, ny, nz]` in x, y, z order.
    pub const fn extents(self) -> [usize; 3] {
        self.shape.extents()
    }

    /// Total number of sites (`nx * ny * nz`).
    pub const fn site_count(self) -> usize {
        self.shape.site_count()
    }

    /// Cell lengths in x, y, z order.
    pub fn axis_lengths(self) -> [u8; 3] {
        self.lengths.map(NonZeroU8::get)
    }

    /// Nonzero cell lengths in x, y, z order.
    pub const fn nonzero_axis_lengths(self) -> [NonZeroU8; 3] {
        self.lengths
    }

    /// Exact integer cell volume `hx * hy * hz` (always fits in `u32`).
    pub const fn cell_volume(self) -> u32 {
        (self.lengths[0].get() as u32)
            * (self.lengths[1].get() as u32)
            * (self.lengths[2].get() as u32)
    }

    /// Convert in-bounds `(x, y, z)` coordinates to an x-fastest site index.
    pub const fn checked_index(self, coords: [usize; 3]) -> Option<usize> {
        self.shape.checked_index(coords)
    }

    /// Convert an in-bounds site index to `(x, y, z)` coordinates.
    pub const fn coordinates(self, site: usize) -> Option<[usize; 3]> {
        self.shape.coordinates(site)
    }

    /// Return wrapped `(minus, plus)` periodic neighbors along x, y, and z for an in-bounds site.
    pub const fn neighbors(self, site: usize) -> Option<([usize; 3], [usize; 3])> {
        self.shape.neighbors(site)
    }
}

/// A reduced exact fraction with a positive denominator and a symmetric
/// numerator range from `-i128::MAX` to `i128::MAX`.
///
/// This Tier-1 type is independent of IEEE 754 floating-point conversions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExactRational {
    numerator: i128,
    denominator: NonZeroU128,
}

impl ExactRational {
    /// The additive identity, represented as `0/1`.
    pub const ZERO: Self = Self::integer(0);

    /// The multiplicative identity, represented as `1/1`.
    pub const ONE: Self = Self::integer(1);

    /// Reduce a signed fraction, returning `None` if its reduced numerator
    /// exceeds `-i128::MAX..=i128::MAX`.
    pub fn new(numerator: i128, denominator: NonZeroU128) -> Option<Self> {
        let magnitude = numerator.unsigned_abs();
        let denominator = denominator.get();
        let factor = gcd(magnitude, denominator);
        Self::from_reduced(magnitude / factor, denominator / factor, numerator < 0)
    }

    /// Represent a 64-bit signed integer exactly.
    pub const fn integer(value: i64) -> Self {
        Self {
            numerator: value as i128,
            denominator: NonZeroU128::MIN,
        }
    }

    /// The reduced signed numerator.
    pub const fn numerator(self) -> i128 {
        self.numerator
    }

    /// The reduced positive denominator.
    pub const fn denominator(self) -> NonZeroU128 {
        self.denominator
    }

    /// Exact negation (infallible because the numerator range is symmetric).
    pub const fn neg(self) -> Self {
        Self {
            numerator: -self.numerator,
            ..self
        }
    }

    /// Exact absolute value (infallible because the numerator range is symmetric).
    pub const fn abs(self) -> Self {
        Self {
            numerator: self.numerator.abs(),
            ..self
        }
    }

    /// Checked exact sum, returning `None` on word overflow.
    pub fn checked_add(self, other: Self) -> Option<Self> {
        let left_denominator = self.denominator.get();
        let right_denominator = other.denominator.get();
        let shared = gcd(left_denominator, right_denominator);
        let left = self
            .numerator
            .unsigned_abs()
            .checked_mul(right_denominator / shared)?;
        let right = other
            .numerator
            .unsigned_abs()
            .checked_mul(left_denominator / shared)?;
        let left_negative = self.numerator < 0;
        let right_negative = other.numerator < 0;
        let (magnitude, negative) = if left_negative == right_negative {
            (left.checked_add(right)?, left_negative)
        } else if left >= right {
            (left - right, left_negative)
        } else {
            (right - left, right_negative)
        };

        // Only factors of the shared divisor can still cancel.
        let factor = gcd(magnitude, shared);
        let denominator = (left_denominator / factor).checked_mul(right_denominator / shared)?;
        Self::from_reduced(magnitude / factor, denominator, negative)
    }

    /// Checked exact difference, returning `None` on word overflow.
    pub fn checked_sub(self, other: Self) -> Option<Self> {
        self.checked_add(other.neg())
    }

    /// Checked exact product, returning `None` on word overflow.
    pub fn checked_mul(self, other: Self) -> Option<Self> {
        Self::product_over([self, other], [])
    }

    /// Checked exact quotient, returning `None` on division by zero or word overflow.
    pub fn checked_div(self, other: Self) -> Option<Self> {
        Self::product_over([self], [other])
    }

    /// Cancel across a finite product and quotient before multiplying the reduced words.
    pub fn product_over<const N: usize, const D: usize>(
        factors: [Self; N],
        divisors: [Self; D],
    ) -> Option<Self> {
        if divisors.contains(&Self::ZERO) {
            return None;
        }
        if factors.contains(&Self::ZERO) {
            return Some(Self::ZERO);
        }
        let negative = factors
            .iter()
            .chain(&divisors)
            .fold(false, |negative, factor| negative != (factor.numerator < 0));
        let mut numerators = factors.map(|factor| factor.numerator.unsigned_abs());
        let mut denominators = factors.map(|factor| factor.denominator.get());
        let mut reciprocal_numerators = divisors.map(|divisor| divisor.denominator.get());
        let mut reciprocal_denominators = divisors.map(|divisor| divisor.numerator.unsigned_abs());

        for numerator in numerators.iter_mut().chain(&mut reciprocal_numerators) {
            for denominator in denominators.iter_mut().chain(&mut reciprocal_denominators) {
                let factor = gcd(*numerator, *denominator);
                *numerator /= factor;
                *denominator /= factor;
            }
        }
        let magnitude = numerators
            .into_iter()
            .chain(reciprocal_numerators)
            .try_fold(1, u128::checked_mul)?;
        let denominator = denominators
            .into_iter()
            .chain(reciprocal_denominators)
            .try_fold(1, u128::checked_mul)?;
        Self::from_reduced(magnitude, denominator, negative)
    }

    fn from_reduced(magnitude: u128, denominator: u128, negative: bool) -> Option<Self> {
        let magnitude = i128::try_from(magnitude).ok()?;
        Some(Self {
            numerator: if negative { -magnitude } else { magnitude },
            denominator: NonZeroU128::new(denominator)?,
        })
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        let mut reverse = self.numerator < 0;
        if reverse != (other.numerator < 0) {
            return self.numerator.cmp(&other.numerator);
        }

        let mut left = self.numerator.unsigned_abs();
        let mut left_denominator = self.denominator.get();
        let mut right = other.numerator.unsigned_abs();
        let mut right_denominator = other.denominator.get();
        loop {
            let mut order = (left / left_denominator).cmp(&(right / right_denominator));
            if order == Ordering::Equal {
                let left_remainder = left % left_denominator;
                let right_remainder = right % right_denominator;
                if left_remainder != 0 && right_remainder != 0 {
                    // Equal integer parts leave the reciprocals of the fractions to compare.
                    (left, left_denominator) = (left_denominator, left_remainder);
                    (right, right_denominator) = (right_denominator, right_remainder);
                    reverse = !reverse;
                    continue;
                }
                order = left_remainder.cmp(&right_remainder);
            }
            return if reverse { order.reverse() } else { order };
        }
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for ExactRational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator == NonZeroU128::MIN {
            write!(f, "{}", self.numerator)
        } else {
            write!(f, "{}/{}", self.numerator, self.denominator)
        }
    }
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

/// Inclusive signed 128-bit integer interval `[lower, upper]` in caller-defined units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedI128Interval {
    lower: i128,
    upper: i128,
}

impl SignedI128Interval {
    /// Admit ordered endpoints `lower <= upper`.
    pub const fn new(lower: i128, upper: i128) -> Option<Self> {
        if lower <= upper {
            Some(Self { lower, upper })
        } else {
            None
        }
    }

    /// Represent an exact point interval `[value, value]`.
    pub const fn exact(value: i128) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    /// Convert a nonnegative [`HeatInterval`] when both endpoints fit in `i128`.
    pub fn from_heat_interval(interval: HeatInterval) -> Option<Self> {
        let (lower, upper) = interval.bounds();
        Self::new(i128::try_from(lower).ok()?, i128::try_from(upper).ok()?)
    }

    /// Return the inclusive `(lower, upper)` endpoints.
    pub const fn bounds(self) -> (i128, i128) {
        (self.lower, self.upper)
    }

    /// Return the inclusive lower endpoint.
    pub const fn lower(self) -> i128 {
        self.lower
    }

    /// Return the inclusive upper endpoint.
    pub const fn upper(self) -> i128 {
        self.upper
    }

    /// Checked interval sum.
    pub fn checked_add(self, other: Self) -> Option<Self> {
        Some(Self {
            lower: self.lower.checked_add(other.lower)?,
            upper: self.upper.checked_add(other.upper)?,
        })
    }

    /// Checked interval difference.
    pub fn checked_sub(self, other: Self) -> Option<Self> {
        Some(Self {
            lower: self.lower.checked_sub(other.upper)?,
            upper: self.upper.checked_sub(other.lower)?,
        })
    }

    /// Checked interval product.
    pub fn checked_mul(self, other: Self) -> Option<Self> {
        let first = self.lower.checked_mul(other.lower)?;
        let second = self.lower.checked_mul(other.upper)?;
        let third = self.upper.checked_mul(other.lower)?;
        let fourth = self.upper.checked_mul(other.upper)?;
        Some(Self {
            lower: first.min(second).min(third).min(fourth),
            upper: first.max(second).max(third).max(fourth),
        })
    }

    /// Checked interval square, tightening the lower bound to zero when `0` is enclosed.
    pub fn checked_square(self) -> Option<Self> {
        let first = self.lower.checked_mul(self.lower)?;
        let second = self.upper.checked_mul(self.upper)?;
        let lower = if self.lower <= 0 && 0 <= self.upper {
            0
        } else {
            first.min(second)
        };
        Some(Self {
            lower,
            upper: first.max(second),
        })
    }

    /// Checked interval negation.
    pub fn checked_neg(self) -> Option<Self> {
        Some(Self {
            lower: self.upper.checked_neg()?,
            upper: self.lower.checked_neg()?,
        })
    }

    /// Clamp both endpoints below at zero.
    pub const fn positive_part(self) -> Self {
        Self {
            lower: if self.lower > 0 { self.lower } else { 0 },
            upper: if self.upper > 0 { self.upper } else { 0 },
        }
    }

    /// Maximum absolute endpoint magnitude.
    pub const fn magnitude(self) -> u128 {
        let lo = self.lower.unsigned_abs();
        let hi = self.upper.unsigned_abs();
        if lo > hi { lo } else { hi }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn periodic_shape_indexing_and_neighbors_round_trip() {
        let shape = PeriodicShape::new([3, 2, 4], 64).unwrap();
        assert_eq!(shape.extents(), [3, 2, 4]);
        assert_eq!(shape.plane(), 6);
        assert_eq!(shape.site_count(), 24);
        assert_eq!(shape.checked_index([3, 0, 0]), None);
        assert_eq!(shape.coordinates(24), None);
        assert_eq!(shape.neighbors(24), None);

        for z in 0..4 {
            for y in 0..2 {
                for x in 0..3 {
                    let site = shape.checked_index([x, y, z]).unwrap();
                    assert_eq!(shape.coordinates(site), Some([x, y, z]));
                    let (minus, plus) = shape.neighbors(site).unwrap();
                    assert_eq!(minus[0], shape.checked_index([(x + 2) % 3, y, z]).unwrap());
                    assert_eq!(plus[0], shape.checked_index([(x + 1) % 3, y, z]).unwrap());
                    assert_eq!(minus[1], shape.checked_index([x, (y + 1) % 2, z]).unwrap());
                    assert_eq!(plus[1], shape.checked_index([x, (y + 1) % 2, z]).unwrap());
                    assert_eq!(minus[2], shape.checked_index([x, y, (z + 3) % 4]).unwrap());
                    assert_eq!(plus[2], shape.checked_index([x, y, (z + 1) % 4]).unwrap());
                }
            }
        }
    }

    #[test]
    fn periodic_shape_rejects_empty_overflow_and_over_limit() {
        assert_eq!(
            PeriodicShape::new([2, 0, 3], 16),
            Err(PeriodicShapeError::EmptyAxis { axis: 1 })
        );
        assert_eq!(
            PeriodicShape::new([usize::MAX, 2, 1], u32::MAX),
            Err(PeriodicShapeError::SiteCountOverflow)
        );
        assert_eq!(
            PeriodicShape::new([3, 3, 3], 26),
            Err(PeriodicShapeError::SiteLimit {
                count: 27,
                limit: 26,
            })
        );
    }

    #[test]
    fn periodic_shape_singleton_axes_wrap_to_self() {
        let singleton = PeriodicShape::new([1, 1, 1], 1).unwrap();
        assert_eq!(singleton.checked_index([0, 0, 0]), Some(0));
        assert_eq!(singleton.coordinates(0), Some([0, 0, 0]));
        assert_eq!(singleton.neighbors(0), Some(([0, 0, 0], [0, 0, 0])));
    }

    #[test]
    fn periodic_grid_computes_volume_without_overflow() {
        let max_len = NonZeroU8::new(255).unwrap();
        let grid = PeriodicGrid::new([2, 2, 2], [max_len; 3], 8).unwrap();
        assert_eq!(grid.cell_volume(), 255 * 255 * 255);
        assert_eq!(grid.axis_lengths(), [255, 255, 255]);
    }

    #[test]
    fn exact_rational_arithmetic_and_ordering() {
        let half = ExactRational::new(2, NonZeroU128::new(4).unwrap()).unwrap();
        let third = ExactRational::new(-3, NonZeroU128::new(9).unwrap()).unwrap();
        assert_eq!(half.numerator(), 1);
        assert_eq!(half.denominator().get(), 2);
        assert_eq!(third.to_string(), "-1/3");
        assert!(third < ExactRational::ZERO);
        assert!(ExactRational::ZERO < half);
        assert_eq!(
            half.checked_add(third),
            ExactRational::new(1, NonZeroU128::new(6).unwrap())
        );
        assert_eq!(
            half.checked_sub(third),
            ExactRational::new(5, NonZeroU128::new(6).unwrap())
        );
        assert_eq!(
            half.checked_mul(third),
            ExactRational::new(-1, NonZeroU128::new(6).unwrap())
        );
        assert_eq!(
            half.checked_div(third),
            ExactRational::new(-3, NonZeroU128::new(2).unwrap())
        );
        assert_eq!(half.checked_div(ExactRational::ZERO), None);
        assert_eq!(ExactRational::new(i128::MIN, NonZeroU128::MIN), None);

        // Same-sign ordering with equal integer parts (continued-fraction reciprocal steps)
        // and full-width denominators that would overflow naive cross-multiplication.
        let wide_den = NonZeroU128::new(i128::MAX as u128).unwrap();
        let wide_den_minus_one = NonZeroU128::new((i128::MAX as u128) - 1).unwrap();
        let near_one_a = ExactRational::new(i128::MAX - 1, wide_den).unwrap();
        let near_one_b = ExactRational::new(i128::MAX - 2, wide_den_minus_one).unwrap();
        assert!(near_one_b < near_one_a);
        assert!(near_one_a.neg() < near_one_b.neg());
        let seven_fifths = ExactRational::new(7, NonZeroU128::new(5).unwrap()).unwrap();
        let ten_sevenths = ExactRational::new(10, NonZeroU128::new(7).unwrap()).unwrap();
        assert!(seven_fifths < ten_sevenths);
        assert!(ten_sevenths.neg() < seven_fifths.neg());

        // Cross-cancellation across large factors avoids intermediate overflow.
        let big = ExactRational::new(i128::MAX - 1, wide_den).unwrap();
        assert_eq!(
            ExactRational::product_over([big, ExactRational::integer(3)], [big]),
            Some(ExactRational::integer(3))
        );
        assert_eq!(
            ExactRational::product_over([ExactRational::ZERO, big], [big]),
            Some(ExactRational::ZERO)
        );
        assert_eq!(
            ExactRational::product_over([big], [ExactRational::ZERO]),
            None
        );
        // Overflow in reduced addition and multiplication returns None.
        let max_int = ExactRational::new(i128::MAX, NonZeroU128::MIN).unwrap();
        assert_eq!(max_int.checked_add(ExactRational::ONE), None);
        assert_eq!(max_int.checked_mul(ExactRational::integer(2)), None);
    }

    #[test]
    fn signed_i128_interval_heat_conversion_and_bounds() {
        let heat = HeatInterval::new(10, 42).unwrap();
        let iv = SignedI128Interval::from_heat_interval(heat).unwrap();
        assert_eq!(iv.bounds(), (10, 42));
        assert_eq!(iv.lower(), 10);
        assert_eq!(iv.upper(), 42);
        let too_wide = HeatInterval::new(0, u128::MAX).unwrap();
        assert_eq!(SignedI128Interval::from_heat_interval(too_wide), None);
        assert_eq!(SignedI128Interval::new(5, 4), None);

        // Zero-crossing, negative, and positive squares plus mixed-sign ops and overflow boundaries.
        let crossing = SignedI128Interval::new(-3, 2).unwrap();
        assert_eq!(crossing.checked_square().unwrap().bounds(), (0, 9));
        assert_eq!(crossing.positive_part().bounds(), (0, 2));
        let neg_only = SignedI128Interval::new(-4, -2).unwrap();
        assert_eq!(neg_only.checked_square().unwrap().bounds(), (4, 16));
        let pos_only = SignedI128Interval::new(2, 4).unwrap();
        assert_eq!(pos_only.checked_square().unwrap().bounds(), (4, 16));
        assert_eq!(crossing.checked_mul(neg_only).unwrap().bounds(), (-8, 12));
        assert_eq!(crossing.checked_sub(neg_only).unwrap().bounds(), (-1, 6));

        let max_iv = SignedI128Interval::exact(i128::MAX);
        let min_iv = SignedI128Interval::exact(i128::MIN);
        assert_eq!(max_iv.checked_add(SignedI128Interval::exact(1)), None);
        assert_eq!(min_iv.checked_sub(SignedI128Interval::exact(1)), None);
        assert_eq!(max_iv.checked_mul(SignedI128Interval::exact(2)), None);
        assert_eq!(max_iv.checked_square(), None);
        assert_eq!(min_iv.checked_neg(), None);
        assert_eq!(min_iv.magnitude(), 1 << 127);
    }
}

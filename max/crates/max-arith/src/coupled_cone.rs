//! Deterministic verifiers for relational invariant triangles and binary
//! integer-depth offset sectors.
//!
//! These kernels handle two exact coupled multi-depth structures:
//! - [`verify_symmetric_triangle`]: certifies that the relational invariant
//!   triangle `0 <= 2y <= x <= x_cap` contains the anchor `(mu + eps, eps)` and
//!   is closed under the irrational-eigenvalue step
//!   `(x, y) -> ((mu + eps) * x + eps * y, eps * x + (mu - eps) * y)` without
//!   evaluating radicals.
//! - [`verify_binary_offset_sectors`]: certifies that a factored single-base
//!   quadratic `R(u, v) = (u - c1 * v) * (u - c2 * v)` (`0 < c1 <= c2`) is
//!   nonnegative for every integer depth pair `(h, j)` with `u = base^h`,
//!   `v = base^j` (`0 < base < 1`) via the two-sector integer split `h >= j`
//!   and `h < j`.

use core::fmt;

use crate::rational::Rational;

/// Proof-carrying summary returned when the relational triangle
/// `0 <= 2y <= x <= x_cap` is verified invariant and contains its anchor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedTriangle2 {
    x_cap: Rational,
}

impl VerifiedTriangle2 {
    /// Verified upper bound `x_cap` on the leading coordinate `x`.
    #[must_use]
    pub const fn x_cap(self) -> Rational {
        self.x_cap
    }
}

/// Proof-carrying summary returned when the binary integer offset split
/// certifies `R(base^h, base^j) >= 0` across all `h, j >= 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedOffsetSectors {
    base: Rational,
    c1: Rational,
    c2: Rational,
}

impl VerifiedOffsetSectors {
    /// Verified contraction base `0 < base < 1`.
    #[must_use]
    pub const fn base(self) -> Rational {
        self.base
    }

    /// Lower root ratio `c1`.
    #[must_use]
    pub const fn c1(self) -> Rational {
        self.c1
    }

    /// Upper root ratio `c2`.
    #[must_use]
    pub const fn c2(self) -> Rational {
        self.c2
    }
}

/// Deterministic failure reason for relational triangle or offset sector checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoupledConeError {
    /// Triangle cap `x_cap` must be strictly positive.
    NonPositiveCap,
    /// Anchor `(mu + eps, eps)` fell outside `0 <= 2y <= x <= x_cap`.
    AnchorOutsideTriangle,
    /// Image of a triangle vertex violated `0 <= 2y' <= x' <= x_cap`.
    VertexImageOutsideTriangle {
        /// Vertex index (`1` for `(x_cap, 0)`, `2` for `(x_cap, x_cap / 2)`).
        vertex: usize,
    },
    /// Contraction base must satisfy `0 < base < 1`.
    InvalidBase,
    /// Factor ratios must satisfy `0 < c1 <= c2`.
    InvalidRatios,
    /// Sufficient lower-sector separation check (`1 <= c1`) failed for `h >= j` (`u / v <= 1`).
    LowerSectorNotSeparated,
    /// Sufficient upper-sector separation check (`c2 * base <= 1`) failed for `h < j` (`v / u <= base`).
    UpperSectorNotSeparated,
    /// Exact bounded arithmetic overflowed.
    Overflow,
}

impl fmt::Display for CoupledConeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NonPositiveCap => write!(f, "triangle cap x_cap must be positive"),
            Self::AnchorOutsideTriangle => {
                write!(
                    f,
                    "anchor (mu + eps, eps) lies outside 0 <= 2y <= x <= x_cap"
                )
            }
            Self::VertexImageOutsideTriangle { vertex } => write!(
                f,
                "image of triangle vertex {vertex} leaves 0 <= 2y <= x <= x_cap"
            ),
            Self::InvalidBase => write!(f, "contraction base must satisfy 0 < base < 1"),
            Self::InvalidRatios => write!(f, "factor ratios must satisfy 0 < c1 <= c2"),
            Self::LowerSectorNotSeparated => {
                write!(f, "lower sector h >= j requires 1 <= c1")
            }
            Self::UpperSectorNotSeparated => {
                write!(f, "upper sector h < j requires c2 * base <= 1")
            }
            Self::Overflow => write!(f, "exact bounded arithmetic overflowed"),
        }
    }
}

const fn in_triangle(x: Rational, y: Rational, x_cap: Rational) -> Option<bool> {
    if y.is_negative() {
        return Some(false);
    }
    let Some(two_y) = y.checked_add(y) else {
        return None;
    };
    let Some(le_x) = two_y.checked_le(x) else {
        return None;
    };
    let Some(le_cap) = x.checked_le(x_cap) else {
        return None;
    };
    Some(le_x && le_cap)
}

const fn step_symmetric(
    mu: Rational,
    eps: Rational,
    x: Rational,
    y: Rational,
) -> Option<(Rational, Rational)> {
    let Some(plus) = mu.checked_add(eps) else {
        return None;
    };
    let Some(minus) = mu.checked_sub(eps) else {
        return None;
    };
    let Some(px) = plus.checked_mul(x) else {
        return None;
    };
    let Some(ey) = eps.checked_mul(y) else {
        return None;
    };
    let Some(next_x) = px.checked_add(ey) else {
        return None;
    };
    let Some(ex) = eps.checked_mul(x) else {
        return None;
    };
    let Some(my) = minus.checked_mul(y) else {
        return None;
    };
    let Some(next_y) = ex.checked_add(my) else {
        return None;
    };
    Some((next_x, next_y))
}

/// Verify that `0 <= 2y <= x <= x_cap` contains the anchor `(mu + eps, eps)`
/// and is invariant under the linear step `(x, y) -> ((mu + eps) x + eps y, eps x + (mu - eps) y)`.
///
/// By convexity and linearity, invariance at the three extreme points `(0, 0)`,
/// `(x_cap, 0)`, and `(x_cap, x_cap / 2)` implies invariance on the entire
/// triangle.
pub const fn verify_symmetric_triangle(
    mu: Rational,
    eps: Rational,
    x_cap: Rational,
) -> Result<VerifiedTriangle2, CoupledConeError> {
    if !x_cap.is_positive() {
        return Err(CoupledConeError::NonPositiveCap);
    }
    let Some(anchor_x) = mu.checked_add(eps) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some(anchor_ok) = in_triangle(anchor_x, eps, x_cap) else {
        return Err(CoupledConeError::Overflow);
    };
    if !anchor_ok {
        return Err(CoupledConeError::AnchorOutsideTriangle);
    }

    // Vertex 1: (x_cap, 0).
    let Some((v1x, v1y)) = step_symmetric(mu, eps, x_cap, Rational::ZERO) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some(v1_ok) = in_triangle(v1x, v1y, x_cap) else {
        return Err(CoupledConeError::Overflow);
    };
    if !v1_ok {
        return Err(CoupledConeError::VertexImageOutsideTriangle { vertex: 1 });
    }

    // Vertex 2: (x_cap, x_cap / 2).
    let Some(half) = Rational::from_word(1, 2) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some(half_cap) = x_cap.checked_mul(half) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some((v2x, v2y)) = step_symmetric(mu, eps, x_cap, half_cap) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some(v2_ok) = in_triangle(v2x, v2y, x_cap) else {
        return Err(CoupledConeError::Overflow);
    };
    if !v2_ok {
        return Err(CoupledConeError::VertexImageOutsideTriangle { vertex: 2 });
    }

    Ok(VerifiedTriangle2 { x_cap })
}

/// Verify that the two integer offset sectors `h >= j` and `h < j` certify
/// `(base^h - c1 * base^j) * (base^h - c2 * base^j) >= 0` for all `h, j >= 0`.
///
/// On `h >= j`, `w = base^(h - j) in (0, 1]`, so `1 <= c1 <= c2` ensures
/// `(w - c1) * (w - c2) = (c1 - w) * (c2 - w) >= 0`.
/// On `h < j`, `v = u * base * w` with `w = base^(j - h - 1) in (0, 1]`, so
/// `c2 * base <= 1` ensures `(1 - c1 * base * w) * (1 - c2 * base * w) >= 0`.
pub const fn verify_binary_offset_sectors(
    base: Rational,
    c1: Rational,
    c2: Rational,
) -> Result<VerifiedOffsetSectors, CoupledConeError> {
    let Some(base_lt_one) = base.checked_lt(Rational::ONE) else {
        return Err(CoupledConeError::Overflow);
    };
    if !base.is_positive() || !base_lt_one {
        return Err(CoupledConeError::InvalidBase);
    }
    let Some(ordered) = c1.checked_le(c2) else {
        return Err(CoupledConeError::Overflow);
    };
    if !c1.is_positive() || !ordered {
        return Err(CoupledConeError::InvalidRatios);
    }
    let Some(lower_ok) = Rational::ONE.checked_le(c1) else {
        return Err(CoupledConeError::Overflow);
    };
    if !lower_ok {
        return Err(CoupledConeError::LowerSectorNotSeparated);
    }
    let Some(prod) = c2.checked_mul(base) else {
        return Err(CoupledConeError::Overflow);
    };
    let Some(upper_ok) = prod.checked_le(Rational::ONE) else {
        return Err(CoupledConeError::Overflow);
    };
    if !upper_ok {
        return Err(CoupledConeError::UpperSectorNotSeparated);
    }
    Ok(VerifiedOffsetSectors { base, c1, c2 })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: u64) -> Rational {
        Rational::from_word(n, d).unwrap()
    }

    #[test]
    fn benchmark_c1_coalescing_triangle_passes() {
        let mu = q(1, 2);
        let x_cap = q(5, 8);
        for num in [0_i64, 1, 16, 128] {
            let eps = q(num, 1024);
            let verified = verify_symmetric_triangle(mu, eps, x_cap).unwrap();
            assert_eq!(verified.x_cap(), x_cap);
        }
        // eps = 1/4 places anchor (3/4, 1/4) outside x <= 5/8.
        assert_eq!(
            verify_symmetric_triangle(mu, q(1, 4), x_cap),
            Err(CoupledConeError::AnchorOutsideTriangle)
        );
        // Non-positive cap rejected first.
        assert_eq!(
            verify_symmetric_triangle(mu, q(1, 8), Rational::ZERO),
            Err(CoupledConeError::NonPositiveCap)
        );
        // Vertex 1 image leaves triangle: mu = 3/2, eps = 0, x_cap = 2 -> anchor (3/2, 0) ok,
        // T(2, 0) = (3, 0) > 2.
        assert_eq!(
            verify_symmetric_triangle(q(3, 2), Rational::ZERO, Rational::from_int(2)),
            Err(CoupledConeError::VertexImageOutsideTriangle { vertex: 1 })
        );
        // Vertex 2 image leaves triangle: mu = 3/4, eps = 1/4, x_cap = 1 -> anchor (1, 1/4) ok,
        // T(1, 0) = (1, 1/4) ok, T(1, 1/2) = (9/8, 1/2) > 1.
        assert_eq!(
            verify_symmetric_triangle(q(3, 4), q(1, 4), Rational::ONE),
            Err(CoupledConeError::VertexImageOutsideTriangle { vertex: 2 })
        );
    }

    #[test]
    fn benchmark_c3_binary_offset_sectors_pass_and_reject_unsafe_base() {
        let verified =
            verify_binary_offset_sectors(q(1, 4), Rational::from_int(2), Rational::from_int(3))
                .unwrap();
        assert_eq!(verified.base(), q(1, 4));
        assert_eq!(verified.c1(), Rational::from_int(2));
        assert_eq!(verified.c2(), Rational::from_int(3));

        // Unsafe base 2/5 actually enters (2, 3): at h = 0, j = 1, u / v = 5/2 gives
        // (1 - 2*(2/5)) * (1 - 3*(2/5)) = -1/25 < 0.
        assert_eq!(
            verify_binary_offset_sectors(q(2, 5), Rational::from_int(2), Rational::from_int(3)),
            Err(CoupledConeError::UpperSectorNotSeparated)
        );
        // Base 1/2 also fails the sufficient upper-sector criterion because 3 * (1/2) > 1.
        assert_eq!(
            verify_binary_offset_sectors(q(1, 2), Rational::from_int(2), Rational::from_int(3)),
            Err(CoupledConeError::UpperSectorNotSeparated)
        );
        // c1 < 1 fails lower sector.
        assert_eq!(
            verify_binary_offset_sectors(q(1, 4), q(1, 2), Rational::from_int(3)),
            Err(CoupledConeError::LowerSectorNotSeparated)
        );
        // Invalid bases and ratios.
        assert_eq!(
            verify_binary_offset_sectors(Rational::ZERO, Rational::ONE, Rational::from_int(2)),
            Err(CoupledConeError::InvalidBase)
        );
        assert_eq!(
            verify_binary_offset_sectors(Rational::ONE, Rational::ONE, Rational::from_int(2)),
            Err(CoupledConeError::InvalidBase)
        );
        assert_eq!(
            verify_binary_offset_sectors(q(1, 4), Rational::ZERO, Rational::from_int(2)),
            Err(CoupledConeError::InvalidRatios)
        );
        assert_eq!(
            verify_binary_offset_sectors(q(1, 4), Rational::from_int(3), Rational::from_int(2)),
            Err(CoupledConeError::InvalidRatios)
        );
    }
}

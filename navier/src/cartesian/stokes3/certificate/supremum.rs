//! Exact screens for the supremum of a real vector trigonometric polynomial.
//!
//! A [`Polynomial`] stores `G(x) = sum_(l in Lambda) g_l e^(2 pi i l·x)` on
//! the period-one torus with `g_l in C^3` and `g_(-l) = conj(g_l)`, as the
//! real zero mode `g_0` and one coefficient per positive representative `l`
//! (first nonzero coordinate positive). [`Screens::evaluate`] gives, with
//! `S = sup_x ||G(x)||_2`,
//!
//! ```text
//! R_G^2 = ||g_0||^2 + 2 sum_(l in Lambda+) ||g_l||^2 <= S^2              (exact)
//! S <= ||g_0|| + sum_(l in Lambda+) 2 sqrt(lambda_max(Gram(Re g_l, Im g_l)))    (outward)
//! S <= || ( |g_0,j| + 2 sum_l |g_(l,j)| )_j ||                            (component, outward)
//! ```
//!
//! The first is Parseval with no volume factor. In the second,
//! `max_theta ||g e^(i theta) + conj(g) e^(-i theta)||` is exactly
//! `2 sqrt(lambda_max)` for the 2x2 Gram matrix `[[a, b], [b, c]]`,
//! `a = ||Re g||^2`, `b = Re g · Im g`, `c = ||Im g||^2`, and
//! `lambda_max = (a + c)/2 + sqrt(((a - c)/2)^2 + b^2)`. Neither upper
//! dominates the other, so [`Screens::best_upper`] is their minimum.
//!
//! A polynomial names the normal axis and terminal time of its traction case;
//! [`Screens::judge`] refuses a [`Room`] of another axis or time, and
//! otherwise compares against `r = tau - B - eta`: room success when the
//! upper is at most `r`, room refuted when `R_G^2 > r^2`.
//! A refuted room disproves only the sufficient sum-form certificate, never
//! the physical case.
//!
//! The coordinates are a [`Scalar`]: exact points, or [`Interval`]s for an
//! enclosed spectrum ([`BoxPolynomial`], [`Screens::evaluate_box`]). A box
//! enters the RMS through per-coordinate lower magnitudes and the triangles
//! through upper magnitudes, with `|b|` from the interval of
//! `sum_j re_j im_j`; a degenerate box reproduces the point screens exactly.
//! [`fold_symmetric_rows`] folds the full symmetric family into
//! conjugate storage.
//!
//! The verdict also carries a [`PhysicalStatus`] on the full torus and on the
//! native grid, the latter through the exact norming factor
//! [`NormingFactor`].
//!
//! Not supplied here: the tensor grid evaluator and a located witness.

mod fold;
mod interval;
mod native;
mod screen;

pub use fold::{FoldedSpectrum, SupplierFlags, SymmetricRow, fold_symmetric_rows};
pub use interval::{Interval, Scalar};
pub use native::{NATIVE_GRID, NormingFactor};
pub use screen::{
    NativeStatus, PhysicalStatus, Room, RoomProvenance, SUPREMUM_PRECISION_BITS, ScreenJudgment,
    ScreenVerdict, Screens, TorusStatus,
};

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::verdict::admitted;
use crate::cartesian::Axis3;

/// An integer frequency vector `l in Z^3`.
pub type Mode = [i32; 3];

/// A nonzero mode whose first nonzero coordinate is positive: one
/// representative of each conjugate pair `{l, -l}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PositiveRepresentative(Mode);

impl PositiveRepresentative {
    /// Refuses the zero mode and modes whose first nonzero coordinate is negative.
    pub fn new(mode: Mode) -> Result<Self, CertificateRefusal> {
        match mode.iter().find(|&&n| n != 0) {
            Some(&n) if n > 0 => Ok(Self(mode)),
            _ => Err(CertificateRefusal::NonPositiveRepresentative { mode }),
        }
    }

    pub fn mode(self) -> Mode {
        self.0
    }
}

/// A coefficient `g_l = re + i im in C^3` with [`Scalar`] coordinates.
///
/// Width is checked when a [`Polynomial`] admits it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Coefficient<S> {
    pub re: [S; 3],
    pub im: [S; 3],
}

/// An exact point coefficient.
pub type ComplexCoefficient = Coefficient<CertificateRational>;

/// An enclosed coefficient: each coordinate an [`Interval`].
pub type BoxCoefficient = Coefficient<Interval>;

impl<S: Scalar> Coefficient<S> {
    pub fn zero() -> Self {
        Self {
            re: std::array::from_fn(|_| S::zero()),
            im: std::array::from_fn(|_| S::zero()),
        }
    }
}

impl ComplexCoefficient {
    /// The degenerate box `[x, x]` of every coordinate.
    pub fn to_box(&self) -> BoxCoefficient {
        BoxCoefficient {
            re: self.re.clone().map(Interval::point),
            im: self.im.clone().map(Interval::point),
        }
    }

    fn map2(&self, other: &Self, f: Combine<'_>) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            re: componentwise(&self.re, &other.re, f)?,
            im: componentwise(&self.im, &other.im, f)?,
        })
    }
}

type Combine<'a> = &'a dyn Fn(
    &CertificateRational,
    &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal>;

fn componentwise(
    left: &[CertificateRational; 3],
    right: &[CertificateRational; 3],
    f: Combine<'_>,
) -> Result<[CertificateRational; 3], CertificateRefusal> {
    let [a, b, c] = [0, 1, 2].map(|j| f(&left[j], &right[j]));
    Ok([a?, b?, c?])
}

/// A real trigonometric polynomial in conjugate storage with a declared
/// coordinate degree bound `|l_j| <= degree_j` for every mode, for the
/// traction case on one normal axis at one positive terminal time.
///
/// Modes are kept in ascending order, each at most once; every coordinate
/// (both endpoints of an interval) is admitted below `2^OPERAND_BITS`.
/// `Polynomial` alone has exact point coefficients; [`BoxPolynomial`]
/// encloses them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Polynomial<S = CertificateRational> {
    axis: Axis3,
    time: CertificateRational,
    degree: [u32; 3],
    zero: [S; 3],
    modes: Vec<(PositiveRepresentative, Coefficient<S>)>,
}

/// A polynomial with enclosed coefficients.
pub type BoxPolynomial = Polynomial<Interval>;

impl<S: Scalar> Polynomial<S> {
    /// Refuses a nonpositive time (`NonPositiveTime`), a repeated mode, a
    /// mode outside `degree`, and any coordinate wider than `OPERAND_BITS`.
    pub fn new(
        axis: Axis3,
        time: CertificateRational,
        degree: [u32; 3],
        zero: [S; 3],
        mut modes: Vec<(PositiveRepresentative, Coefficient<S>)>,
    ) -> Result<Self, CertificateRefusal> {
        admitted(&time)?;
        if time.is_negative() || time.is_zero() {
            return Err(CertificateRefusal::NonPositiveTime);
        }
        zero.iter().try_for_each(S::admit)?;
        for (mode, coefficient) in &modes {
            let l = mode.mode();
            if (0..3).any(|j| l[j].unsigned_abs() > degree[j]) {
                return Err(CertificateRefusal::DegreeExceeded { mode: l });
            }
            coefficient
                .re
                .iter()
                .chain(&coefficient.im)
                .try_for_each(S::admit)?;
        }
        modes.sort_by_key(|(mode, _)| *mode);
        if let Some(pair) = modes.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(CertificateRefusal::DuplicateMode {
                mode: pair[0].0.mode(),
            });
        }
        Ok(Self {
            axis,
            time,
            degree,
            zero,
            modes,
        })
    }

    /// The normal axis of the traction case.
    pub fn axis(&self) -> Axis3 {
        self.axis
    }

    /// The terminal time of the traction case.
    pub fn time(&self) -> &CertificateRational {
        &self.time
    }

    pub fn degree(&self) -> [u32; 3] {
        self.degree
    }

    /// The real zero-mode coefficient `g_0`.
    pub fn zero(&self) -> &[S; 3] {
        &self.zero
    }

    /// `(l, g_l)` over `Lambda+`, ascending in `l`.
    pub fn modes(&self) -> &[(PositiveRepresentative, Coefficient<S>)] {
        &self.modes
    }

    /// The coefficient of `mode`, if stored.
    pub fn coefficient(&self, mode: PositiveRepresentative) -> Option<&Coefficient<S>> {
        self.modes
            .binary_search_by_key(&mode, |(m, _)| *m)
            .ok()
            .map(|i| &self.modes[i].1)
    }
}

impl Polynomial {
    /// The same polynomial with every coordinate the degenerate box `[x, x]`.
    pub fn to_box(&self) -> BoxPolynomial {
        BoxPolynomial {
            axis: self.axis,
            time: self.time.clone(),
            degree: self.degree,
            zero: self.zero.clone().map(Interval::point),
            modes: self
                .modes
                .iter()
                .map(|(mode, g)| (*mode, g.to_box()))
                .collect(),
        }
    }

    /// `a - b` exactly; a mode absent from one operand has coefficient zero.
    /// The degree is the coordinatewise maximum. Refuses operands on
    /// different axes (`AxisMismatch`) or at different times
    /// (`TimeMismatch`), and a result coordinate wider than `OPERAND_BITS`.
    pub fn difference(a: &Self, b: &Self) -> Result<Self, CertificateRefusal> {
        Self::merge(a, b, &|x, y| Ok(x.subtract(y)?))
    }

    /// The extrapolation `(4 fine - coarse)/3` exactly, as [`Self::difference`]
    /// for absent modes, degree, refusals and width.
    pub fn combine(fine: &Self, coarse: &Self) -> Result<Self, CertificateRefusal> {
        let four = CertificateRational::integer(4);
        let third = CertificateRational::new(1, 3)?;
        Self::merge(fine, coarse, &|f, c| {
            Ok(four.multiply(f)?.subtract(c)?.multiply(&third)?)
        })
    }

    fn merge(left: &Self, right: &Self, f: Combine<'_>) -> Result<Self, CertificateRefusal> {
        if left.axis != right.axis {
            return Err(CertificateRefusal::AxisMismatch);
        }
        if left.time != right.time {
            return Err(CertificateRefusal::TimeMismatch);
        }
        let zero = componentwise(&left.zero, &right.zero, f)?;
        let absent = ComplexCoefficient::zero();
        let mut keys: Vec<_> = left
            .modes
            .iter()
            .chain(&right.modes)
            .map(|(m, _)| *m)
            .collect();
        keys.sort();
        keys.dedup();
        let modes = keys
            .into_iter()
            .map(|mode| {
                let x = left.coefficient(mode).unwrap_or(&absent);
                let y = right.coefficient(mode).unwrap_or(&absent);
                Ok((mode, x.map2(y, f)?))
            })
            .collect::<Result<Vec<_>, CertificateRefusal>>()?;
        let degree = [0, 1, 2].map(|j| left.degree[j].max(right.degree[j]));
        Self::new(left.axis, left.time.clone(), degree, zero, modes)
    }
}

#[cfg(test)]
mod tests;

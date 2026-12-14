//! Rational planar perspective-metric two-slab models and exact geometry helpers.
//!
//! Mirrors `Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.DualArc.Model`.

use navier_core::{CanonicalId, FrameError, FrameWriter};
use num_bigint::Sign;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use thiserror::Error;

use crate::poly::{
    PolyPair, RatPoly, RationalError, cmp_canonical_rational, eq_canonical_rational,
    eq_rational_safe, rational_gcd_work, rational_words, validate_rational,
};

/// Canonical domain tag for framed two-slab action models.
pub const SLAB_MODEL_ID_TAG: &str = "navier.action.slab-model.v1";

/// Maximum encoded canonical identity size for a [`SlabModel`].
pub const MAX_MODEL_ID_BYTES: usize = 16 * 1024;

/// Rational point `(x_1, x_2)` in `Q^2`.
#[derive(Clone, Debug)]
pub struct Point2 {
    pub x: BigRational,
    pub y: BigRational,
}

impl PartialEq for Point2 {
    fn eq(&self, other: &Self) -> bool {
        eq_rational_safe(&self.x, &other.x) && eq_rational_safe(&self.y, &other.y)
    }
}

impl Eq for Point2 {}

impl Point2 {
    /// Creates a rational planar point.
    pub fn new(x: BigRational, y: BigRational) -> Self {
        Self { x, y }
    }

    pub(crate) fn check_finite(&self) -> Result<(), RationalError> {
        validate_rational(&self.x)?;
        validate_rational(&self.y)
    }

    /// Checked exact inner product `self . other`; returns `Err` on any
    /// non-canonical or zero-denominator raw rational coordinate.
    pub fn try_dot(&self, other: &Self) -> Result<BigRational, RationalError> {
        self.check_finite()?;
        other.check_finite()?;
        Ok(self.dot(other))
    }

    /// Checked exact vector difference `self - other`; returns `Err` on any
    /// non-canonical or zero-denominator raw rational coordinate.
    pub fn try_sub(&self, other: &Self) -> Result<Self, RationalError> {
        self.check_finite()?;
        other.check_finite()?;
        Ok(self.sub(other))
    }

    /// Checked exact 2D cross product `self.x * other.y - self.y * other.x`;
    /// returns `Err` on any non-canonical or zero-denominator raw rational coordinate.
    pub fn try_cross(&self, other: &Self) -> Result<BigRational, RationalError> {
        self.check_finite()?;
        other.check_finite()?;
        Ok(self.cross(other))
    }

    /// Exact inner product `self . other` on validated canonical points.
    pub(crate) fn dot(&self, other: &Self) -> BigRational {
        &self.x * &other.x + &self.y * &other.y
    }

    /// Exact vector difference `self - other` on validated canonical points.
    pub(crate) fn sub(&self, other: &Self) -> Self {
        Self {
            x: &self.x - &other.x,
            y: &self.y - &other.y,
        }
    }

    /// Exact 2D cross product `self.x * other.y - self.y * other.x` on validated canonical points.
    pub(crate) fn cross(&self, other: &Self) -> BigRational {
        &self.x * &other.y - &self.y * &other.x
    }
}

/// One rational perspective term `v^T S v / m(x)` with symmetric `S` and affine mass `m`.
///
/// `S = [[s11, s12], [s12, s22]]`, `m(x) = base + slope . x`.
#[derive(Clone, Debug)]
pub struct RatTerm {
    pub s11: BigRational,
    pub s12: BigRational,
    pub s22: BigRational,
    pub base: BigRational,
    pub slope: Point2,
}

impl PartialEq for RatTerm {
    fn eq(&self, other: &Self) -> bool {
        eq_rational_safe(&self.s11, &other.s11)
            && eq_rational_safe(&self.s12, &other.s12)
            && eq_rational_safe(&self.s22, &other.s22)
            && eq_rational_safe(&self.base, &other.base)
            && self.slope == other.slope
    }
}

impl Eq for RatTerm {}

impl RatTerm {
    fn check_finite(&self) -> Result<(), RationalError> {
        validate_rational(&self.s11)?;
        validate_rational(&self.s12)?;
        validate_rational(&self.s22)?;
        validate_rational(&self.base)?;
        self.slope.check_finite()
    }

    /// Checked affine mass `m(w) = base + slope . w`; returns `Err` on any
    /// non-canonical or zero-denominator raw rational operand.
    pub fn try_mass(&self, w: &Point2) -> Result<BigRational, RationalError> {
        self.check_finite()?;
        w.check_finite()?;
        Ok(self.mass(w))
    }

    /// Checked exact positive-semidefiniteness check: `s11 >= 0`, `s22 >= 0`,
    /// `s12^2 <= s11 * s22`; returns `Err` on any non-canonical or zero-denominator entry.
    pub fn try_is_pos_semidef(&self) -> Result<bool, RationalError> {
        validate_rational(&self.s11)?;
        validate_rational(&self.s12)?;
        validate_rational(&self.s22)?;
        Ok(self.is_pos_semidef())
    }

    /// Checked polynomial `S z(u)` for a pair of local-time polynomials `z`.
    pub fn try_apply(&self, z: &PolyPair) -> Result<PolyPair, RationalError> {
        validate_rational(&self.s11)?;
        validate_rational(&self.s12)?;
        validate_rational(&self.s22)?;
        z[0].check_finite_coeffs()?;
        z[1].check_finite_coeffs()?;
        Ok(self.apply(z))
    }

    /// Checked polynomial `z(u)^T S z(u)` for a pair of local-time polynomials `z`.
    pub fn try_quad(&self, z: &PolyPair) -> Result<RatPoly, RationalError> {
        validate_rational(&self.s11)?;
        validate_rational(&self.s12)?;
        validate_rational(&self.s22)?;
        z[0].check_finite_coeffs()?;
        z[1].check_finite_coeffs()?;
        Ok(self.quad(z))
    }

    /// Checked polynomial mass `m(r(u)) = base + slope.x * r_1(u) + slope.y * r_2(u)`.
    pub fn try_mass_along(&self, r: &PolyPair) -> Result<RatPoly, RationalError> {
        validate_rational(&self.base)?;
        self.slope.check_finite()?;
        r[0].check_finite_coeffs()?;
        r[1].check_finite_coeffs()?;
        Ok(self.mass_along(r))
    }

    /// Affine mass `m(w) = base + slope . w` on validated canonical operands.
    pub(crate) fn mass(&self, w: &Point2) -> BigRational {
        &self.base + self.slope.dot(w)
    }

    /// Exact positive-semidefiniteness check on validated canonical entries:
    /// `s11 >= 0`, `s22 >= 0`, `s12^2 <= s11 * s22`.
    pub(crate) fn is_pos_semidef(&self) -> bool {
        !self.s11.is_negative()
            && !self.s22.is_negative()
            && !cmp_canonical_rational(&(&self.s12 * &self.s12), &(&self.s11 * &self.s22)).is_gt()
    }

    /// Polynomial `S z(u)` for validated canonical entries and polynomials.
    pub(crate) fn apply(&self, z: &PolyPair) -> PolyPair {
        let r0 = z[0].scale(&self.s11).add(&z[1].scale(&self.s12));
        let r1 = z[0].scale(&self.s12).add(&z[1].scale(&self.s22));
        [r0, r1]
    }

    /// Metered polynomial `S z(u)`, charging quadratic work before each
    /// per-coefficient scaling and addition.
    pub(crate) fn apply_metered<E>(
        &self,
        z: &PolyPair,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<PolyPair, E> {
        let r0_a = z[0].scale_metered(&self.s11, &mut charge)?;
        let r0_b = z[1].scale_metered(&self.s12, &mut charge)?;
        let r0 = r0_a.add_metered(&r0_b, &mut charge)?;
        let r1_a = z[0].scale_metered(&self.s12, &mut charge)?;
        let r1_b = z[1].scale_metered(&self.s22, &mut charge)?;
        let r1 = r1_a.add_metered(&r1_b, &mut charge)?;
        Ok([r0, r1])
    }

    /// Polynomial `z(u)^T S z(u)` for validated canonical entries and polynomials.
    pub(crate) fn quad(&self, z: &PolyPair) -> RatPoly {
        let mut acc = RatPoly::zero();
        if !self.s11.is_zero() && !z[0].is_zero() {
            acc = acc.add(&z[0].mul(&z[0]).scale(&self.s11));
        }
        if !self.s12.is_zero() && !z[0].is_zero() && !z[1].is_zero() {
            let two = BigRational::from_integer(2.into());
            acc = acc.add(&z[0].mul(&z[1]).scale(&(&two * &self.s12)));
        }
        if !self.s22.is_zero() && !z[1].is_zero() {
            acc = acc.add(&z[1].mul(&z[1]).scale(&self.s22));
        }
        acc
    }

    /// Metered polynomial `z(u)^T S z(u)`, reserving quadratic operand-width work
    /// before every product, scaling, and evolving coefficient addition.
    pub(crate) fn quad_metered<E>(
        &self,
        z: &PolyPair,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<RatPoly, E> {
        let mut acc = RatPoly::zero();
        if !self.s11.is_zero() && !z[0].is_zero() {
            let z0_sq = z[0].mul_metered(&z[0], &mut charge)?;
            let scaled = z0_sq.scale_metered(&self.s11, &mut charge)?;
            acc = acc.add_metered(&scaled, &mut charge)?;
        }
        if !self.s12.is_zero() && !z[0].is_zero() && !z[1].is_zero() {
            let two = BigRational::from_integer(2.into());
            let s12_w = rational_words(&self.s12).saturating_add(2);
            charge(s12_w.saturating_mul(s12_w))?;
            let two_s12 = &two * &self.s12;
            let z01 = z[0].mul_metered(&z[1], &mut charge)?;
            let scaled = z01.scale_metered(&two_s12, &mut charge)?;
            acc = acc.add_metered(&scaled, &mut charge)?;
        }
        if !self.s22.is_zero() && !z[1].is_zero() {
            let z1_sq = z[1].mul_metered(&z[1], &mut charge)?;
            let scaled = z1_sq.scale_metered(&self.s22, &mut charge)?;
            acc = acc.add_metered(&scaled, &mut charge)?;
        }
        Ok(acc)
    }

    /// Polynomial mass `m(r(u))` for validated canonical entries and polynomials.
    pub(crate) fn mass_along(&self, r: &PolyPair) -> RatPoly {
        RatPoly::constant(self.base.clone())
            .add(&r[0].scale(&self.slope.x))
            .add(&r[1].scale(&self.slope.y))
    }

    /// Metered polynomial mass `m(r(u))`, charging quadratic work before each
    /// per-coefficient scaling and addition.
    pub(crate) fn mass_along_metered<E>(
        &self,
        r: &PolyPair,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<RatPoly, E> {
        let base_w = rational_words(&self.base);
        charge(base_w)?;
        let sx = r[0].scale_metered(&self.slope.x, &mut charge)?;
        let sy = r[1].scale_metered(&self.slope.y, &mut charge)?;
        let sum = RatPoly::constant(self.base.clone()).add_metered(&sx, &mut charge)?;
        sum.add_metered(&sy, &mut charge)
    }
}

/// Rational two-slab perspective action model (`DualArc.Model` in Lean).
#[derive(Clone, Debug)]
pub struct SlabModel {
    /// Perspective metric terms `v^T S_i v / m_i(x)`.
    pub terms: Vec<RatTerm>,
    /// Start state `A` at `t = 0`.
    pub start: Point2,
    /// Finish state `B` at `t = horizon`.
    pub finish: Point2,
    /// Prescribed guard contact time `tau in (0, horizon)`.
    pub contact: BigRational,
    /// Total horizon `T > contact`.
    pub horizon: BigRational,
    /// Generators of the first-slab convex polygon `K_1`.
    pub first: Vec<Point2>,
    /// Generators of the second-slab convex polygon `K_2`.
    pub second: Vec<Point2>,
    /// Generators of the guard contact set `Z`.
    pub touch: Vec<Point2>,
}

impl PartialEq for SlabModel {
    fn eq(&self, other: &Self) -> bool {
        self.terms == other.terms
            && self.start == other.start
            && self.finish == other.finish
            && eq_rational_safe(&self.contact, &other.contact)
            && eq_rational_safe(&self.horizon, &other.horizon)
            && self.first == other.first
            && self.second == other.second
            && self.touch == other.touch
    }
}

impl Eq for SlabModel {}

/// Exact validation error for a [`SlabModel`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ModelError {
    #[error("model contains non-canonical rational in `{field}`: {error:?}")]
    InvalidRational {
        field: &'static str,
        error: RationalError,
    },
    #[error("model must contain at least one perspective term")]
    EmptyTerms,
    #[error("term {index} is not symmetric positive semidefinite")]
    NotPosSemidef { index: usize },
    #[error("slab `{slab}` must contain at least one generator vertex")]
    EmptySlab { slab: &'static str },
    #[error("term {term} has nonpositive mass at `{slab}` generator {vertex}")]
    NonPositiveMass {
        slab: &'static str,
        vertex: usize,
        term: usize,
    },
    #[error("contact time must satisfy 0 < contact < horizon")]
    InvalidTimes,
    #[error("canonical model identity framing failed: {0}")]
    Framing(#[from] FrameError),
}

/// Exact rational half-space `normal . x <= offset`.
#[derive(Clone, Debug)]
pub struct HalfSpace {
    pub normal: Point2,
    pub offset: BigRational,
}

impl PartialEq for HalfSpace {
    fn eq(&self, other: &Self) -> bool {
        self.normal == other.normal && eq_rational_safe(&self.offset, &other.offset)
    }
}

impl Eq for HalfSpace {}

impl HalfSpace {
    fn check_finite(&self) -> Result<(), RationalError> {
        self.normal.check_finite()?;
        validate_rational(&self.offset)
    }

    /// Checked slack `offset - normal . p` (`>= 0` iff `p` lies in the half-space).
    pub fn try_slack(&self, p: &Point2) -> Result<BigRational, RationalError> {
        self.check_finite()?;
        p.check_finite()?;
        Ok(self.slack(p))
    }

    /// Checked polynomial slack `offset - normal . r(u)` along a polynomial trajectory `r`.
    pub fn try_slack_along(&self, r: &PolyPair) -> Result<RatPoly, RationalError> {
        self.check_finite()?;
        r[0].check_finite_coeffs()?;
        r[1].check_finite_coeffs()?;
        Ok(self.slack_along(r))
    }

    /// Evaluates slack `offset - normal . p` on validated canonical operands.
    pub(crate) fn slack(&self, p: &Point2) -> BigRational {
        &self.offset - self.normal.dot(p)
    }

    /// Polynomial slack `offset - normal . r(u)` on validated canonical operands.
    pub(crate) fn slack_along(&self, r: &PolyPair) -> RatPoly {
        RatPoly::constant(self.offset.clone())
            .sub(&r[0].scale(&self.normal.x))
            .sub(&r[1].scale(&self.normal.y))
    }

    /// Metered polynomial slack `offset - normal . r(u)`, charging quadratic
    /// work before each per-coefficient scaling and subtraction.
    pub(crate) fn slack_along_metered<E>(
        &self,
        r: &PolyPair,
        mut charge: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<RatPoly, E> {
        let off_w = rational_words(&self.offset);
        charge(off_w)?;
        let nx = r[0].scale_metered(&self.normal.x, &mut charge)?;
        let ny = r[1].scale_metered(&self.normal.y, &mut charge)?;
        let diff = RatPoly::constant(self.offset.clone()).sub_metered(&nx, &mut charge)?;
        diff.sub_metered(&ny, &mut charge)
    }
}

fn normalize_rational(r: &BigRational) -> Option<BigRational> {
    if r.denom().is_zero() {
        return None;
    }
    Some(BigRational::new(r.numer().clone(), r.denom().clone()))
}

fn normalize_point(p: &Point2) -> Option<Point2> {
    Some(Point2::new(
        normalize_rational(&p.x)?,
        normalize_rational(&p.y)?,
    ))
}

/// Exact convex-hull support `max_{w in vertices} (q . w)` for already-validated
/// canonical inputs, charging quadratic dot-product and comparison work before
/// each operation so wide rational jumps cannot escape metering.
pub(crate) fn support_validated_metered<E>(
    vertices: &[Point2],
    q: &Point2,
    mut charge: impl FnMut(u64) -> Result<(), E>,
) -> Result<Option<BigRational>, E> {
    let mut iter = vertices.iter();
    let Some(first) = iter.next() else {
        return Ok(None);
    };
    if q.x.is_zero() && q.y.is_zero() {
        return Ok(Some(BigRational::zero()));
    }
    let pt_words = |p: &Point2| rational_words(&p.x).saturating_add(rational_words(&p.y));
    let q_words = pt_words(q);

    let first_dot_w = q_words.saturating_add(pt_words(first));
    charge(first_dot_w.saturating_mul(first_dot_w))?;
    let mut best = q.dot(first);
    let mut best_w = rational_words(&best);

    for w in iter {
        let dot_w = q_words.saturating_add(pt_words(w));
        charge(dot_w.saturating_mul(dot_w))?;
        let v = q.dot(w);
        let v_w = rational_words(&v);

        let cmp_w = v_w.saturating_add(best_w);
        charge(cmp_w.saturating_mul(cmp_w))?;
        if cmp_canonical_rational(&v, &best).is_gt() {
            best = v;
            best_w = v_w;
        }
    }
    Ok(Some(best))
}

/// Exact convex-hull support `max_{w in vertices} (q . w)` for already-validated
/// canonical inputs without re-running rational normalization GCDs.
pub(crate) fn support_validated(vertices: &[Point2], q: &Point2) -> Option<BigRational> {
    support_validated_metered(vertices, q, |_| Ok::<(), core::convert::Infallible>(()))
        .expect("infallible meter")
}

/// Exact convex-hull support `max_{w in vertices} (q . w)`.
///
/// Returns `None` when `vertices` is empty or any coordinate has a zero denominator.
pub fn support(vertices: &[Point2], q: &Point2) -> Option<BigRational> {
    let q_norm = normalize_point(q)?;
    if vertices.is_empty() {
        return None;
    }
    let mut norm_verts = Vec::with_capacity(vertices.len());
    for w in vertices {
        norm_verts.push(normalize_point(w)?);
    }
    support_validated(&norm_verts, &q_norm)
}

/// Computes exact outward rational half-spaces for already-validated canonical
/// vertices without re-running rational normalization GCDs.
pub(crate) fn convex_hull_halfspaces_validated(vertices: &[Point2]) -> Option<Vec<HalfSpace>> {
    if vertices.is_empty() {
        return None;
    }
    convex_hull_halfspaces_inner(vertices.to_vec())
}

/// Computes exact outward rational half-spaces characterizing `conv(vertices)`.
///
/// Normalizes coordinates before sorting and deduplication. Works for
/// singletons, line segments, and nondegenerate convex polygons; returns `None`
/// when `vertices` is empty or any coordinate has a zero denominator.
pub fn convex_hull_halfspaces(vertices: &[Point2]) -> Option<Vec<HalfSpace>> {
    if vertices.is_empty() {
        return None;
    }
    let mut pts: Vec<Point2> = Vec::with_capacity(vertices.len());
    for v in vertices {
        pts.push(normalize_point(v)?);
    }
    convex_hull_halfspaces_inner(pts)
}

fn convex_hull_halfspaces_inner(mut pts: Vec<Point2>) -> Option<Vec<HalfSpace>> {
    pts.sort_by(|a, b| {
        cmp_canonical_rational(&a.x, &b.x).then_with(|| cmp_canonical_rational(&a.y, &b.y))
    });
    pts.dedup_by(|a, b| eq_canonical_rational(&a.x, &b.x) && eq_canonical_rational(&a.y, &b.y));

    if pts.len() == 1 {
        let p = &pts[0];
        let one = BigRational::from_integer(1.into());
        let neg_one = -&one;
        let zero = BigRational::zero();
        return Some(vec![
            HalfSpace {
                normal: Point2::new(one.clone(), zero.clone()),
                offset: p.x.clone(),
            },
            HalfSpace {
                normal: Point2::new(neg_one.clone(), zero.clone()),
                offset: -&p.x,
            },
            HalfSpace {
                normal: Point2::new(zero.clone(), one),
                offset: p.y.clone(),
            },
            HalfSpace {
                normal: Point2::new(zero, neg_one),
                offset: -&p.y,
            },
        ]);
    }

    // Andrew's monotone chain for exact CCW convex hull.
    let mut lower: Vec<Point2> = Vec::new();
    for p in &pts {
        while lower.len() >= 2 {
            let a = &lower[lower.len() - 2];
            let b = &lower[lower.len() - 1];
            if !b.sub(a).cross(&p.sub(a)).is_positive() {
                lower.pop();
            } else {
                break;
            }
        }
        lower.push(p.clone());
    }
    let mut upper: Vec<Point2> = Vec::new();
    for p in pts.iter().rev() {
        while upper.len() >= 2 {
            let a = &upper[upper.len() - 2];
            let b = &upper[upper.len() - 1];
            if !b.sub(a).cross(&p.sub(a)).is_positive() {
                upper.pop();
            } else {
                break;
            }
        }
        upper.push(p.clone());
    }
    lower.pop();
    upper.pop();
    lower.extend(upper);
    let hull = lower;

    if hull.len() == 2 {
        // Collinear segment [a, b]: two opposing line constraints + two endpoint caps.
        let a = &hull[0];
        let b = &hull[1];
        let d = b.sub(a);
        let n_pos = Point2::new(d.y.clone(), -&d.x);
        let n_neg = Point2::new(-&d.y, d.x.clone());
        let d_neg = Point2::new(-&d.x, -&d.y);
        return Some(vec![
            HalfSpace {
                offset: n_pos.dot(a),
                normal: n_pos,
            },
            HalfSpace {
                offset: n_neg.dot(a),
                normal: n_neg,
            },
            HalfSpace {
                offset: d.dot(b),
                normal: d,
            },
            HalfSpace {
                offset: d_neg.dot(a),
                normal: d_neg,
            },
        ]);
    }

    // Nondegenerate CCW polygon: for edge a -> b, outward normal is (dy, -dx).
    let mut out = Vec::with_capacity(hull.len());
    for i in 0..hull.len() {
        let a = &hull[i];
        let b = &hull[(i + 1) % hull.len()];
        let d = b.sub(a);
        let normal = Point2::new(d.y, -d.x);
        let offset = normal.dot(a);
        out.push(HalfSpace { normal, offset });
    }
    Some(out)
}

/// Checks whether `p` lies in `conv(vertices)` using exact rational half-spaces.
///
/// Membership in the empty convex hull or for non-finite zero-denominator
/// coordinates is `false`.
pub fn point_in_hull(vertices: &[Point2], p: &Point2) -> bool {
    let Some(p_norm) = normalize_point(p) else {
        return false;
    };
    let Some(hs_list) = convex_hull_halfspaces(vertices) else {
        return false;
    };
    hs_list.iter().all(|hs| !hs.slack(&p_norm).is_negative())
}

fn write_rational_validated(w: &mut FrameWriter, r: &BigRational) -> Result<(), ModelError> {
    let (sign, num_be) = r.numer().to_bytes_be();
    let (_, den_be) = r.denom().to_bytes_be();
    let num_slice: &[u8] = if r.numer().is_zero() { &[] } else { &num_be };
    w.write_rational_parts(sign == Sign::Minus, num_slice, &den_be)?;
    Ok(())
}

fn write_rational(w: &mut FrameWriter, r: &BigRational) -> Result<(), ModelError> {
    validate_rational(r).map_err(|error| ModelError::InvalidRational {
        field: "canonical_id",
        error,
    })?;
    write_rational_validated(w, r)
}

fn write_point_validated(w: &mut FrameWriter, p: &Point2) -> Result<(), ModelError> {
    write_rational_validated(w, &p.x)?;
    write_rational_validated(w, &p.y)
}

fn write_point(w: &mut FrameWriter, p: &Point2) -> Result<(), ModelError> {
    write_rational(w, &p.x)?;
    write_rational(w, &p.y)
}

fn write_points_validated(w: &mut FrameWriter, pts: &[Point2]) -> Result<(), ModelError> {
    let len = u16::try_from(pts.len()).map_err(|_| FrameError::LengthOverflow)?;
    w.write_u16(len)?;
    for p in pts {
        write_point_validated(w, p)?;
    }
    Ok(())
}

fn write_points(w: &mut FrameWriter, pts: &[Point2]) -> Result<(), ModelError> {
    let len = u16::try_from(pts.len()).map_err(|_| FrameError::LengthOverflow)?;
    w.write_u16(len)?;
    for p in pts {
        write_point(w, p)?;
    }
    Ok(())
}

fn check_rat(r: &BigRational, field: &'static str) -> Result<u64, ModelError> {
    validate_rational(r).map_err(|error| ModelError::InvalidRational { field, error })?;
    Ok(rational_words(r))
}

fn check_point(p: &Point2, field: &'static str) -> Result<u64, ModelError> {
    Ok(check_rat(&p.x, field)?.saturating_add(check_rat(&p.y, field)?))
}

fn rational_frame_bytes(r: &BigRational) -> Result<usize, FrameError> {
    let num_bytes = if r.numer().is_zero() {
        0usize
    } else {
        usize::try_from(r.numer().bits().div_ceil(8)).map_err(|_| FrameError::LengthOverflow)?
    };
    let den_bytes = usize::try_from(r.denom().bits().div_ceil(8).max(1))
        .map_err(|_| FrameError::LengthOverflow)?;
    let _ = u16::try_from(num_bytes).map_err(|_| FrameError::LengthOverflow)?;
    let _ = u16::try_from(den_bytes).map_err(|_| FrameError::LengthOverflow)?;
    // Exact `FrameWriter::write_rational_parts` encoding:
    // 1 sign byte + 2-byte num len + num_bytes + 2-byte den len + den_bytes.
    5usize
        .checked_add(num_bytes)
        .and_then(|n| n.checked_add(den_bytes))
        .ok_or(FrameError::CapacityExceeded)
}

fn point_frame_bytes(p: &Point2) -> Result<usize, FrameError> {
    rational_frame_bytes(&p.x)?
        .checked_add(rational_frame_bytes(&p.y)?)
        .ok_or(FrameError::CapacityExceeded)
}

impl SlabModel {
    /// Checks encoded vector counts and exact canonical byte length from
    /// metadata bit-widths without allocating, performing GCD, or running mass
    /// arithmetic.
    pub fn check_identity_byte_cap(&self) -> Result<(), ModelError> {
        let _ = u16::try_from(self.terms.len()).map_err(|_| FrameError::LengthOverflow)?;
        let _ = u16::try_from(self.first.len()).map_err(|_| FrameError::LengthOverflow)?;
        let _ = u16::try_from(self.second.len()).map_err(|_| FrameError::LengthOverflow)?;
        let _ = u16::try_from(self.touch.len()).map_err(|_| FrameError::LengthOverflow)?;

        // Tag (2-byte u16 len + tag bytes) + n_terms (2) + 3 point-list headers (3 * 2).
        let mut total = 2usize
            .saturating_add(SLAB_MODEL_ID_TAG.len())
            .saturating_add(2)
            .saturating_add(6);
        let mut add = |bytes: usize| -> Result<(), ModelError> {
            total = total.saturating_add(bytes);
            if total > MAX_MODEL_ID_BYTES {
                return Err(FrameError::CapacityExceeded.into());
            }
            Ok(())
        };

        add(point_frame_bytes(&self.start)?)?;
        add(point_frame_bytes(&self.finish)?)?;
        add(rational_frame_bytes(&self.contact)?)?;
        add(rational_frame_bytes(&self.horizon)?)?;
        for t in &self.terms {
            add(rational_frame_bytes(&t.s11)?)?;
            add(rational_frame_bytes(&t.s12)?)?;
            add(rational_frame_bytes(&t.s22)?)?;
            add(rational_frame_bytes(&t.base)?)?;
            add(point_frame_bytes(&t.slope)?)?;
        }
        for list in [&self.first, &self.second, &self.touch] {
            for p in list {
                add(point_frame_bytes(p)?)?;
            }
        }
        Ok(())
    }

    /// Lower-bound `O(1)` read-word and mass-check counts derived purely from
    /// slice lengths (assuming at least 2 words per rational).
    pub fn min_validation_work(&self) -> (u64, u64) {
        let slab_verts = (self.first.len() as u64).saturating_add(self.second.len() as u64);
        let all_verts = slab_verts.saturating_add(self.touch.len() as u64);
        let mass_checks = (self.terms.len() as u64).saturating_mul(slab_verts);
        let min_words = 12u64
            .saturating_add((self.terms.len() as u64).saturating_mul(12))
            .saturating_add(all_verts.saturating_mul(4))
            .saturating_add(mass_checks.saturating_mul(2));
        (min_words, mass_checks)
    }

    /// Charges extra quadratic GCD work above the 2-word baseline per rational
    /// incrementally, stopping immediately if `charge_extra` fails, before any
    /// GCD or arithmetic.
    pub fn meter_extra_words<E>(
        &self,
        mut charge_extra: impl FnMut(u64) -> Result<(), E>,
    ) -> Result<(), E> {
        let mut bill = |r: &BigRational| -> Result<(), E> {
            let extra = rational_gcd_work(r).saturating_sub(2);
            if extra > 0 {
                charge_extra(extra)?;
            }
            Ok(())
        };
        bill(&self.start.x)?;
        bill(&self.start.y)?;
        bill(&self.finish.x)?;
        bill(&self.finish.y)?;
        bill(&self.contact)?;
        bill(&self.horizon)?;
        for t in &self.terms {
            bill(&t.s11)?;
            bill(&t.s12)?;
            bill(&t.s22)?;
            bill(&t.base)?;
            bill(&t.slope.x)?;
            bill(&t.slope.y)?;
        }
        for list in [&self.first, &self.second, &self.touch] {
            for p in list {
                bill(&p.x)?;
                bill(&p.y)?;
            }
        }
        Ok(())
    }

    /// Counts raw logical 64-bit limb words across every rational field in the model
    /// without invoking arithmetic (safe to call before validation).
    pub fn raw_words(&self) -> u64 {
        let mut words = 4u64;
        for t in &self.terms {
            words = words
                .saturating_add(rational_words(&t.s11))
                .saturating_add(rational_words(&t.s12))
                .saturating_add(rational_words(&t.s22))
                .saturating_add(rational_words(&t.base))
                .saturating_add(rational_words(&t.slope.x))
                .saturating_add(rational_words(&t.slope.y));
        }
        words = words
            .saturating_add(rational_words(&self.start.x))
            .saturating_add(rational_words(&self.start.y))
            .saturating_add(rational_words(&self.finish.x))
            .saturating_add(rational_words(&self.finish.y))
            .saturating_add(rational_words(&self.contact))
            .saturating_add(rational_words(&self.horizon));
        for list in [&self.first, &self.second, &self.touch] {
            for p in list {
                words = words
                    .saturating_add(rational_words(&p.x))
                    .saturating_add(rational_words(&p.y));
            }
        }
        words
    }

    /// Validates every rational model invariant required by `DualArc.Certificate.Valid`.
    pub fn validate(&self) -> Result<(), ModelError> {
        if self.terms.is_empty() {
            return Err(ModelError::EmptyTerms);
        }
        if self.first.is_empty() {
            return Err(ModelError::EmptySlab { slab: "first" });
        }
        if self.second.is_empty() {
            return Err(ModelError::EmptySlab { slab: "second" });
        }
        if self.touch.is_empty() {
            return Err(ModelError::EmptySlab { slab: "touch" });
        }

        // Enforce the canonical 16 KiB identity byte cap from metadata widths
        // BEFORE any GCD validation or per-vertex mass arithmetic.
        self.check_identity_byte_cap()?;

        // Validate every raw rational before performing any comparisons or arithmetic.
        check_point(&self.start, "start")?;
        check_point(&self.finish, "finish")?;
        check_rat(&self.contact, "contact")?;
        check_rat(&self.horizon, "horizon")?;
        for t in &self.terms {
            check_rat(&t.s11, "term.s11")?;
            check_rat(&t.s12, "term.s12")?;
            check_rat(&t.s22, "term.s22")?;
            check_rat(&t.base, "term.base")?;
            check_point(&t.slope, "term.slope")?;
        }
        for (name, list) in [
            ("first", &self.first),
            ("second", &self.second),
            ("touch", &self.touch),
        ] {
            for p in list {
                check_point(p, name)?;
            }
        }

        if !self.contact.is_positive()
            || !cmp_canonical_rational(&self.contact, &self.horizon).is_lt()
        {
            return Err(ModelError::InvalidTimes);
        }
        for (i, term) in self.terms.iter().enumerate() {
            if !term.is_pos_semidef() {
                return Err(ModelError::NotPosSemidef { index: i });
            }
        }
        // Mirror `DualArc.Certificate.Valid.mass_pos`: strict positivity on `first` and `second`.
        for (slab_name, verts) in [("first", &self.first), ("second", &self.second)] {
            for (v_idx, w) in verts.iter().enumerate() {
                for (t_idx, term) in self.terms.iter().enumerate() {
                    if !term.mass(w).is_positive() {
                        return Err(ModelError::NonPositiveMass {
                            slab: slab_name,
                            vertex: v_idx,
                            term: t_idx,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    /// Produces a deterministic domain-tagged [`CanonicalId`] for an already
    /// validated model without re-running `validate_rational` GCD checks.
    pub(crate) fn canonical_id_validated(&self) -> Result<CanonicalId, ModelError> {
        let mut w = FrameWriter::new(SLAB_MODEL_ID_TAG, MAX_MODEL_ID_BYTES)?;
        let n_terms = u16::try_from(self.terms.len()).map_err(|_| FrameError::LengthOverflow)?;
        w.write_u16(n_terms)?;
        for t in &self.terms {
            write_rational_validated(&mut w, &t.s11)?;
            write_rational_validated(&mut w, &t.s12)?;
            write_rational_validated(&mut w, &t.s22)?;
            write_rational_validated(&mut w, &t.base)?;
            write_point_validated(&mut w, &t.slope)?;
        }
        write_point_validated(&mut w, &self.start)?;
        write_point_validated(&mut w, &self.finish)?;
        write_rational_validated(&mut w, &self.contact)?;
        write_rational_validated(&mut w, &self.horizon)?;
        write_points_validated(&mut w, &self.first)?;
        write_points_validated(&mut w, &self.second)?;
        write_points_validated(&mut w, &self.touch)?;
        Ok(w.finish())
    }

    /// Produces a deterministic domain-tagged [`CanonicalId`] for exact identity binding.
    pub fn canonical_id(&self) -> Result<CanonicalId, ModelError> {
        self.check_identity_byte_cap()?;
        let mut w = FrameWriter::new(SLAB_MODEL_ID_TAG, MAX_MODEL_ID_BYTES)?;
        let n_terms = u16::try_from(self.terms.len()).map_err(|_| FrameError::LengthOverflow)?;
        w.write_u16(n_terms)?;
        for t in &self.terms {
            write_rational(&mut w, &t.s11)?;
            write_rational(&mut w, &t.s12)?;
            write_rational(&mut w, &t.s22)?;
            write_rational(&mut w, &t.base)?;
            write_point(&mut w, &t.slope)?;
        }
        write_point(&mut w, &self.start)?;
        write_point(&mut w, &self.finish)?;
        write_rational(&mut w, &self.contact)?;
        write_rational(&mut w, &self.horizon)?;
        write_points(&mut w, &self.first)?;
        write_points(&mut w, &self.second)?;
        write_points(&mut w, &self.touch)?;
        Ok(w.finish())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::rat;

    #[test]
    fn convex_hull_halfspaces_handle_square_segment_and_point() {
        let sq = vec![
            Point2::new(rat(0, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 1)),
            Point2::new(rat(0, 1), rat(1, 1)),
        ];
        assert!(point_in_hull(&sq, &Point2::new(rat(1, 2), rat(1, 2))));
        assert!(point_in_hull(&sq, &Point2::new(rat(1, 1), rat(0, 1))));
        assert!(!point_in_hull(&sq, &Point2::new(rat(3, 2), rat(1, 2))));

        let seg = vec![
            Point2::new(rat(3, 4), rat(0, 1)),
            Point2::new(rat(1, 1), rat(1, 4)),
        ];
        assert!(point_in_hull(&seg, &Point2::new(rat(7, 8), rat(1, 8))));
        assert!(!point_in_hull(&seg, &Point2::new(rat(1, 2), rat(1, 2))));
        assert!(!point_in_hull(&seg, &Point2::new(rat(1, 2), rat(-1, 4))));

        let pt = vec![Point2::new(rat(1, 1), rat(1, 1))];
        assert!(point_in_hull(&pt, &Point2::new(rat(1, 1), rat(1, 1))));
        assert!(!point_in_hull(&pt, &Point2::new(rat(1, 1), rat(0, 1))));
        assert!(!point_in_hull(&[], &Point2::new(rat(0, 1), rat(0, 1))));
    }
}

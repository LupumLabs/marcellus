//! Admission and per-cell norm bounds of a sine-Hermite reference curve.
//!
//! A [`ReferenceData`] carries the supplier's curve `v(t) = sum_m b_m(t)`
//! over the positive representatives `m` of [`reference_modes`]`(N)`, with
//! `M` cells of width `h = T/M` and, at each node `t_n = n h`, the exact
//! values `b_m(t_n)` and slopes `b_m'(t_n)` in `R^3`. On cell `c` with
//! `t = t_c + (1 + s) h/2`, `s in [-1, 1]`, each coefficient is the cubic
//! Hermite interpolant `c_0 + c_1 s + c_2 s^2 + c_3 s^3` of [`HERMITE`].
//! The conjugate `-m` carries `-b_m`, so a pair counts twice in every norm.
//!
//! Phase convention. Row `m` stands for `2 b_m sin(2 pi (K m · xi + m · phi))`
//! with `xi = x/L` and the problem's phases `phi_j`: the translate of the
//! problem by `a` with `k_j · a/L = phi_j`, which exists because `K` is
//! invertible. The flow commutes with translation and the weighted norms read
//! only coefficient magnitudes, so admission is phase free and `v(0) = U`
//! holds exactly in this frame. The bundle uses the same frame (its pressure
//! transfer reads `exp(2 pi i [l(m) · xi + m · phi])`); the residual check
//! uses it (phases add over `p + q = m`), and any pointwise consumer of `v`
//! must too.
//!
//! [`ReferenceCurve::new`] admits the data against a [`TerminalProblem3`]
//! and its [`SupportLattice`] of order `N`: schema, shapes, widths, exact
//! problem data, exact solenoidality `kappa_m · z = 0` of every node value
//! and slope, and `v(0) = U` exactly. [`check_reference_cells`] bounds, per
//! cell and with outward `Enclosure` arithmetic,
//!
//! ```text
//! V_c = 2 sum_m e^(rho r_m) sum_p |c_(m,p)|_2  >= sup_s ||v||_rho
//! D_c = 2 sum_m e^(rho r_m) r_m sum_p |c_(m,p)|_2  >= sup_s H_rho(v)
//! ```
//!
//! with `r_m >= |kappa_m|` and `e^(rho r_m)` both rounded up, and compares
//! them with the supplier's `V_i`, `D_i` exactly. [`check_reference_residual`]
//! bounds the residual `eps_up` of each cell against the supplier's `eps_i`
//! (module `residual`). A [`ReferencedChain`] binds both to a chain. Lean's
//! `Supplier.exists_through_original_rows` gives continuation for unit-factor
//! chains from exact finite comparisons and restart and chain premises.
//! Evidence stays [`SupplierEvidence::Conditional`] pending linkage from the
//! Rust checks to those premises.
//!
//! Positivity of a representative is read on the index `m`, not on the
//! frequency `K m` as in [`SupportLattice::representatives`]; both pick one
//! member of each pair `{m, -m}`, and the norms count pairs, so they agree.

use super::CertificateRefusal;
use super::arithmetic::{CERTIFICATE_LIMBS, CertificateRational, OPERAND_BITS};
use super::continuation::ContinuationChain;
use super::dyadic::{Dyadic, Enclosure};
use super::identity::{ProblemId, SupportId};
use super::pressure::pinned_pi_upper;
use super::problem::TerminalProblem3;
use super::support::{SUPPORT_ORDER, SupportLattice};
use super::verdict::{SupplierEvidence, admitted};
use crate::cartesian::ExactRational3;
use crate::reference::{NonZeroRegister, Register};
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

mod residual;

pub(super) use residual::ModeDefectLedger;
#[cfg(test)]
pub(super) use residual::{ArchivedNormalMode, ArchivedSecondSlab, DegreeTwo, TerminalNormalRow};
pub use residual::{
    RESIDUAL_TIME_DEGREE, ReferenceResidualBounds, ReferenceResidualCell,
    ReferenceResidualCertificate, check_reference_residual,
};

/// The admitted schema tag.
pub const REFERENCE_SCHEMA: &str = "navier.sine_hermite.v1";
/// The admitted polynomial degree in time.
pub const REFERENCE_TIME_DEGREE: u32 = 3;

/// `c_p = sum_j HERMITE[p][j] 2^(-shift) b_j` for `b = (y, z, h y', h z')`,
/// entries `(numerator, shift)`: the cubic through `y`, `z` at `s = -1, 1`
/// with `dt/ds = h/2`.
///
/// ```text
/// c_0 = (y + z)/2 + h (y' - z')/8     c_1 = 3 (z - y)/4 - h (y' + z')/8
/// c_2 = h (z' - y')/8                 c_3 = (y - z)/4 + h (y' + z')/8
/// ```
pub const HERMITE: [[(i128, i32); 4]; 4] = [
    [(1, 1), (1, 1), (1, 3), (-1, 3)],
    [(-3, 2), (3, 2), (-1, 3), (-1, 3)],
    [(0, 0), (0, 0), (-1, 3), (1, 3)],
    [(1, 2), (-1, 2), (1, 3), (1, 3)],
];

/// The positive representatives `m in Z^3` with `1 <= |m|_1 <= order` and
/// first nonzero coordinate positive, ordered by `(|m|_1, m)`. Refuses an
/// order outside `1..=16` (`SupportOrder`).
pub fn reference_modes(order: u32) -> Result<Vec<[i32; 3]>, CertificateRefusal> {
    if order == 0 || order > SUPPORT_ORDER {
        return Err(CertificateRefusal::SupportOrder);
    }
    // At most 16, so the cast is exact.
    let n = order as i32;
    let mut modes = Vec::new();
    for a in 0..=n {
        for b in -n..=n {
            for c in -n..=n {
                let weight = a.abs() + b.abs() + c.abs();
                let positive = [a, b, c]
                    .into_iter()
                    .find(|x| *x != 0)
                    .is_some_and(|x| x > 0);
                if positive && weight <= n {
                    modes.push([a, b, c]);
                }
            }
        }
    }
    modes.sort_unstable_by_key(|m| (m.iter().map(|x| x.abs()).sum::<i32>(), *m));
    Ok(modes)
}

/// Supplier data of a reference curve; unchecked until [`ReferenceCurve::new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceData {
    pub schema: String,
    /// `N`, the support order.
    pub order: u32,
    /// `M`, the number of cells.
    pub cells: u32,
    pub time_degree: u32,
    /// `T`, in s.
    pub time: CertificateRational,
    /// `nu`, in m^2/s.
    pub viscosity: CertificateRational,
    /// `rho`, in m: the radius of every norm.
    pub analytic_radius: CertificateRational,
    /// `m` per coefficient row, in order.
    pub modes: Vec<[i32; 3]>,
    /// `b_m(t_n)`, indexed `[n][m]`.
    pub nodes: Vec<Vec<[CertificateRational; 3]>>,
    /// `b_m'(t_n)`, indexed `[n][m]`.
    pub slopes: Vec<Vec<[CertificateRational; 3]>>,
    /// SHA-256 of the supplier's source bytes, pinned by the caller and not
    /// checked here.
    pub digest: [u8; 32],
}

/// An admitted curve bound to one problem and support, with outward
/// enclosures of its data, radii `r_m >= |kappa_m|` and weights
/// `w_m >= e^(rho r_m)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceCurve {
    problem: ProblemId,
    support: SupportId,
    time: CertificateRational,
    width: CertificateRational,
    analytic_radius: CertificateRational,
    digest: [u8; 32],
    modes: Vec<[i32; 3]>,
    radii: Vec<Dyadic>,
    weights: Vec<Dyadic>,
    nodes: Vec<Arc<[[Enclosure; 3]]>>,
    exact_terminal: ExactTerminalNode,
    slopes: Vec<Vec<[Enclosure; 3]>>,
    forcing: CertificateRational,
    viscosity: CertificateRational,
    lengths: [ExactRational3; 3],
    matrix: [[i64; 3]; 3],
}

const OPERAND_LIMBS: usize = OPERAND_BITS.div_ceil(64) as usize;

/// Canonical terminal words shared by the curve, its bound and patch readers.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct ExactTerminalNode(Arc<[[TerminalCoefficient; 3]]>);

impl fmt::Debug for ExactTerminalNode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExactTerminalNode")
            .field("rows", &self.0.len())
            .finish()
    }
}

#[derive(Clone, PartialEq, Eq)]
struct TerminalCoefficient {
    negative: bool,
    numerator: [u64; OPERAND_LIMBS],
    denominator: [u64; OPERAND_LIMBS],
}

impl TerminalCoefficient {
    fn new(value: &CertificateRational) -> Self {
        let copy = |words: &[u64; CERTIFICATE_LIMBS]| std::array::from_fn(|i| words[i]);
        Self {
            negative: value.is_negative(),
            numerator: copy(value.numerator().limbs()),
            denominator: copy(value.denominator().register().limbs()),
        }
    }

    fn value(&self) -> CertificateRational {
        let expand = |words: &[u64; OPERAND_LIMBS]| {
            let mut limbs = [0; CERTIFICATE_LIMBS];
            limbs[..OPERAND_LIMBS].copy_from_slice(words);
            Register::from_limbs(limbs)
        };
        let denominator = NonZeroRegister::new(expand(&self.denominator))
            .unwrap_or_else(|| unreachable!("admitted terminal denominator is positive"));
        CertificateRational::from_parts(self.negative, &expand(&self.numerator), &denominator)
    }
}

impl ExactTerminalNode {
    fn new(admitted: &[[CertificateRational; 3]]) -> Self {
        Self(
            admitted
                .iter()
                .map(|row| row.each_ref().map(TerminalCoefficient::new))
                .collect(),
        )
    }

    pub(super) fn rows(&self) -> impl Iterator<Item = [CertificateRational; 3]> + '_ {
        self.0
            .iter()
            .map(|row| row.each_ref().map(TerminalCoefficient::value))
    }
}

/// Outward uppers on one cell.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceCellBounds {
    velocity: CertificateRational,
    derivative: CertificateRational,
}

/// The six selected coefficients are paired by raw unit axis. The rest
/// already includes both signs and the analytic exponential weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct MixedReferenceCell {
    pub selected: [Dyadic; 3],
    pub rest: [Dyadic; 2],
}

pub(super) struct MixedReferenceCells {
    pub shifts: [[i64; 3]; 3],
    pub factors: [[Dyadic; 2]; 3],
    pub cells: Vec<MixedReferenceCell>,
}

impl ReferenceCellBounds {
    /// `V_up >= sup ||v(t)||_rho` on the cell.
    pub fn velocity(&self) -> &CertificateRational {
        &self.velocity
    }
    /// `D_up >= sup H_rho(v(t))` on the cell.
    pub fn derivative(&self) -> &CertificateRational {
        &self.derivative
    }
}

/// Which supplied cell bound a computed upper exceeds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReferenceBound {
    Velocity,
    Derivative,
    Residual,
}

/// Why the reference is `C^1` in time across cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReferenceContinuity {
    /// Cells `c` and `c + 1` read node `c + 1` from one array, and
    /// [`HERMITE`] interpolates values and slopes at both ends.
    SharedHermiteNodes,
}

/// One checked cell: the computed uppers and the accepted supplier values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceCell {
    bounds: ReferenceCellBounds,
    velocity: CertificateRational,
    derivative: CertificateRational,
}

impl ReferenceCell {
    pub fn bounds(&self) -> &ReferenceCellBounds {
        &self.bounds
    }
    /// The supplied `V_i >= V_up`.
    pub fn velocity(&self) -> &CertificateRational {
        &self.velocity
    }
    /// The supplied `D_i >= D_up`.
    pub fn derivative(&self) -> &CertificateRational {
        &self.derivative
    }
}

/// Cell bounds of an admitted curve that meet the supplier's `V_i`, `D_i`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferenceCertificate {
    problem: ProblemId,
    support: SupportId,
    analytic_radius: CertificateRational,
    width: CertificateRational,
    digest: [u8; 32],
    terminal: Arc<[[Enclosure; 3]]>,
    exact_terminal: ExactTerminalNode,
    cells: Vec<ReferenceCell>,
    forcing: CertificateRational,
}

fn positive(value: &CertificateRational) -> bool {
    !value.is_negative() && !value.is_zero()
}

fn width(value: &CertificateRational) -> Result<(), CertificateRefusal> {
    admitted(value).map_err(|_| CertificateRefusal::ReferenceWidth)
}

fn at_most(
    left: &CertificateRational,
    right: &CertificateRational,
) -> Result<bool, CertificateRefusal> {
    Ok(left.compare(right)? != Ordering::Greater)
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn extend_lcm(common: u128, denominator: u128) -> Option<u128> {
    common.checked_mul(denominator / gcd(common, denominator))
}

fn add_narrow_term(
    sum: i128,
    weight: i128,
    (negative, numerator, denominator): (bool, u128, u128),
    common: u128,
) -> Option<i128> {
    let Ok(numerator) = i128::try_from(numerator) else {
        return None;
    };
    let Ok(scale) = i128::try_from(common / denominator) else {
        return None;
    };
    let term = weight.checked_mul(numerator)?.checked_mul(scale)?;
    let term = if negative { term.checked_neg()? } else { term };
    sum.checked_add(term)
}

/// `sum_a w_a z_a` over the common prefix of the weights and the three
/// components. The denominator uses all three components. Returns `None`
/// if any narrowing or checked arithmetic step fails.
fn narrow_dot(w: &[i128], z: &[CertificateRational; 3]) -> Option<i128> {
    let [x, y, z] = z;
    let x = x.narrow_parts()?;
    let y = y.narrow_parts()?;
    let z = z.narrow_parts()?;
    let common = extend_lcm(1, x.2)?;
    let common = extend_lcm(common, y.2)?;
    let common = extend_lcm(common, z.2)?;

    let len = w.len();
    let mut sum = 0;
    if len >= 1 {
        sum = add_narrow_term(sum, w[0], x, common)?;
    }
    if len >= 2 {
        sum = add_narrow_term(sum, w[1], y, common)?;
    }
    if len >= 3 {
        sum = add_narrow_term(sum, w[2], z, common)?;
    }
    Some(sum)
}

/// Whether `sum_a w_a z_a = 0` for the exact weights, by `narrow_dot` on
/// their integer multiple `narrow` when that fits.
fn orthogonal(
    narrow: Option<&[i128]>,
    exact: &[CertificateRational],
    z: &[CertificateRational; 3],
) -> Result<bool, CertificateRefusal> {
    if let Some(sum) = narrow.and_then(|w| narrow_dot(w, z)) {
        return Ok(sum == 0);
    }
    let mut sum = CertificateRational::zero();
    for (w, z) in exact.iter().zip(z) {
        sum = sum.add(&w.multiply(z)?)?;
    }
    Ok(sum.is_zero())
}

/// `n 2^-shift` as an exact point.
fn table_entry((numerator, shift): (i128, i32)) -> Result<Enclosure, CertificateRefusal> {
    Enclosure::integer(numerator)?.shifted(-shift)
}

/// `sqrt(sum_a x_a^2)`, rounded up, of the enclosed vector's magnitudes.
fn norm_upper(vector: &[Enclosure; 3]) -> Result<Dyadic, CertificateRefusal> {
    let mut sum = Enclosure::ZERO;
    for x in vector {
        let m = Enclosure::point(x.magnitude_upper());
        sum = sum.sum(m.multiply(m)?)?;
    }
    sum.upper().sqrt_upper()
}

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

fn enclose(
    rows: &[Vec<[CertificateRational; 3]>],
) -> Result<Vec<Vec<[Enclosure; 3]>>, CertificateRefusal> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|z| {
                    Ok([
                        Enclosure::from_rational(&z[0])?,
                        Enclosure::from_rational(&z[1])?,
                        Enclosure::from_rational(&z[2])?,
                    ])
                })
                .collect()
        })
        .collect()
}

/// `r_m = 2 pi_hi sqrt_up(sum_a (l_a/L_a)^2) >= |kappa_m|` and
/// `w_m >= e^(rho r_m)`, both rounded up, for each frequency `l = K m`.
fn radii_and_weights(
    lengths: &[ExactRational3; 3],
    frequencies: &[[i64; 3]],
    analytic_radius: &CertificateRational,
) -> Result<(Vec<Dyadic>, Vec<Dyadic>), CertificateRefusal> {
    let pi = Enclosure::from_rational(&pinned_pi_upper())?.upper();
    let two_pi = Enclosure::point(pi).shifted(1)?;
    let rho = Enclosure::from_rational(analytic_radius)?.upper();
    let mut inverse = [Enclosure::ZERO; 3];
    for (slot, length) in inverse.iter_mut().zip(lengths) {
        let exact = CertificateRational::exact(*length)
            .reciprocal()
            .unwrap_or_else(|| unreachable!("problem lengths are positive"));
        *slot = Enclosure::from_rational(&exact)?;
    }
    let mut radii = Vec::with_capacity(frequencies.len());
    let mut weights = Vec::with_capacity(frequencies.len());
    for l in frequencies {
        let mut square = Enclosure::ZERO;
        for (component, inverse) in l.iter().zip(&inverse) {
            let x = Enclosure::integer(i128::from(*component))?.multiply(*inverse)?;
            square = square.sum(x.multiply(x)?)?;
        }
        let root = Enclosure::point(square.upper().sqrt_upper()?);
        let radius = two_pi.multiply(root)?.upper();
        radii.push(radius);
        weights.push(up(rho, radius)?.exp_upper()?);
    }
    Ok((radii, weights))
}

impl ReferenceCurve {
    /// Refusals in order: schema or degree (`ReferenceSchema`); a support of
    /// another problem or order (`ReferenceMismatch`); scalar widths
    /// (`ReferenceWidth`); `T` or `nu` other than the problem's
    /// (`ReferenceMismatch`); `rho <= 0`; no cells, a mode order other than
    /// [`reference_modes`]`(N)`, or rows other than `M + 1` by the mode count
    /// (`ReferenceShape`); value widths (`ReferenceWidth`); a node value or
    /// slope with `kappa_m · z != 0` (`NotSolenoidal`, the first by mode, then
    /// node, a value before its slope);
    /// `b_m(0)` other than `v_j/2` on the unit mode `e_j` of the problem's
    /// sine mode `j` and zero elsewhere (`InitialMismatch`): `v(0) = U` in
    /// the phase-translated frame of the module docs, where row `e_j` reads
    /// `2 b sin(2 pi (k_j · xi + phi_j))`.
    pub fn new(
        problem: &TerminalProblem3,
        support: &SupportLattice,
        data: &ReferenceData,
    ) -> Result<Self, CertificateRefusal> {
        if data.schema != REFERENCE_SCHEMA || data.time_degree != REFERENCE_TIME_DEGREE {
            return Err(CertificateRefusal::ReferenceSchema);
        }
        if support.problem() != problem.id() || support.order() != data.order {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        for value in [&data.time, &data.viscosity, &data.analytic_radius] {
            width(value)?;
        }
        if data.time != CertificateRational::exact(problem.time())
            || data.viscosity != CertificateRational::exact(problem.viscosity())
        {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        if !positive(&data.analytic_radius) {
            return Err(CertificateRefusal::NonPositiveAnalyticRadius);
        }
        let modes = reference_modes(data.order)?;
        let rows = data.cells as usize + 1;
        let shaped =
            |table: &[Vec<_>]| table.len() == rows && table.iter().all(|r| r.len() == modes.len());
        if data.cells == 0 || data.modes != modes || !shaped(&data.nodes) || !shaped(&data.slopes) {
            return Err(CertificateRefusal::ReferenceShape);
        }
        for value in data.nodes.iter().chain(&data.slopes).flatten().flatten() {
            width(value)?;
        }
        let lengths = problem.lengths();
        let k = support.matrix();
        let frequencies: Vec<[i64; 3]> = modes
            .iter()
            .map(|m| std::array::from_fn(|a| (0..3).map(|j| k[a][j] * i64::from(m[j])).sum()))
            .collect();
        // `kappa_m = 2 pi (l_a/L_a)_a` for `l = K m`; `w = l_a d_a prod_(b != a) n_b`
        // is a positive multiple of it for `L_a = n_a/d_a`.
        let inverse = lengths.map(|length| {
            CertificateRational::exact(length)
                .reciprocal()
                .unwrap_or_else(|| unreachable!("problem lengths are positive"))
        });
        for (mode, l) in frequencies.iter().enumerate() {
            let mut exact = Vec::with_capacity(3);
            for (component, inverse) in l.iter().zip(&inverse) {
                exact.push(CertificateRational::integer(*component).multiply(inverse)?);
            }
            let narrow: Option<Vec<i128>> = (0..3)
                .map(|a| {
                    (0..3).filter(|b| *b != a).try_fold(
                        i128::from(l[a]).checked_mul(lengths[a].denominator())?,
                        |acc, b| acc.checked_mul(lengths[b].numerator()),
                    )
                })
                .collect();
            for (node, (values, slopes)) in data.nodes.iter().zip(&data.slopes).enumerate() {
                for z in [&values[mode], &slopes[mode]] {
                    if !orthogonal(narrow.as_deref(), &exact, z)? {
                        return Err(CertificateRefusal::NotSolenoidal { node, mode });
                    }
                }
            }
        }
        for (m, value) in modes.iter().zip(&data.nodes[0]) {
            let unit = (0..3).find(|j| *m == std::array::from_fn(|i| i32::from(i == *j)));
            let expected: [CertificateRational; 3] = match unit {
                Some(j) => {
                    let v = problem.modes()[j].sine().velocity();
                    let half = |x| CertificateRational::exact(x).half();
                    [half(v[0])?, half(v[1])?, half(v[2])?]
                }
                None => std::array::from_fn(|_| CertificateRational::zero()),
            };
            if *value != expected {
                return Err(CertificateRefusal::InitialMismatch);
            }
        }
        let (radii, weights) = radii_and_weights(&lengths, &frequencies, &data.analytic_radius)?;
        let nu = Enclosure::from_rational(&data.viscosity)?.upper();
        let mut forcing = Dyadic::ZERO;
        for (j, mode) in problem.modes().iter().enumerate() {
            let unit: [i32; 3] = std::array::from_fn(|i| i32::from(i == j));
            let index = modes
                .iter()
                .position(|m| *m == unit)
                .ok_or(CertificateRefusal::ReferenceShape)?;
            let v = mode
                .sine()
                .velocity()
                .map(|x| Enclosure::from_rational(&CertificateRational::exact(x)));
            let v = [v[0]?, v[1]?, v[2]?];
            let r = radii[index];
            let term = up(up(up(weights[index], nu)?, up(r, r)?)?, norm_upper(&v)?)?;
            forcing = plus(forcing, term)?;
        }
        let cells = CertificateRational::new(i128::from(data.cells), 1)?;
        let inverse_cells = cells
            .reciprocal()
            .unwrap_or_else(|| unreachable!("the cell count is positive"));
        let width = data.time.multiply(&inverse_cells)?;
        let terminal = data
            .nodes
            .last()
            .ok_or(CertificateRefusal::ReferenceShape)?;
        Ok(Self {
            problem: problem.id().clone(),
            support: support.id().clone(),
            time: data.time.clone(),
            width,
            analytic_radius: data.analytic_radius.clone(),
            digest: data.digest,
            modes,
            radii,
            weights,
            nodes: enclose(&data.nodes)?.into_iter().map(Arc::from).collect(),
            exact_terminal: ExactTerminalNode::new(terminal),
            slopes: enclose(&data.slopes)?,
            forcing: forcing.to_rational()?,
            viscosity: data.viscosity.clone(),
            lengths,
            matrix: *k,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn support(&self) -> &SupportId {
        &self.support
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `h = T/M`, in s.
    pub fn width(&self) -> &CertificateRational {
        &self.width
    }
    pub fn time(&self) -> &CertificateRational {
        &self.time
    }
    pub fn cells(&self) -> usize {
        self.nodes.len() - 1
    }
    pub fn modes(&self) -> &[[i32; 3]] {
        &self.modes
    }
    /// The enclosed terminal node `b_m(T)` in `reference_modes` order.
    /// Its allocation is minted by curve admission. Clones share it and
    /// preserve all immutable nodes and slopes, so pointer identity can
    /// also identify the trace that supplied historical enclosures.
    pub(super) fn terminal_node(&self) -> &Arc<[[Enclosure; 3]]> {
        self.nodes
            .last()
            .unwrap_or_else(|| unreachable!("an admitted curve has at least one cell"))
    }
    pub(super) fn exact_terminal(&self) -> &ExactTerminalNode {
        &self.exact_terminal
    }
    /// The upper radii `r_m >= |kappa_m|` in `reference_modes` order.
    pub(super) fn radii(&self) -> &[Dyadic] {
        &self.radii
    }
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// `||v(0) - U||_rho = 0`: admission checked `b_m(0)` against `U` exactly.
    pub fn initial_error(&self) -> CertificateRational {
        CertificateRational::zero()
    }
    /// `G_up >= ||g||_rho` for `g = -nu Delta U`: with `|g_(+-k_j)| = nu
    /// |kappa_j|^2 |v_j|/2`, `G_up = sum_j w_j nu r_j^2 |v_j|_2`, rounded up.
    pub fn forcing_bound(&self) -> &CertificateRational {
        &self.forcing
    }

    /// Whole-cell amplitude uppers on the original Hermite partition.
    /// Returns the selected physical wavevectors, their weighted factors
    /// and upper radii, and a direct sum over every remaining amplitude.
    pub(super) fn mixed_reference_cells(&self) -> Result<MixedReferenceCells, CertificateRefusal> {
        let mut selected = [0; 3];
        for (axis, index) in selected.iter_mut().enumerate() {
            let unit: [i32; 3] = std::array::from_fn(|i| i32::from(i == axis));
            *index = self
                .modes
                .iter()
                .position(|mode| *mode == unit)
                .ok_or(CertificateRefusal::ReferenceShape)?;
        }
        let shifts = std::array::from_fn(|axis| self.matrix.map(|row| row[axis]));
        let factors = selected.map(|index| [self.weights[index], self.radii[index]]);
        let mut cells = Vec::new();
        cells
            .try_reserve_exact(self.cells())
            .map_err(|_| CertificateRefusal::Capacity)?;
        let (h, table) = self.hermite_table()?;
        for cell in 0..self.cells() {
            let mut bound = MixedReferenceCell {
                selected: [Dyadic::ZERO; 3],
                rest: [Dyadic::ZERO; 2],
            };
            for index in 0..self.modes.len() {
                let c = self.mode_coefficients(cell, index, h, &table)?;
                let amplitude = coefficient_mass(&c)?;
                if let Some(axis) = selected.iter().position(|&i| i == index) {
                    bound.selected[axis] = amplitude;
                } else {
                    let weighted = up(self.weights[index], amplitude)?;
                    bound.rest[0] = plus(bound.rest[0], weighted)?;
                    bound.rest[1] = plus(bound.rest[1], up(weighted, self.radii[index])?)?;
                }
            }
            for rest in &mut bound.rest {
                *rest = Enclosure::point(*rest).shifted(1)?.upper();
            }
            cells.push(bound);
        }
        Ok(MixedReferenceCells {
            shifts,
            factors,
            cells,
        })
    }

    fn hermite_table(&self) -> Result<(Enclosure, [[Enclosure; 4]; 4]), CertificateRefusal> {
        let h = Enclosure::from_rational(&self.width)?;
        let mut table = [[Enclosure::ZERO; 4]; 4];
        for (row, entries) in table.iter_mut().zip(HERMITE) {
            for (slot, entry) in row.iter_mut().zip(entries) {
                *slot = table_entry(entry)?;
            }
        }
        Ok((h, table))
    }

    fn mode_coefficients(
        &self,
        cell: usize,
        mode: usize,
        h: Enclosure,
        table: &[[Enclosure; 4]; 4],
    ) -> Result<[[Enclosure; 3]; 4], CertificateRefusal> {
        let (y, z) = (self.nodes[cell][mode], self.nodes[cell + 1][mode]);
        let (dy, dz) = (self.slopes[cell][mode], self.slopes[cell + 1][mode]);
        let mut c = [[Enclosure::ZERO; 3]; 4];
        for a in 0..3 {
            let basis = [y[a], z[a], h.multiply(dy[a])?, h.multiply(dz[a])?];
            for (power, row) in table.iter().enumerate() {
                for (entry, b) in row.iter().zip(basis) {
                    c[power][a] = c[power][a].sum(entry.multiply(b)?)?;
                }
            }
        }
        Ok(c)
    }

    /// The enclosed cubic coefficients `c_(m,p)` of `cell`, indexed
    /// `[m][p][component]`.
    fn coefficients(&self, cell: usize) -> Result<Vec<[[Enclosure; 3]; 4]>, CertificateRefusal> {
        let (h, table) = self.hermite_table()?;
        let mut out = Vec::with_capacity(self.modes.len());
        for mode in 0..self.modes.len() {
            out.push(self.mode_coefficients(cell, mode, h, &table)?);
        }
        Ok(out)
    }

    /// Outward `V_up`, `D_up` of every cell, in order.
    pub fn cell_bounds(&self) -> Result<Vec<ReferenceCellBounds>, CertificateRefusal> {
        let mut out = Vec::with_capacity(self.cells());
        for cell in 0..self.cells() {
            let (mut velocity, mut derivative) = (Dyadic::ZERO, Dyadic::ZERO);
            let coefficients = self.coefficients(cell)?;
            for (c, (weight, radius)) in coefficients
                .iter()
                .zip(self.weights.iter().zip(&self.radii))
            {
                let weighted = up(*weight, coefficient_mass(c)?)?;
                velocity = plus(velocity, weighted)?;
                derivative = plus(derivative, up(weighted, *radius)?)?;
            }
            let twice = |x: Dyadic| Enclosure::point(x).shifted(1).map(Enclosure::upper);
            out.push(ReferenceCellBounds {
                velocity: twice(velocity)?.to_rational()?,
                derivative: twice(derivative)?.to_rational()?,
            });
        }
        Ok(out)
    }
}

fn coefficient_mass(c: &[[Enclosure; 3]; 4]) -> Result<Dyadic, CertificateRefusal> {
    let mut sum = Dyadic::ZERO;
    for vector in c {
        sum = plus(sum, norm_upper(vector)?)?;
    }
    Ok(sum)
}

/// Compares every cell's `V_up`, `D_up` with the supplied `(V_i, D_i)`.
/// Refusals: a count other than `M` (`ReferenceShape`), widths, a negative
/// supplied value, then the first `V_up > V_i` or `D_up > D_i` in cell order
/// (`ReferenceBoundExceeded`).
pub fn check_reference_cells(
    curve: &ReferenceCurve,
    supplied: &[(CertificateRational, CertificateRational)],
) -> Result<ReferenceCertificate, CertificateRefusal> {
    if supplied.len() != curve.cells() {
        return Err(CertificateRefusal::ReferenceShape);
    }
    for (v, d) in supplied {
        admitted(v)?;
        admitted(d)?;
        if v.is_negative() || d.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
    }
    let bounds = curve.cell_bounds()?;
    let mut cells = Vec::with_capacity(bounds.len());
    for (cell, (bounds, (v, d))) in bounds.into_iter().zip(supplied).enumerate() {
        if !at_most(&bounds.velocity, v)? {
            let which = ReferenceBound::Velocity;
            return Err(CertificateRefusal::ReferenceBoundExceeded { cell, which });
        }
        if !at_most(&bounds.derivative, d)? {
            let which = ReferenceBound::Derivative;
            return Err(CertificateRefusal::ReferenceBoundExceeded { cell, which });
        }
        cells.push(ReferenceCell {
            bounds,
            velocity: v.clone(),
            derivative: d.clone(),
        });
    }
    Ok(ReferenceCertificate {
        problem: curve.problem.clone(),
        support: curve.support.clone(),
        analytic_radius: curve.analytic_radius.clone(),
        width: curve.width.clone(),
        digest: curve.digest,
        terminal: Arc::clone(curve.terminal_node()),
        exact_terminal: curve.exact_terminal.clone(),
        cells,
        forcing: curve.forcing.clone(),
    })
}

impl ReferenceCertificate {
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn support(&self) -> &SupportId {
        &self.support
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `h`, in s.
    pub fn width(&self) -> &CertificateRational {
        &self.width
    }
    /// The SHA-256 the caller pinned for the source bytes, carried as an
    /// identity; nothing here checks it against the data.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    pub(super) fn terminal_node(&self) -> &Arc<[[Enclosure; 3]]> {
        &self.terminal
    }
    pub(super) fn same_trace(&self, terminal: &Arc<[[Enclosure; 3]]>) -> bool {
        Arc::ptr_eq(&self.terminal, terminal)
    }
    pub(super) fn exact_terminal(&self) -> &ExactTerminalNode {
        &self.exact_terminal
    }
    pub fn cells(&self) -> &[ReferenceCell] {
        &self.cells
    }
    /// `r0 = ||v(0) - U||_rho = 0`, from admission.
    pub fn initial_error(&self) -> CertificateRational {
        CertificateRational::zero()
    }
    /// `G_up >= ||g||_rho`.
    pub fn forcing_bound(&self) -> &CertificateRational {
        &self.forcing
    }
    /// Whether `G_up <= supplied`. Refuses a supplied value wider than `OPERAND_BITS`.
    pub fn forcing_within(
        &self,
        supplied: &CertificateRational,
    ) -> Result<bool, CertificateRefusal> {
        admitted(supplied)?;
        at_most(&self.forcing, supplied)
    }
    pub fn continuity(&self) -> ReferenceContinuity {
        ReferenceContinuity::SharedHermiteNodes
    }
    /// `Conditional` pending linkage of Rust admission and outward cell
    /// bounds to the exact premises of the Lean unit-factor theorem.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// A [`ContinuationChain`] whose `V`, `D`, `eps` and `G` are the checked
/// reference's: (F1) and (F2) hold for its records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReferencedChain {
    chain: ContinuationChain,
    residual: ReferenceResidualCertificate,
}

impl ContinuationChain {
    /// Binds the chain to the joint cell and residual certificate of one
    /// curve. Refusals: another problem, `rho` or support order, a substep
    /// straddling a cell boundary, or a substep whose `V`, `D`, `eps` differ
    /// from its cell's accepted `V_i`, `D_i`, `eps_i` (`ReferenceMismatch`);
    /// `G_up` above the restart `G` (`ForcingExceeded`).
    pub fn bind_reference(
        self,
        residual: ReferenceResidualCertificate,
    ) -> Result<ReferencedChain, CertificateRefusal> {
        let reference = residual.reference();
        if self.problem() != &reference.problem
            || self.analytic_radius() != &reference.analytic_radius
            || self.reference_order() != reference.support.order()
        {
            return Err(CertificateRefusal::ReferenceMismatch);
        }
        let count = reference.cells.len();
        let boundary = |c: usize| -> Result<CertificateRational, CertificateRefusal> {
            let c = CertificateRational::new(c as i128, 1)?;
            Ok(c.multiply(&reference.width)?)
        };
        let mut cell = 0;
        let mut end = boundary(1)?;
        for (record, pair) in self.records().iter().zip(self.times().windows(2)) {
            while cell + 1 < count && at_most(&end, &pair[0])? {
                cell += 1;
                end = boundary(cell + 1)?;
            }
            let (Some(accepted), Some(eps)) =
                (reference.cells.get(cell), residual.cells().get(cell))
            else {
                return Err(CertificateRefusal::ReferenceMismatch);
            };
            let operands = record.operands();
            if !at_most(&pair[1], &end)?
                || operands.velocity != accepted.velocity
                || operands.derivative != accepted.derivative
                || operands.residual != *eps.residual()
            {
                return Err(CertificateRefusal::ReferenceMismatch);
            }
        }
        if !reference.forcing_within(&self.restart().forcing)? {
            return Err(CertificateRefusal::ForcingExceeded);
        }
        Ok(ReferencedChain {
            chain: self,
            residual,
        })
    }
}

impl ReferencedChain {
    pub fn chain(&self) -> &ContinuationChain {
        &self.chain
    }
    pub fn reference(&self) -> &ReferenceCertificate {
        self.residual.reference()
    }
    pub fn residual(&self) -> &ReferenceResidualCertificate {
        &self.residual
    }
    /// `Conditional` pending linkage of the Rust reference, restart and
    /// chain checks to the premises of the Lean unit-factor theorem.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

#[cfg(test)]
pub(super) mod tests;

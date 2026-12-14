//! Admission and per-cell norm bounds of a packed Bernstein sine reference.
//!
//! A [`BernsteinReferenceData`] carries the supplier's curve
//! `v(t) = sum_l b_l(t)` over the positive representatives `l` of the
//! [`PhysicalSupport`] `q = |kappa_l| <= N_v`, on `C` cells of width `h` to
//! the horizon `b = C h`. On cell `c` with `t = (c + s) h`, `s in [0, 1]`,
//!
//! ```text
//! b_l(t) = sum_(k = 0..=6) c_(l, 6c + k) B_k(s),   B_k(s) = C(6, k) s^k (1 - s)^(6 - k),
//! ```
//!
//! so cells `c` and `c + 1` share the control `6c + 6`: the curve is
//! continuous by construction (kinks are allowed) and a discontinuous
//! layout is unrepresentable. Every control is packed: an `[i64; 3]`
//! mantissa `m` with `c = m 2^e/d` for the reference's one [`ControlScale`].
//! The denominator `d` exists because the datum is not dyadic (`U` has
//! fifths), and `v(0) = U` is checked exactly.
//!
//! Phase convention. Row `l` stands for `2 b_l sin(kappa_l · x)` in the
//! translated frame of [`ReferenceCurve`](super::ReferenceCurve), where the
//! problem's phases vanish; the conjugate `-l` carries `-b_l`, so a pair
//! counts twice in every norm. The datum row `k_j` (or its representative,
//! with the sign flipped) holds `v_j/2`.
//!
//! [`BernsteinReference::new`] admits the data against a
//! [`TerminalProblem3`]: schema, cell count, horizon `b = C h >= T`, the
//! exact physical support (every nonzero module frequency with `q <= N_v`,
//! once, in canonical order, nothing else), the control layout, exactly
//! solenoidal controls `n_l · m = 0` in integers, and `v(0) = U` exactly.
//! [`BernsteinReference::certify`] bounds, per cell and with outward
//! `Enclosure` arithmetic,
//!
//! ```text
//! V_c = 2 max_k sum_l e^(rho q_l) |c_(l,k)|_2       >= sup_s A_rho(v)
//! D_c = 2 max_k sum_l q_l e^(rho q_l) |c_(l,k)|_2   >= sup_s H_rho(v)
//! H_c = 2 max_k sum_l q_l |c_(l,k)|_2               >= sup_s H_0(v)
//! ```
//!
//! since the Bernstein basis is a nonnegative partition of unity on
//! `[0, 1]`, so `|b_l(s)| <= sum_k B_k(s) |c_(l,k)|` and the weighted sum is
//! a convex combination of its control values. The supplier's bounds must
//! dominate them exactly. The defect (residual) of the curve is not bounded
//! here; [`check_bernstein_defect`] bounds it per cell. Both certificates
//! stay [`SupplierEvidence::Conditional`].
//!
//! Digest. [`BernsteinReferenceData::decode`] verifies a record's SHA-256
//! trailer; admission recomputes [`BernsteinReferenceData::record_digest`],
//! the SHA-256 of the canonical record ([`codec`]), and refuses data whose
//! `digest` differs, so [`BernsteinReference::digest`] names the admitted
//! data exactly. It is an identity, not an authority: anyone can compute it.
//!
//! Contract. The horizon `b` is the reference's own, not the problem's `T`;
//! [`ProblemId`] is unchanged and `b >= T` is required. The support is named
//! by a [`PhysicalSupportId`], never by a [`SupportId`](super::SupportId)
//! index order: Theorem M′ reads `N_v` off it.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::dyadic::{Dyadic, Enclosure};
use super::identity::{PhysicalSupportId, ProblemId};
use super::problem::TerminalProblem3;
use super::verdict::{SupplierEvidence, admitted};
use std::cmp::Ordering;
use std::num::NonZeroU64;

mod bounds;
mod codec;
mod defect;
mod support;

pub use codec::{
    BERNSTEIN_RECORD_BYTES, BERNSTEIN_RECORD_MAGIC, BERNSTEIN_RECORD_VERSION, BernsteinCodecDefect,
};
pub use defect::{
    BernsteinDefect, BernsteinDefectCell, BernsteinDefectCertificate, BernsteinDefectSums,
    BernsteinDefectTerm, DEFECT_OUTPUT_ROWS, DEFECT_PAIR_WORK, check_bernstein_defect,
};
pub use support::{
    PHYSICAL_SUPPORT_CAP, PHYSICAL_SUPPORT_RADIUS, PHYSICAL_SUPPORT_ROWS, PhysicalSupport,
    PhysicalSupportDefect,
};

/// The admitted schema tag.
pub const BERNSTEIN_SCHEMA: &str = "navier.bernstein_sine.v1";
/// The polynomial degree in time on every cell.
pub const BERNSTEIN_DEGREE: usize = 6;
/// The largest admitted cell count, twice the stretch design's 1200.
pub const BERNSTEIN_CELL_CAP: u32 = 2400;

/// The common scale `2^exponent / denominator` of every packed control,
/// with an odd denominator, so each scale has one spelling.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ControlScale {
    exponent: i32,
    denominator: NonZeroU64,
}

/// Why a value has no packed mantissa at a scale.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PackingDefect {
    /// `value d 2^-e` is not an integer.
    Inexact,
    /// `value d 2^-e` is an integer outside `i64`.
    Overflow,
    /// The scale's denominator is even: `2^e/(2d)` is spelled `2^(e-1)/d`.
    EvenDenominator,
}

impl ControlScale {
    /// Refuses an even denominator (`BernsteinPacking` with
    /// `EvenDenominator`).
    pub fn new(exponent: i32, denominator: NonZeroU64) -> Result<Self, CertificateRefusal> {
        if denominator.get().is_multiple_of(2) {
            return Err(CertificateRefusal::BernsteinPacking {
                defect: PackingDefect::EvenDenominator,
            });
        }
        Ok(Self {
            exponent,
            denominator,
        })
    }
    pub fn exponent(self) -> i32 {
        self.exponent
    }
    pub fn denominator(self) -> NonZeroU64 {
        self.denominator
    }

    /// The exact control `m 2^e/d`.
    pub fn value(self, mantissa: i64) -> Result<CertificateRational, CertificateRefusal> {
        let magnitude = u128::from(mantissa.unsigned_abs());
        let dyadic = CertificateRational::from_dyadic(mantissa < 0, magnitude, self.exponent)?;
        Ok(dyadic.multiply(&self.inverse()?)?)
    }

    /// The mantissa `m` with `m 2^e/d = value` exactly. Refusals
    /// (`BernsteinPacking`): `Inexact`, then `Overflow`.
    pub fn pack(self, value: &CertificateRational) -> Result<i64, CertificateRefusal> {
        let refuse = |defect| CertificateRefusal::BernsteinPacking { defect };
        let shift = self
            .exponent
            .checked_neg()
            .ok_or(CertificateRefusal::Capacity)?;
        let lift = CertificateRational::from_dyadic(false, 1, shift)?;
        let d = i128::from(self.denominator.get());
        let scaled = value
            .multiply(&CertificateRational::new(d, 1)?)?
            .multiply(&lift)?;
        if scaled.bit_sizes().1 > 1 {
            return Err(refuse(PackingDefect::Inexact));
        }
        let (negative, magnitude, _) = scaled
            .narrow_parts()
            .ok_or(refuse(PackingDefect::Overflow))?;
        let signed = i128::try_from(magnitude).map_err(|_| refuse(PackingDefect::Overflow))?;
        let signed = if negative { -signed } else { signed };
        i64::try_from(signed).map_err(|_| refuse(PackingDefect::Overflow))
    }

    fn inverse(self) -> Result<CertificateRational, CertificateRefusal> {
        CertificateRational::new(1, u128::from(self.denominator.get()))
    }

    /// An enclosure of `2^e/d`.
    fn enclosure(self) -> Result<Enclosure, CertificateRefusal> {
        let power = Enclosure::point(Dyadic::from_parts(1, self.exponent)?);
        power.multiply(Enclosure::from_rational(&self.inverse()?)?)
    }

    /// An upper bound of `2^e/d`.
    fn upper(self) -> Result<Dyadic, CertificateRefusal> {
        Ok(self.enclosure()?.upper())
    }
}

/// Per-cell uppers `V_c`, `D_c`, `H_c`: supplier data, or computed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinBounds {
    /// `V_c >= sup A_rho(v(t))`.
    pub velocity: CertificateRational,
    /// `D_c >= sup H_rho(v(t))`.
    pub derivative: CertificateRational,
    /// `H_c >= sup H_0(v(t))`.
    pub base: CertificateRational,
}

/// Which supplied cell bound a computed upper exceeds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BernsteinBound {
    Velocity,
    Derivative,
    Base,
}

/// Why the reference is continuous in time across cells.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BernsteinContinuity {
    /// Cells `c` and `c + 1` read control `6c + 6` from one slot, and the
    /// Bernstein basis interpolates its end controls.
    SharedEndControls,
}

/// Supplier data of a packed Bernstein reference; unchecked until
/// [`BernsteinReference::new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinReferenceData {
    pub schema: String,
    /// The [`ProblemId`] bytes of the problem the record is for.
    pub problem: Vec<u8>,
    /// `N_v`, in 1/m: the physical support `q <= N_v`.
    pub support: u32,
    /// `C`, the number of cells.
    pub cells: u32,
    /// `h`, in s.
    pub width: CertificateRational,
    /// `b = C h`, in s.
    pub horizon: CertificateRational,
    /// `rho`, in m: the radius of every norm.
    pub analytic_radius: CertificateRational,
    pub scale: ControlScale,
    /// The representatives `l` in canonical order, up to [`PHYSICAL_SUPPORT_ROWS`] rows.
    pub modes: Vec<[i64; 3]>,
    /// `6 C + 1` controls of every row, control-major then row-major: control
    /// `g` of row `r` at `g * rows + r`.
    pub controls: Vec<[i64; 3]>,
    /// `(V_c, D_c, H_c)` per cell.
    pub bounds: Vec<BernsteinBounds>,
    /// The supplier's defect allowance `eps_c` per cell, the `supplied` of
    /// [`check_bernstein_defect`]; admission checks only its shape.
    pub defects: Vec<CertificateRational>,
    /// SHA-256 of the canonical record before its trailer: filled by
    /// [`Self::decode`], or set from [`Self::record_digest`]; admission
    /// refuses any other value.
    pub digest: [u8; 32],
}

/// An admitted reference bound to one problem and physical support.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinReference {
    problem: ProblemId,
    support: PhysicalSupport,
    /// `nu` and `|T| = L_1 L_2 L_3` of the problem, for the defect.
    viscosity: CertificateRational,
    volume: CertificateRational,
    cells: usize,
    width: CertificateRational,
    horizon: CertificateRational,
    analytic_radius: CertificateRational,
    scale: ControlScale,
    controls: Vec<[i64; 3]>,
    supplied: Vec<BernsteinBounds>,
    defects: Vec<CertificateRational>,
    digest: [u8; 32],
}

fn positive(value: &CertificateRational) -> bool {
    !value.is_negative() && !value.is_zero()
}

fn at_most(
    left: &CertificateRational,
    right: &CertificateRational,
) -> Result<bool, CertificateRefusal> {
    Ok(left.compare(right)? != Ordering::Greater)
}

/// `(cell, k)` of global control `g`: the cell it starts, or the last cell
/// for the final control.
fn position(g: usize, cells: usize) -> (usize, usize) {
    let cell = (g / BERNSTEIN_DEGREE).min(cells - 1);
    (cell, g - BERNSTEIN_DEGREE * cell)
}

impl BernsteinReference {
    /// Refusals in order: the schema (`BernsteinSchema`); a problem other
    /// than `problem` (`ProblemMismatch`); a cell count outside
    /// `1..=BERNSTEIN_CELL_CAP` (`BernsteinShape`); a supplied row count
    /// above [`PHYSICAL_SUPPORT_ROWS`] (`Capacity`); `h` or `b` wider than the
    /// admitted operands (`OperandWidth`); `h <= 0`, `b != C h` or `b < T`
    /// (`BernsteinHorizon`); `rho` wide or `<= 0`; the radius and the exact
    /// support ([`PhysicalSupport`]); a control count other than
    /// `(6 C + 1) rows`, or a bound or defect count other than `C`
    /// (`BernsteinShape`); a wide or negative supplied bound or `eps_c`; the
    /// first control in storage order with `n_l · m != 0`
    /// (`BernsteinSolenoidal`); control `0` other than `U`
    /// (`BernsteinInitial`), including a datum frequency off the support or a
    /// datum value the scale cannot pack. Finally, the wire checks in
    /// [`BernsteinReferenceData::record_digest`] and a mismatching
    /// `digest` (`BernsteinCodec` with `Digest`).
    pub fn new(
        problem: &TerminalProblem3,
        data: BernsteinReferenceData,
    ) -> Result<Self, CertificateRefusal> {
        if data.schema != BERNSTEIN_SCHEMA {
            return Err(CertificateRefusal::BernsteinSchema);
        }
        if data.problem != problem.id().as_bytes() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if data.cells == 0 || data.cells > BERNSTEIN_CELL_CAP {
            return Err(CertificateRefusal::BernsteinShape);
        }
        if data.modes.len() > PHYSICAL_SUPPORT_ROWS {
            return Err(CertificateRefusal::Capacity);
        }
        admitted(&data.width)?;
        admitted(&data.horizon)?;
        let count = CertificateRational::new(i128::from(data.cells), 1)?;
        if !positive(&data.width)
            || data.horizon != count.multiply(&data.width)?
            || !at_most(&CertificateRational::exact(problem.time()), &data.horizon)?
        {
            return Err(CertificateRefusal::BernsteinHorizon);
        }
        admitted(&data.analytic_radius)?;
        if !positive(&data.analytic_radius) {
            return Err(CertificateRefusal::NonPositiveAnalyticRadius);
        }
        let support = PhysicalSupport::new(problem, data.support)?;
        support.admit(&data.modes)?;
        // At most 2400 cells, so the cast is exact.
        let cells = data.cells as usize;
        let rows = support.frequencies().len();
        let expected = (BERNSTEIN_DEGREE * cells + 1)
            .checked_mul(rows)
            .ok_or(CertificateRefusal::Capacity)?;
        if data.controls.len() != expected
            || data.bounds.len() != cells
            || data.defects.len() != cells
        {
            return Err(CertificateRefusal::BernsteinShape);
        }
        let supplied = data
            .bounds
            .iter()
            .flat_map(|bound| [&bound.velocity, &bound.derivative, &bound.base]);
        for value in supplied.chain(&data.defects) {
            admitted(value)?;
            if value.is_negative() {
                return Err(CertificateRefusal::NegativeOperand);
            }
        }
        solenoidal(support.waves(), &data.controls, cells)?;
        if data.controls[..rows] != initial(problem, &support, data.scale)? {
            return Err(CertificateRefusal::BernsteinInitial);
        }
        if data.record_digest()? != data.digest {
            return Err(CertificateRefusal::BernsteinCodec {
                defect: BernsteinCodecDefect::Digest,
            });
        }
        let mut volume = CertificateRational::new(1, 1)?;
        for length in problem.lengths() {
            volume = volume.multiply(&CertificateRational::exact(length))?;
        }
        Ok(Self {
            problem: problem.id().clone(),
            support,
            viscosity: CertificateRational::exact(problem.viscosity()),
            volume,
            cells,
            width: data.width,
            horizon: data.horizon,
            analytic_radius: data.analytic_radius,
            scale: data.scale,
            controls: data.controls,
            supplied: data.bounds,
            defects: data.defects,
            digest: data.digest,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn support(&self) -> &PhysicalSupport {
        &self.support
    }
    /// `C`.
    pub fn cells(&self) -> usize {
        self.cells
    }
    /// `h`, in s.
    pub fn width(&self) -> &CertificateRational {
        &self.width
    }
    /// `b = C h >= T`, in s.
    pub fn horizon(&self) -> &CertificateRational {
        &self.horizon
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    pub fn scale(&self) -> ControlScale {
        self.scale
    }
    /// The supplier's `eps_c` per cell, unchecked until
    /// [`check_bernstein_defect`].
    pub fn defects(&self) -> &[CertificateRational] {
        &self.defects
    }
    /// The SHA-256 of the admitted data's canonical record, recomputed at
    /// admission.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// The seven controls of `cell`, control-major then row-major; `None`
    /// past the last cell.
    pub fn cell_controls(&self, cell: usize) -> Option<&[[i64; 3]]> {
        let rows = self.support.frequencies().len();
        let start = BERNSTEIN_DEGREE.checked_mul(cell)?.checked_mul(rows)?;
        (cell < self.cells).then(|| &self.controls[start..start + (BERNSTEIN_DEGREE + 1) * rows])
    }
    /// `||v(0) - U||_rho = 0`: admission checked control `0` against `U`
    /// exactly.
    pub fn initial_error(&self) -> CertificateRational {
        CertificateRational::zero()
    }

    /// Outward `(V_c, D_c, H_c)` of every cell, in order.
    pub fn cell_bounds(&self) -> Result<Vec<BernsteinBounds>, CertificateRefusal> {
        let weights = bounds::weights(&self.support, &self.analytic_radius)?;
        let sums = bounds::control_sums(&weights, &self.controls)?;
        bounds::cell_uppers(&sums, self.scale.upper()?)?
            .into_iter()
            .map(|[velocity, derivative, base]| {
                Ok(BernsteinBounds {
                    velocity: velocity.to_rational()?,
                    derivative: derivative.to_rational()?,
                    base: base.to_rational()?,
                })
            })
            .collect()
    }

    /// Compares every cell's computed bounds with the supplied ones; refuses
    /// the first `V`, then `D`, then `H` above its supplied value in cell
    /// order (`BernsteinBoundExceeded`).
    pub fn certify(&self) -> Result<BernsteinReferenceCertificate, CertificateRefusal> {
        let computed = self.cell_bounds()?;
        let mut cells = Vec::with_capacity(self.cells);
        for (cell, (bounds, supplied)) in computed.into_iter().zip(&self.supplied).enumerate() {
            let pairs = [
                (
                    &bounds.velocity,
                    &supplied.velocity,
                    BernsteinBound::Velocity,
                ),
                (
                    &bounds.derivative,
                    &supplied.derivative,
                    BernsteinBound::Derivative,
                ),
                (&bounds.base, &supplied.base, BernsteinBound::Base),
            ];
            for (computed, supplied, which) in pairs {
                if !at_most(computed, supplied)? {
                    return Err(CertificateRefusal::BernsteinBoundExceeded { cell, which });
                }
            }
            cells.push(BernsteinCell {
                bounds,
                accepted: supplied.clone(),
            });
        }
        Ok(BernsteinReferenceCertificate {
            problem: self.problem.clone(),
            support: self.support.id().clone(),
            width: self.width.clone(),
            horizon: self.horizon.clone(),
            analytic_radius: self.analytic_radius.clone(),
            digest: self.digest,
            cells,
        })
    }
}

/// The first control in storage order with `n_l · m != 0`, exactly in
/// `i128` (`|n_l| < 2^9`, `|m| <= 2^63`).
fn solenoidal(
    waves: &[[i64; 3]],
    controls: &[[i64; 3]],
    cells: usize,
) -> Result<(), CertificateRefusal> {
    for (g, row) in controls.chunks_exact(waves.len().max(1)).enumerate() {
        for (mode, (n, m)) in waves.iter().zip(row).enumerate() {
            let divergence: i128 = n
                .iter()
                .zip(m)
                .map(|(n, m)| i128::from(*n) * i128::from(*m))
                .sum();
            if divergence != 0 {
                let (cell, control) = position(g, cells);
                return Err(CertificateRefusal::BernsteinSolenoidal {
                    cell,
                    control,
                    mode,
                });
            }
        }
    }
    Ok(())
}

/// The packed control `0` of `U`: `s v_j/2` on the row of `k_j = s rep`,
/// zero elsewhere. A datum frequency off the support or a value the scale
/// cannot pack is `BernsteinInitial`.
fn initial(
    problem: &TerminalProblem3,
    support: &PhysicalSupport,
    scale: ControlScale,
) -> Result<Vec<[i64; 3]>, CertificateRefusal> {
    let mut out = vec![[0_i64; 3]; support.frequencies().len()];
    for mode in problem.modes() {
        let sine = mode.sine();
        let (row, sign) = support
            .locate(sine.frequency().map(i64::from))?
            .ok_or(CertificateRefusal::BernsteinInitial)?;
        for (slot, v) in out[row].iter_mut().zip(sine.velocity()) {
            let half = CertificateRational::exact(v).half()?;
            let signed = if sign < 0 { half.negate() } else { half };
            *slot = scale
                .pack(&signed)
                .map_err(|_| CertificateRefusal::BernsteinInitial)?;
        }
    }
    Ok(out)
}

/// One checked cell: the computed uppers and the accepted supplier values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinCell {
    bounds: BernsteinBounds,
    accepted: BernsteinBounds,
}

impl BernsteinCell {
    /// The outward uppers computed from the controls.
    pub fn bounds(&self) -> &BernsteinBounds {
        &self.bounds
    }
    /// The supplied bounds, each at least its computed upper.
    pub fn accepted(&self) -> &BernsteinBounds {
        &self.accepted
    }
}

/// Cell bounds of an admitted Bernstein reference that meet the supplier's.
/// Sealed: built only by [`BernsteinReference::certify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinReferenceCertificate {
    problem: ProblemId,
    support: PhysicalSupportId,
    width: CertificateRational,
    horizon: CertificateRational,
    analytic_radius: CertificateRational,
    digest: [u8; 32],
    cells: Vec<BernsteinCell>,
}

impl BernsteinReferenceCertificate {
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// The physical support `q <= N_v`, with `N_v` in its bytes.
    pub fn support(&self) -> &PhysicalSupportId {
        &self.support
    }
    /// `h`, in s.
    pub fn width(&self) -> &CertificateRational {
        &self.width
    }
    /// `b = C h >= T`, in s: the reference's horizon, not the problem's `T`.
    pub fn horizon(&self) -> &CertificateRational {
        &self.horizon
    }
    /// `rho`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// The SHA-256 of the reference's canonical record, recomputed at
    /// admission.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    pub fn cells(&self) -> &[BernsteinCell] {
        &self.cells
    }
    /// `r0 = ||v(0) - U||_rho = 0`, from admission.
    pub fn initial_error(&self) -> CertificateRational {
        CertificateRational::zero()
    }
    pub fn continuity(&self) -> BernsteinContinuity {
        BernsteinContinuity::SharedEndControls
    }
    /// `Conditional`: the defect of the curve is not bounded and the
    /// theorem that consumes the bounds is not authored.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

#[cfg(test)]
mod tests;

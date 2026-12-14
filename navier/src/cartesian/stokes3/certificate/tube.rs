//! The moving tube of Theorem M′ and its handoff into Theorem G.
//!
//! Around a reference `v` supported at `q <= N_v`, on `K` cells of width `h`
//! to `b = K h`, the checker propagates three envelopes by exact
//! exponential-polynomial closed forms (module [`envelope`]): the `L^2`
//! error `D`, the base tail `W >= A_sigma(Q_(L_0) e)` of Lemma A and the child
//! tail `Y >= A_sigma(Q_N e)` of Lemma B with parent `L_0`,
//!
//! ```text
//! D' = -a D + eps_c + gamma
//! W' = -lambda_c W + (S_c L_0 + H_c) C(L_0) D + L_0 R_c^2 + eta_0,   lambda_c = nu L_0^2 - S_c L_0 - H_c
//! Y' = -nu N^2 Y + (S_c N + H_c + k) W + k C((N/2, L_0]) D + eta_1, k = N (R_c + C(N/2) D/2)
//! ```
//!
//! from `D(0) = r_0`, `W(0) = d_0`, `Y(0) = d_1`. Before integration every
//! cell needs `lambda_c > 0` and `L_0, N >= (S_c + R_c)/(2 nu)`. On every
//! cell the guard of the first-contact argument is checked in its finite form
//!
//! ```text
//! C(L_0) max(D_c, D_(c+1)) + max(W(t_c), F_(c, max)/lambda_c) < R_c,
//! F_(c, max) = (S_c L_0 + H_c) C(L_0) max(D_c, D_(c+1)) + L_0 R_c^2 + eta_0,
//! ```
//!
//! sound because `D` is monotone on a cell and `W' <= -lambda_c W + F_(c, max)`.
//! At `b` the handoff gates of Theorem G are, with `J = 5/(4 nu N)`,
//!
//! ```text
//! eps_z + gamma <= alpha delta_z                               residual
//! D(b) + j <= delta_z                                          entry
//! d_z >= Y(b) + j_tail                                         tail
//! x_z + d_z + E_z + J (2 S_z R_z + R_z^2) < R_z                trap
//! ```
//!
//! with `x_z = C(N) delta_z` and `E_z = eta_1/(nu N^2) + E_res`. The four
//! conversion constants are supplier rationals checked against the outward
//! uppers of [`ConversionConstants`]. A [`DataBall`] states the region
//! `gamma <= gamma_max`, `r_0 + slope gamma <= r_max` with
//! `slope >= (e^(a b) - 1)/a`: the envelopes run once at the dominating
//! corner `(r_max, 0)` and the residual gate at `gamma_max`.
//!
//! Nothing here proves Theorem M′ or Theorem G, so a [`TubeCertificate`] is
//! `SupplierEvidence::Conditional`. The design values are inputs; nothing is
//! derived from binary64.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::bernstein::BernsteinDefectCertificate;
use super::dyadic::Enclosure;
use super::identity::{PhysicalSupportId, ProblemId};
use super::problem::TerminalProblem3;
use super::verdict::admitted;
use std::cmp::Ordering;

mod check;
mod conversion;
mod envelope;
mod exponential;

pub use check::{
    HandoffReport, TailEnvelopeCell, TubeCertificate, TubeGate, TubeRegion, TubeReport, check_tube,
};
pub use conversion::{
    ConversionConstant, ConversionConstants, SuppliedConversion, TUBE_CONVERSION_WORK,
};

use exponential::Exponential;

/// The largest admitted cell count, that of the Bernstein reference.
pub const TUBE_CELL_CAP: u32 = super::bernstein::BERNSTEIN_CELL_CAP;

/// One value per cell, or one for every cell.
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(clippy::large_enum_variant, reason = "a design is built once")]
pub enum CellValues {
    Uniform(CertificateRational),
    PerCell(Vec<CertificateRational>),
}

impl CellValues {
    fn expand(&self, cells: usize) -> Result<Vec<CertificateRational>, CertificateRefusal> {
        match self {
            Self::Uniform(value) => Ok(vec![value.clone(); cells]),
            Self::PerCell(values) if values.len() == cells => Ok(values.clone()),
            Self::PerCell(_) => Err(CertificateRefusal::TubeShape),
        }
    }
}

/// The guard `R_c` per cell: untrusted witness data, checked against the
/// guard gate, never derived.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GuardProfile(Vec<CertificateRational>);

impl GuardProfile {
    pub fn new(values: Vec<CertificateRational>) -> Self {
        Self(values)
    }
    /// The constant profile `R` on `cells` cells.
    pub fn uniform(value: CertificateRational, cells: usize) -> Self {
        Self(vec![value; cells])
    }
    pub fn values(&self) -> &[CertificateRational] {
        &self.0
    }
}

/// The incoming error: `D(0) = l2`, and `tails = [d_0, d_1]` with
/// `d_0 >= A_sigma(Q_(L_0) e(0))`, `d_1 >= A_sigma(Q_N e(0))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitialError {
    pub l2: CertificateRational,
    pub tails: [CertificateRational; 2],
}

/// A time-independent module forcing shift: `l2 = gamma >= ||g' - g||_2`,
/// added to every cell's defect and to the centre's residual, and
/// `tails = [eta_(L_0), eta_N]`, the allowances of the defect and the shift
/// above each cutoff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForcingShift {
    pub l2: CertificateRational,
    pub tails: [CertificateRational; 2],
}

impl InitialError {
    /// The zero error of the point certificate.
    pub fn zero() -> Self {
        Self {
            l2: CertificateRational::zero(),
            tails: [CertificateRational::zero(), CertificateRational::zero()],
        }
    }
}

impl ForcingShift {
    /// The zero shift of the point certificate.
    pub fn zero() -> Self {
        Self {
            l2: CertificateRational::zero(),
            tails: [CertificateRational::zero(), CertificateRational::zero()],
        }
    }
}

/// The ball rule. With a ball, [`InitialError::l2`] is `r_max` and
/// [`ForcingShift::l2`] is `gamma_max`; the certified region is
/// `{(r, gamma) : gamma <= gamma_max, r + slope gamma <= r_max}`, which is
/// not a product of intervals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataBall {
    /// `>= (e^(a b) - 1)/a`; `128/5 >= 4 (e^2 - 1)` at `a = 1/4`, `b = 8`.
    pub slope: CertificateRational,
}

/// The centre and Theorem G's constants at the handoff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandoffTarget {
    /// `delta_z > 0`, the `L^2` radius of the centre's trap.
    pub delta_z: CertificateRational,
    /// `eps_z >= ||residual of z||_2`.
    pub eps_z: CertificateRational,
    /// `alpha > 0`, the centre's coercivity level.
    pub alpha: CertificateRational,
    /// `S_z >= A_sigma(z)`.
    pub s_z: CertificateRational,
    /// `R_z > 0`, Theorem G's radius.
    pub r_z: CertificateRational,
    /// `E_res`, the residual tail of `z` above `N`.
    pub e_res: CertificateRational,
    /// `j >= ||v(b) - z||_2`.
    pub j: CertificateRational,
    /// `j_tail >= A_sigma(Q_N (v(b) - z))`; zero when both live below `N`.
    pub j_tail: CertificateRational,
    /// `d_z` as recorded; `None` takes the computed `Y(b) + j_tail`.
    pub d_z: Option<CertificateRational>,
}

/// Everything but the per-cell reference bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TubeParameters {
    /// `a > 0`, the `L^2` rate.
    pub rate: CertificateRational,
    /// `L_0`, in 1/m.
    pub base_cutoff: u32,
    /// `N`, in 1/m.
    pub child_cutoff: u32,
    pub guards: GuardProfile,
    pub conversion: SuppliedConversion,
    pub initial: InitialError,
    pub forcing: ForcingShift,
    pub ball: Option<DataBall>,
    pub handoff: HandoffTarget,
}

/// A scalar design: the reference bounds as given.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TubeDesign {
    /// `N_v`, in 1/m.
    pub support: u32,
    /// `K`.
    pub cells: u32,
    /// `h`, in s.
    pub width: CertificateRational,
    /// `sigma`, in m.
    pub analytic_radius: CertificateRational,
    /// `eps_c >= sup ||defect||_2`.
    pub defects: CellValues,
    /// `S_c >= sup A_sigma(v)`.
    pub velocity: CellValues,
    /// `H_c >= sup H_sigma(v)`.
    pub derivative: CellValues,
    pub parameters: TubeParameters,
}

/// Where the per-cell bounds come from.
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(clippy::large_enum_variant, reason = "an identity, carried once")]
pub enum TubeSource {
    /// A scalar design, unchecked against any curve.
    Design,
    /// A defect certificate of the reference on this support, with the
    /// caller's digest of its source bytes.
    Certificates {
        support: PhysicalSupportId,
        digest: [u8; 32],
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CellInput {
    defect: CertificateRational,
    velocity: CertificateRational,
    derivative: CertificateRational,
}

/// Admitted tube operands bound to one problem. Built only by
/// [`TubeInputs::from_design`] or [`TubeInputs::from_certificates`]; boxed,
/// since the operands are large exact rationals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TubeInputs(Box<Admitted>);

#[derive(Debug, Clone, PartialEq, Eq)]
struct Admitted {
    problem: ProblemId,
    viscosity: CertificateRational,
    source: TubeSource,
    support: u32,
    width: CertificateRational,
    analytic_radius: CertificateRational,
    cells: Vec<CellInput>,
    parameters: TubeParameters,
    computed: ConversionConstants,
    /// `eta_0, eta_1`: the defect's own tails plus the forcing's.
    tails: [CertificateRational; 2],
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

fn integer(value: u32) -> CertificateRational {
    CertificateRational::integer(i64::from(value))
}

impl TubeInputs {
    /// A scalar replay of a design. Refusals as [`Self::from_certificates`],
    /// with the design's `N_v`, `K`, `h`, `sigma` and per-cell values in
    /// place of the certificate's (a per-cell count other than `K` is
    /// `TubeShape`); `eta` is the forcing's tails alone.
    pub fn from_design(
        problem: &TerminalProblem3,
        conversion: &ConversionConstants,
        design: &TubeDesign,
    ) -> Result<Self, CertificateRefusal> {
        if design.cells == 0 || design.cells > TUBE_CELL_CAP {
            return Err(CertificateRefusal::TubeShape);
        }
        let count = design.cells as usize;
        let defects = design.defects.expand(count)?;
        let velocity = design.velocity.expand(count)?;
        let derivative = design.derivative.expand(count)?;
        let zero = [CertificateRational::zero(), CertificateRational::zero()];
        admit(
            problem,
            conversion,
            Reference {
                source: TubeSource::Design,
                support: design.support,
                width: &design.width,
                analytic_radius: &design.analytic_radius,
                defects,
                velocity,
                derivative,
                tails: Some(zero),
            },
            &design.parameters,
        )
    }

    /// Binds the per-cell `eps_c`, `S_c = V_c`, `H_c = D_c` of a slice-5
    /// certificate and its `h`, `sigma = rho`, `N_v` and defect tails
    /// `eta_L` (added to the forcing's). Refusals in order: a certificate of
    /// another problem (`ProblemMismatch`); then, as for a design: a cell count
    /// outside `1..=TUBE_CELL_CAP` or a guard count other than `K`
    /// (`TubeShape`); a wide operand (`OperandWidth`); `h <= 0`
    /// (`NonPositiveWidth`); `sigma <= 0` (`NonPositiveAnalyticRadius`);
    /// `a <= 0` (`TubeDecay`); a negative operand (`NegativeOperand`);
    /// `delta_z`, `alpha` or `R_z` not positive (`TubeTarget`); a cascade
    /// with `N_v = 0`, `L_0 = 0`, `N <= N_v` or `N - N_v < L_0`
    /// (`TubeCascade`); a defect without a tail allowance at `L_0` or `N`
    /// (`TubeDefectTail`); constants of another problem, `sigma` or cutoff
    /// (`ProblemMismatch`, `AnalyticRadiusMismatch`, `TubeCascade`); a
    /// supplied constant below its upper (`TubeConversion`); a ball slope
    /// below `(e^(a b) - 1)/a` (`TubeBall`).
    pub fn from_certificates(
        problem: &TerminalProblem3,
        conversion: &ConversionConstants,
        defect: &BernsteinDefectCertificate,
        parameters: &TubeParameters,
    ) -> Result<Self, CertificateRefusal> {
        let reference = defect.reference();
        if reference.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        let cells = defect.cells();
        if cells.is_empty() || cells.len() > TUBE_CELL_CAP as usize {
            return Err(CertificateRefusal::TubeShape);
        }
        let tails = defect
            .tail_allowance(parameters.base_cutoff)
            .zip(defect.tail_allowance(parameters.child_cutoff))
            .map(|(base, child)| [base, child]);
        admit(
            problem,
            conversion,
            Reference {
                source: TubeSource::Certificates {
                    support: reference.support().clone(),
                    digest: *reference.digest(),
                },
                support: reference.support().radius(),
                width: reference.width(),
                analytic_radius: reference.analytic_radius(),
                defects: cells.iter().map(|c| c.accepted().clone()).collect(),
                velocity: reference
                    .cells()
                    .iter()
                    .map(|c| c.accepted().velocity.clone())
                    .collect(),
                derivative: reference
                    .cells()
                    .iter()
                    .map(|c| c.accepted().derivative.clone())
                    .collect(),
                tails,
            },
            parameters,
        )
    }

    pub fn problem(&self) -> &ProblemId {
        &self.0.problem
    }
    pub fn source(&self) -> &TubeSource {
        &self.0.source
    }
    /// `K`.
    pub fn cells(&self) -> usize {
        self.0.cells.len()
    }
    /// `(eps_c, S_c, H_c, R_c)` of `cell`.
    pub fn cell(&self, cell: usize) -> Option<[&CertificateRational; 4]> {
        let guard = self.0.parameters.guards.values().get(cell)?;
        let c = &self.0.cells[cell];
        Some([&c.defect, &c.velocity, &c.derivative, guard])
    }
    /// `N_v`, in 1/m.
    pub fn support(&self) -> u32 {
        self.0.support
    }
    /// `h`, in s.
    pub fn width(&self) -> &CertificateRational {
        &self.0.width
    }
    /// `sigma`, in m.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.0.analytic_radius
    }
    pub fn parameters(&self) -> &TubeParameters {
        &self.0.parameters
    }
    /// `eta_0, eta_1`, the total tail allowances.
    pub fn tails(&self) -> &[CertificateRational; 2] {
        &self.0.tails
    }
}

/// The per-cell reference side of [`admit`].
struct Reference<'a> {
    source: TubeSource,
    support: u32,
    width: &'a CertificateRational,
    analytic_radius: &'a CertificateRational,
    defects: Vec<CertificateRational>,
    velocity: Vec<CertificateRational>,
    derivative: Vec<CertificateRational>,
    /// The defect's tails at `L_0`, `N`; `None` when it has none.
    tails: Option<[CertificateRational; 2]>,
}

fn admit(
    problem: &TerminalProblem3,
    conversion: &ConversionConstants,
    reference: Reference<'_>,
    parameters: &TubeParameters,
) -> Result<TubeInputs, CertificateRefusal> {
    let count = reference.defects.len();
    if count == 0
        || count > TUBE_CELL_CAP as usize
        || reference.velocity.len() != count
        || reference.derivative.len() != count
        || parameters.guards.values().len() != count
    {
        return Err(CertificateRefusal::TubeShape);
    }
    let TubeParameters {
        rate,
        base_cutoff,
        child_cutoff,
        guards,
        conversion: supplied,
        initial,
        forcing,
        ball,
        handoff: h,
    } = parameters;
    let (base_cutoff, child_cutoff) = (*base_cutoff, *child_cutoff);
    let signed = [
        &initial.l2,
        &initial.tails[0],
        &initial.tails[1],
        &forcing.l2,
        &forcing.tails[0],
        &forcing.tails[1],
        &h.eps_z,
        &h.s_z,
        &h.e_res,
        &h.j,
        &h.j_tail,
        &supplied.base,
        &supplied.half,
        &supplied.band,
        &supplied.child,
    ];
    let optional = [h.d_z.as_ref(), ball.as_ref().map(|b| &b.slope)];
    let scalars = [
        reference.width,
        reference.analytic_radius,
        rate,
        &h.delta_z,
        &h.alpha,
        &h.r_z,
    ];
    let per_cell = reference
        .defects
        .iter()
        .chain(&reference.velocity)
        .chain(&reference.derivative)
        .chain(guards.values());
    for value in scalars
        .into_iter()
        .chain(signed)
        .chain(optional.into_iter().flatten())
        .chain(per_cell.clone())
    {
        admitted(value)?;
    }
    if !positive(reference.width) {
        return Err(CertificateRefusal::NonPositiveWidth);
    }
    if !positive(reference.analytic_radius) {
        return Err(CertificateRefusal::NonPositiveAnalyticRadius);
    }
    if !positive(rate) {
        return Err(CertificateRefusal::TubeDecay);
    }
    if signed
        .into_iter()
        .chain(optional.into_iter().flatten())
        .chain(per_cell)
        .any(CertificateRational::is_negative)
    {
        return Err(CertificateRefusal::NegativeOperand);
    }
    if !positive(&h.delta_z) || !positive(&h.alpha) || !positive(&h.r_z) {
        return Err(CertificateRefusal::TubeTarget);
    }
    let support = reference.support;
    if support == 0
        || base_cutoff == 0
        || child_cutoff <= support
        || child_cutoff - support < base_cutoff
    {
        return Err(CertificateRefusal::TubeCascade);
    }
    let defect_tails = reference.tails.ok_or(CertificateRefusal::TubeDefectTail)?;
    if conversion.problem() != problem.id() {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    if conversion.analytic_radius() != reference.analytic_radius {
        return Err(CertificateRefusal::AnalyticRadiusMismatch);
    }
    if conversion.base_cutoff() != base_cutoff || conversion.child_cutoff() != child_cutoff {
        return Err(CertificateRefusal::TubeCascade);
    }
    for which in ConversionConstant::ALL {
        if !at_most(conversion.upper(which), supplied.value(which))? {
            return Err(CertificateRefusal::TubeConversion { which });
        }
    }
    if let Some(ball) = ball {
        // `(e^(a b) - 1)/a <= slope` as `E_up - 1 <= a slope`.
        let horizon = integer(count as u32).multiply(reference.width)?;
        let exponent = Enclosure::from_rational(&rate.multiply(&horizon)?)?;
        let growth = Exponential::new()?.grow(exponent)?.upper().to_rational()?;
        let reach = growth.subtract(&CertificateRational::integer(1))?;
        if !at_most(&reach, &rate.multiply(&ball.slope)?)? {
            return Err(CertificateRefusal::TubeBall);
        }
    }
    let tails = [
        defect_tails[0].add(&forcing.tails[0])?,
        defect_tails[1].add(&forcing.tails[1])?,
    ];
    let cells = reference
        .defects
        .into_iter()
        .zip(reference.velocity)
        .zip(reference.derivative)
        .map(|((defect, velocity), derivative)| CellInput {
            defect,
            velocity,
            derivative,
        })
        .collect();
    Ok(TubeInputs(Box::new(Admitted {
        problem: problem.id().clone(),
        viscosity: CertificateRational::exact(problem.viscosity()),
        source: reference.source,
        support,
        width: reference.width.clone(),
        analytic_radius: reference.analytic_radius.clone(),
        cells,
        parameters: parameters.clone(),
        computed: conversion.clone(),
        tails,
    })))
}

#[cfg(test)]
mod tests;

//! The terminal observation bridge (F3) from a continuation radius to a
//! traction ball.
//!
//! For the reference `v`, the solution `u`, a unit normal and a surface of
//! physical area `area`, the observation bounds enclose
//! the traction difference by
//!
//! ```text
//! B = area (c_nu + P V_0T + gamma_q r_m) r_m,   c_nu >= nu/(e rho),   V_0T >= A_0(v(T)),
//! ```
//!
//! where `r_m` is the chain's terminal radius in the analytic norm of the
//! chain's radius `rho`, `c_nu` is the viscous trace constant and
//! [`BridgeMultipliers`] supplies the pressure multiplier `P` and the
//! quadratic factor `gamma_q`: `(2, 1)` generically, `(8/5, beta^2)` under the
//! angular theorem and `(2 beta, beta^2)` under the lattice gap alone, for
//! either [`FieldClass`]. For [`FieldClass::Real`], `(1, 1/2)` follows from the
//! real bound `A0(P(a, b)) <= (1/2) A0(a) A0(b)` and `(beta, beta^2/2)`
//! with the gap. The constructor checks `c_nu e_lo rho >= nu` for a rational
//! `0 < e_lo <= e`, so `c_nu >= nu/(e_lo rho) >= nu/(e rho)`. `e_lo` is
//! admitted only up to the pinned `27182818283/10000000000`, Mathlib's
//! `Real.exp_one_gt_d9`.
//!
//! `B` is exact. [`ObservationBridge::admitted_radius`] is `B` itself when it
//! fits `OPERAND_BITS`, else the least dyadic at or above `B` with
//! denominator `2^k`, `k = min(255, 254 - bits(B_num) + bits(B_den))` clamped
//! at zero: its numerator stays below `2^256`, so a [`super::TruthEnclosure`]
//! can always consume it unless `ceil(B) >= 2^256`. Rounding is upward, so the ball
//! only grows. Its evidence is the meet of the chain's, which already meets
//! its convection factors, and the multipliers', both
//! [`SupplierEvidence::Conditional`]. The Lean lane authors the pressure
//! bounds (`Pressure.lean`, constants 1 and `1/2`), the gap rows
//! (`Lattice.lean`), the generic Fourier traction bound (`Trace.bridge`) and the
//! unit-factor continuation from original rows (`Reference/Supplier.lean`).
//! The angular theorem `8/5` remains open. `Admitted` requires linkage from
//! the Rust record to the Lean premises, including the concrete patch and
//! reference pressure and the supplied upper bound `V_0T` on `A_0(v(T))`.
//!
//! Width. Every operand is below `2^256`; the area has at most 318-bit
//! numerator and denominator, so `B` stays below 1900 bits, comparison with
//! an admitted tolerance below 2200, and the rounding shift below 2200.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::continuation::{ContinuationChain, euler_bound, pinned_euler_lower};
use super::identity::ProblemId;
use super::identity::SupportId;
use super::pressure::{LatticeGapCertificate, PressureMultiplierCertificate};
use super::problem::{FieldClass, GaugeRule, TerminalProblem3};
use super::support;
use super::surface::SharpSurface3;
use super::verdict::{SupplierEvidence, TractionTolerance, admitted};
use crate::cartesian::ExactRational3;
use std::cmp::Ordering;

mod row;

pub use row::{ROW_WORK, RowBridge, RowPlan, RowSupCertificate};
pub(super) use row::{fixed as fixed_q48, phase_of};

/// The pressure multiplier `P` and quadratic factor `gamma_q` of the bridge,
/// with their evidence, when they rest on a lattice, its support id and
/// the analytic radius `rho` they were checked at, and, when they rest on
/// the [`FieldClass::Real`] premise, the problem that declares it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BridgeMultipliers {
    pressure: CertificateRational,
    quadratic: CertificateRational,
    evidence: SupplierEvidence,
    support: Option<(SupportId, CertificateRational)>,
    real: Option<ProblemId>,
}

/// Refuses a problem whose field class is not `Real` (`FieldClassMismatch`).
fn real(problem: &TerminalProblem3) -> Result<ProblemId, CertificateRefusal> {
    match problem.field_class() {
        FieldClass::Real => Ok(problem.id().clone()),
        FieldClass::Complex => Err(CertificateRefusal::FieldClassMismatch),
    }
}

fn half() -> CertificateRational {
    CertificateRational::new(1, 2).unwrap_or_else(|_| unreachable!("2 is positive"))
}

impl BridgeMultipliers {
    /// `P = 2`, `gamma_q = 1`: the report's (P7), for any support and either
    /// field class.
    pub fn generic() -> Self {
        Self {
            pressure: CertificateRational::integer(2),
            quadratic: CertificateRational::integer(1),
            evidence: SupplierEvidence::Conditional,
            support: None,
            real: None,
        }
    }

    /// The real-field bounds `P = 1`, `gamma_q = 1/2` apply to any support
    /// and bind to `problem`. Refuses a `Complex` problem
    /// (`FieldClassMismatch`).
    pub fn real_unweighted(problem: &TerminalProblem3) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            pressure: CertificateRational::integer(1),
            quadratic: half(),
            evidence: SupplierEvidence::Conditional,
            support: None,
            real: Some(real(problem)?),
        })
    }

    /// `P = beta`, `gamma_q = beta^2/2`: the real bound with the lattice gap,
    /// bound to `problem` and the certificate's support. Refusals in order: a
    /// `Complex` problem (`FieldClassMismatch`), a certificate whose support
    /// is not this problem's descriptor at its order (`SupportMismatch`).
    pub fn real_gap(
        certificate: &LatticeGapCertificate,
        problem: &TerminalProblem3,
    ) -> Result<Self, CertificateRefusal> {
        let id = real(problem)?;
        let order = certificate.support().order();
        let (.., expected) = support::descriptor(problem, order)?;
        if *certificate.support() != expected {
            return Err(CertificateRefusal::SupportMismatch);
        }
        let beta = certificate.gap_factor();
        let mut out = Self::bound(certificate, beta.clone(), certificate.evidence())?;
        out.quadratic = out.quadratic.multiply(&half())?;
        out.real = Some(id);
        Ok(out)
    }

    /// `P = 8/5`, `gamma_q = beta^2`, bound to the certificate's support;
    /// either field class.
    pub fn from_angular(
        certificate: &PressureMultiplierCertificate,
    ) -> Result<Self, CertificateRefusal> {
        let gap = certificate.lattice_gap();
        let evidence = certificate.evidence().meet(gap.evidence());
        Self::bound(gap, certificate.multiplier(), evidence)
    }

    /// `P = 2 beta`, `gamma_q = beta^2`: lattice invariance without the
    /// angular bound, bound to the certificate's support; either field class.
    pub fn gap(certificate: &LatticeGapCertificate) -> Result<Self, CertificateRefusal> {
        let beta = certificate.gap_factor();
        Self::bound(certificate, beta.add(beta)?, certificate.evidence())
    }

    fn bound(
        certificate: &LatticeGapCertificate,
        pressure: CertificateRational,
        evidence: SupplierEvidence,
    ) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            pressure,
            quadratic: certificate.gap_factor().square()?,
            evidence,
            support: Some((
                certificate.support().clone(),
                certificate.analytic_radius().clone(),
            )),
            real: None,
        })
    }

    /// `P`.
    pub fn pressure(&self) -> &CertificateRational {
        &self.pressure
    }
    /// `gamma_q`.
    pub fn quadratic(&self) -> &CertificateRational {
        &self.quadratic
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    pub fn support(&self) -> Option<&SupportId> {
        self.support.as_ref().map(|(id, _)| id)
    }
    /// The `rho` of the certificate, which the chain must share.
    pub fn analytic_radius(&self) -> Option<&CertificateRational> {
        self.support.as_ref().map(|(_, rho)| rho)
    }
    /// The problem whose `FieldClass::Real` premise the multipliers consume.
    pub fn real_premise(&self) -> Option<&ProblemId> {
        self.real.as_ref()
    }
}

/// A checked traction ball `B` for one surface at the terminal time.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationBridge {
    problem: ProblemId,
    time: ExactRational3,
    representative: GaugeRule,
    surface: SharpSurface3,
    reference_order: u32,
    chain_evidence: SupplierEvidence,
    multipliers: BridgeMultipliers,
    terminal_radius: CertificateRational,
    reference_norm: CertificateRational,
    viscous_constant: CertificateRational,
    euler_lower: CertificateRational,
    analytic_radius: CertificateRational,
    radius: CertificateRational,
    admitted_radius: CertificateRational,
}

/// `B` if admitted, else the least multiple of `2^-k` above it (module docs).
pub(super) fn round_outward(
    radius: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    if admitted(radius).is_ok() {
        return Ok(radius.clone());
    }
    let (numerator, denominator) = radius.bit_sizes();
    // `B < 2^(numerator - denominator + 1)`, so `B 2^k < 2^255`.
    let shift = (254 + denominator).saturating_sub(numerator).min(255);
    let rounded = radius.dyadic_ceiling(shift)?;
    admitted(&rounded)?;
    Ok(rounded)
}

impl ObservationBridge {
    /// `27182818283/10000000000 < e`, Mathlib's `Real.exp_one_gt_d9`.
    pub fn pinned_euler_lower() -> CertificateRational {
        pinned_euler_lower()
    }

    /// `rho` is the chain's. Refusals in order: a surface or chain of another
    /// problem, real multipliers bound to another problem (`ProblemMismatch`),
    /// multipliers bound to a support whose descriptor differs from
    /// this problem's at the chain's reference order (`SupportMismatch`, also
    /// for a certificate of another order) or checked at another `rho`
    /// (`AnalyticRadiusMismatch`), operand widths, a negative `V_0T`,
    /// `c_nu` or multiplier, `e_lo` outside `(0, 27182818283/10^10]`
    /// (`EulerBound`), `c_nu e_lo rho < nu`,
    /// and `ceil(B) >= 2^256`.
    pub fn new(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        chain: &ContinuationChain,
        multipliers: BridgeMultipliers,
        reference_norm: CertificateRational,
        viscous_constant: CertificateRational,
        euler_lower: CertificateRational,
    ) -> Result<Self, CertificateRefusal> {
        if surface.problem() != problem.id() || chain.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if multipliers
            .real
            .as_ref()
            .is_some_and(|id| id != problem.id())
        {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if let Some((id, rho)) = &multipliers.support {
            // The order is the chain's reference, never the certificate's own.
            let order = chain.reference_order();
            let (.., expected) = support::descriptor(problem, order)?;
            if id.order() != order || *id != expected {
                return Err(CertificateRefusal::SupportMismatch);
            }
            if rho != chain.analytic_radius() {
                return Err(CertificateRefusal::AnalyticRadiusMismatch);
            }
        }
        let (pressure, quadratic) = (&multipliers.pressure, &multipliers.quadratic);
        for value in [
            &reference_norm,
            &viscous_constant,
            &euler_lower,
            pressure,
            quadratic,
        ] {
            admitted(value)?;
        }
        if [&reference_norm, &viscous_constant, pressure, quadratic]
            .iter()
            .any(|v| v.is_negative())
        {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let analytic_radius = chain.analytic_radius().clone();
        euler_bound(&euler_lower)?;
        let nu = CertificateRational::exact(problem.viscosity());
        let scaled = viscous_constant
            .multiply(&euler_lower)?
            .multiply(&analytic_radius)?;
        if scaled.compare(&nu)? == Ordering::Less {
            return Err(CertificateRefusal::ObservationConstant);
        }
        let terminal_radius = chain.terminal_radius().clone();
        let reach = viscous_constant
            .add(&pressure.multiply(&reference_norm)?)?
            .add(&quadratic.multiply(&terminal_radius)?)?;
        let radius = surface
            .area()
            .multiply(&reach)?
            .multiply(&terminal_radius)?;
        let admitted_radius = round_outward(&radius)?;
        Ok(Self {
            problem: problem.id().clone(),
            time: problem.time(),
            representative: problem.gauge(),
            surface: surface.clone(),
            reference_order: chain.reference_order(),
            chain_evidence: chain.evidence(),
            multipliers,
            terminal_radius,
            reference_norm,
            viscous_constant,
            euler_lower,
            analytic_radius,
            radius,
            admitted_radius,
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub(super) fn time(&self) -> ExactRational3 {
        self.time
    }
    pub(super) fn representative(&self) -> GaugeRule {
        self.representative
    }
    pub fn surface(&self) -> &SharpSurface3 {
        &self.surface
    }
    /// The chain's reference support order.
    pub fn reference_order(&self) -> u32 {
        self.reference_order
    }
    pub fn multipliers(&self) -> &BridgeMultipliers {
        &self.multipliers
    }
    /// `r_m`.
    pub fn terminal_radius(&self) -> &CertificateRational {
        &self.terminal_radius
    }
    /// `V_0T`.
    pub fn reference_norm(&self) -> &CertificateRational {
        &self.reference_norm
    }
    /// `c_nu`, the viscous trace constant, in m/s.
    pub fn viscous_constant(&self) -> &CertificateRational {
        &self.viscous_constant
    }
    /// `e_lo`.
    pub fn euler_lower(&self) -> &CertificateRational {
        &self.euler_lower
    }
    /// `rho`, in m, read from the chain.
    pub fn analytic_radius(&self) -> &CertificateRational {
        &self.analytic_radius
    }
    /// `B`, in m^4/s^2, exact; possibly wider than `OPERAND_BITS`.
    pub fn radius(&self) -> &CertificateRational {
        &self.radius
    }
    /// `B` rounded upward to an admitted operand: the ball of
    /// [`super::TruthEnclosure::from_bridge`].
    pub fn admitted_radius(&self) -> &CertificateRational {
        &self.admitted_radius
    }
    /// The meet of the chain's and the multipliers' evidence: `Conditional`
    /// until the analytic lemmas are authored and bound.
    pub fn evidence(&self) -> SupplierEvidence {
        self.chain_evidence.meet(self.multipliers.evidence)
    }

    /// Whether `B <= tau`.
    pub fn meets(&self, tolerance: &TractionTolerance) -> bool {
        // Both sides are below 2200 bits, far inside the register width.
        self.radius
            .compare(tolerance.value())
            .unwrap_or_else(|_| unreachable!("admitted bridge operands compare"))
            != Ordering::Greater
    }
}

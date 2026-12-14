//! The terminal chain: reference, defect, centre and tube, bound by identity.
//!
//! [`check_terminal_chain`] turns every supplied premise of the handoff into
//! a checked fact. From a [`CentreCertificate`] it takes `eps_z`, `S_z` and
//! `alpha` (the accepted bounds of the centre and the level of its bound
//! [`CoercivityCertificate`](super::CoercivityCertificate)) and
//! `E_res(N) = 0`; from an [`EndpointMismatch`] of the reference against the
//! centre, `j` and `j_tail = 0`. What is left is design: `delta_z`, `R_z`, an
//! optional recorded `d_z`, and the tube's `a`, `L_0`, `N`, guards,
//! conversion constants, data and forcing ([`ChainDesign`]). The defect is
//! certified here from the reference itself ([`check_bernstein_defect`]), so
//! it cannot belong to another curve; the tube is then admitted from it
//! ([`TubeInputs::from_certificates`]) and checked ([`check_tube`]).
//!
//! Coercivity along the reference. The tube's `L^2` rate `a` needs
//! `Q_(v(t))(w) >= a ||w||_2^2` along the whole reference (Theorem M′'s M1 to
//! M4); a [`ReferenceDecayCertificate`] of the same reference digest at
//! exactly the design's `a` supplies it, so no premise is left open.
//!
//! Evidence. Theorems M′ and G are mathematics, not authored here, and every
//! bound certificate is itself conditional, so a [`TerminalChainCertificate`]
//! is [`SupplierEvidence::Conditional`].
//! Theorem G needs real data, so the problem must be [`FieldClass::Real`].

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::bernstein::{BernsteinReference, check_bernstein_defect};
use super::centre::{CentreCertificate, EndpointMismatch};
use super::energy::ReferenceDecayCertificate;
use super::identity::{PhysicalSupportId, ProblemId};
use super::problem::{FieldClass, TerminalProblem3};
use super::tube::{
    ConversionConstants, DataBall, ForcingShift, GuardProfile, HandoffTarget, InitialError,
    SuppliedConversion, TubeCertificate, TubeGate, TubeInputs, TubeParameters, check_tube,
};
use super::verdict::SupplierEvidence;

/// The design choices of the handoff; every other operand is derived.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandoffDesign {
    /// `delta_z > 0`, the `L^2` radius of the centre's trap.
    pub delta_z: CertificateRational,
    /// `R_z > 0`, Theorem G's radius.
    pub r_z: CertificateRational,
    /// `d_z` as recorded; `None` takes the computed `Y(b) + j_tail`.
    pub d_z: Option<CertificateRational>,
}

/// [`TubeParameters`] without the premises the chain derives.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChainDesign {
    /// `a > 0`, the `L^2` rate, held along the reference by the
    /// [`ReferenceDecayCertificate`].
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
    pub handoff: HandoffDesign,
}

/// A reference, its defect, a centre and the tube between them, every gate
/// held. Sealed: built only by [`check_terminal_chain`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalChainCertificate {
    problem: ProblemId,
    support: PhysicalSupportId,
    digest: [u8; 32],
    horizon: CertificateRational,
    centre: CentreCertificate,
    decay: ReferenceDecayCertificate,
    endpoint: EndpointMismatch,
    handoff: HandoffTarget,
    rate: CertificateRational,
    tube: TubeCertificate,
}

impl TerminalChainCertificate {
    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    /// The reference's physical support `q <= N_v`.
    pub fn support(&self) -> &PhysicalSupportId {
        &self.support
    }
    /// The reference's pinned digest.
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
    /// `b`, in s.
    pub fn horizon(&self) -> &CertificateRational {
        &self.horizon
    }
    /// The centre, its bounds and its coercivity certificate.
    pub fn centre(&self) -> &CentreCertificate {
        &self.centre
    }
    /// The coercivity of the form at rate `a` on every cell of the reference.
    pub fn decay(&self) -> &ReferenceDecayCertificate {
        &self.decay
    }
    pub fn endpoint(&self) -> &EndpointMismatch {
        &self.endpoint
    }
    /// The derived handoff the tube checked.
    pub fn handoff(&self) -> &HandoffTarget {
        &self.handoff
    }
    pub fn tube(&self) -> &TubeCertificate {
        &self.tube
    }
    /// `alpha delta_z - eps_z - gamma`.
    pub fn residual_slack(&self) -> &CertificateRational {
        self.tube.residual_slack()
    }
    /// `delta_z - j - upper(D(b))`.
    pub fn entry_slack(&self) -> &CertificateRational {
        self.tube.entry_slack()
    }
    /// The least guard slack, on [`TubeCertificate::tightest`].
    pub fn guard_slack(&self) -> &CertificateRational {
        self.tube
            .guard_slack(self.tube.tightest())
            .unwrap_or_else(|| unreachable!("a tube has a cell"))
    }
    /// `R_z - J (2 S_z R_z + R_z^2) - x_z - d_z - E_z`.
    pub fn trap_slack(&self) -> &CertificateRational {
        self.tube.trap_slack()
    }
    pub fn binding(&self) -> TubeGate {
        self.tube.binding()
    }
    /// `a`, the tube's `L^2` rate.
    pub fn rate(&self) -> &CertificateRational {
        &self.rate
    }
    /// `Conditional`: Theorems M′ and G are not authored and every bound
    /// certificate is conditional.
    pub fn evidence(&self) -> SupplierEvidence {
        SupplierEvidence::Conditional
    }
}

/// Certifies the reference's defect against the supplied per-cell `eps`,
/// binds every component, derives the handoff and checks the tube.
/// Refusals in order: a problem not of the real field class
/// (`FieldClassMismatch`); a reference or centre of another problem
/// (`ProblemMismatch`); a decay certificate of another problem
/// (`ProblemMismatch`) or of another reference digest or rate than the
/// design's `a` (`DecayMismatch`); the refusals of
/// [`check_bernstein_defect`]; a centre
/// at another `sigma`
/// (`AnalyticRadiusMismatch`); no residual tail at `N`, `2 N_z > N`
/// (`CentreTail`); no endpoint tail at `N`, `max(N_v, N_z) > N`
/// (`EndpointTail`); then the refusals of [`EndpointMismatch::new`],
/// [`TubeInputs::from_certificates`] and [`check_tube`].
pub fn check_terminal_chain(
    problem: &TerminalProblem3,
    reference: &BernsteinReference,
    defects: &[CertificateRational],
    decay: &ReferenceDecayCertificate,
    centre: &CentreCertificate,
    constants: &ConversionConstants,
    design: &ChainDesign,
) -> Result<TerminalChainCertificate, CertificateRefusal> {
    if problem.field_class() != FieldClass::Real {
        return Err(CertificateRefusal::FieldClassMismatch);
    }
    let id = problem.id();
    if reference.problem() != id || centre.problem() != id || decay.problem() != id {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    if decay.digest() != reference.digest()
        || decay.rate().compare(&design.rate)? != std::cmp::Ordering::Equal
    {
        return Err(CertificateRefusal::DecayMismatch);
    }
    let defect = check_bernstein_defect(reference, defects)?;
    if centre.centre().analytic_radius() != reference.analytic_radius() {
        return Err(CertificateRefusal::AnalyticRadiusMismatch);
    }
    let cutoff = design.child_cutoff;
    let e_res = centre
        .residual_tail(cutoff)
        .ok_or(CertificateRefusal::CentreTail)?;
    let endpoint = EndpointMismatch::new(reference, centre.centre())?;
    let j_tail = endpoint
        .tail(cutoff)
        .ok_or(CertificateRefusal::EndpointTail)?;
    let handoff = HandoffTarget {
        delta_z: design.handoff.delta_z.clone(),
        eps_z: centre.residual().clone(),
        alpha: centre.level().clone(),
        s_z: centre.mass().clone(),
        r_z: design.handoff.r_z.clone(),
        e_res,
        j: endpoint.upper().clone(),
        j_tail,
        d_z: design.handoff.d_z.clone(),
    };
    let parameters = TubeParameters {
        rate: design.rate.clone(),
        base_cutoff: design.base_cutoff,
        child_cutoff: cutoff,
        guards: design.guards.clone(),
        conversion: design.conversion.clone(),
        initial: design.initial.clone(),
        forcing: design.forcing.clone(),
        ball: design.ball.clone(),
        handoff: handoff.clone(),
    };
    let inputs = TubeInputs::from_certificates(problem, constants, &defect, &parameters)?;
    let tube = check_tube(&inputs)?;
    let certified = defect.reference();
    Ok(TerminalChainCertificate {
        problem: id.clone(),
        support: certified.support().clone(),
        digest: *certified.digest(),
        horizon: certified.horizon().clone(),
        centre: centre.clone(),
        decay: decay.clone(),
        endpoint,
        handoff,
        rate: design.rate.clone(),
        tube,
    })
}

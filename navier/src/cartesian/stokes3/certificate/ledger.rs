//! Typed record for comparing validation costs.
//!
//! `D(c) = (C_total(c), max_a B_a(c)/area_a)`. A [`DiscriminatorEntry`] is
//! one component: one candidate's complete ball `B_a` on one signed surface,
//! the quantity it certifies, the reference support order, its evidence and,
//! when measured, its cost. A [`DiscriminatorSummary`] joins the X, Y and Z
//! components into `D(c)`.
//!
//! Entries copy their source's evidence, so an entry is never more
//! authoritative than its source. A truth ball comes from an
//! [`ObservationBridge`] or a [`TruthEnclosure`] and carries the reference
//! support order. Words come only from a judged [`TerminalVerdict`], with
//! the complete error upper `D_hi + B`, or a [`CentreVerdict`], with its
//! bound; their error is reference free, so they carry no order. Dominance is the predeclared partial
//! order: a strictly smaller ball at no greater cost, or an equal ball at
//! strictly lower cost. Cost is the pair (seconds, credits) on one declared
//! machine, ordered componentwise; costs on different machines do not
//! compare. An entry without a measured cost is [`Dominance::Incomparable`]
//! to every entry, itself included: an evaluated ball without a measured
//! cost cannot claim dominance. Evidence is carried, not ordered. Comparing
//! entries of different problems, axes, surfaces, quantities or reference
//! orders is refused: a ball for other words or another reference is a
//! different quantity, not a worse one.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use super::decimal::ExactDecimal;
use super::identity::{ProblemId, SurfaceId};
use super::observation::ObservationBridge;
use super::observation::round_outward;
use super::surface::SharpSurface3;
use super::verdict::{CentreVerdict, SupplierEvidence, TerminalVerdict, TruthEnclosure, admitted};
use crate::cartesian::Axis3;
use std::cmp::Ordering;

/// The validation framework that produced a ball.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameworkLabel {
    /// The supplied continuation route with the generic bridge.
    Incumbent,
    /// The incumbent route with the shared angular bridge (P4).
    SharedAngular,
    /// Newton-Kantorovich validation.
    Newton,
    /// Dissipative stepping.
    Stepping,
    /// A Sobolev residual.
    Sobolev,
    /// Transfer from a certified base candidate.
    Transfer,
}

/// What the ball certifies. A transfer entry names its words.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertifiedQuantity {
    /// A ball about the exact traction.
    TruthBall,
    /// A ball about these returned binary64 words.
    Words([u64; 3]),
}

/// Measured wall time and credits on one declared machine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MeasuredCost {
    machine: String,
    seconds: CertificateRational,
    credits: u64,
}

impl MeasuredCost {
    /// Refuses a blank machine and negative or over-wide seconds.
    pub fn new(
        machine: impl Into<String>,
        seconds: ExactDecimal,
        credits: u64,
    ) -> Result<Self, CertificateRefusal> {
        let machine = machine.into();
        if machine.trim().is_empty() {
            return Err(CertificateRefusal::UndeclaredMachine);
        }
        let seconds = seconds.into_rational();
        if seconds.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
        admitted(&seconds)?;
        Ok(Self {
            machine,
            seconds,
            credits,
        })
    }

    pub fn machine(&self) -> &str {
        &self.machine
    }
    pub fn seconds(&self) -> &CertificateRational {
        &self.seconds
    }
    pub fn credits(&self) -> u64 {
        self.credits
    }

    /// Componentwise order; `None` across machines or when incomparable.
    fn order(&self, other: &Self) -> Option<Ordering> {
        if self.machine != other.machine {
            return None;
        }
        let seconds = self.seconds.compare(&other.seconds).ok()?;
        match (seconds, self.credits.cmp(&other.credits)) {
            (a, b) if a == b => Some(a),
            (Ordering::Equal, b) => Some(b),
            (a, Ordering::Equal) => Some(a),
            _ => None,
        }
    }
}

/// How one entry stands against another.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Dominance {
    Dominates,
    DominatedBy,
    Incomparable,
    /// Equal ball at equal cost on the same machine.
    Equivalent,
}

/// The declared order on (ball, cost).
fn dominance(
    ball: Ordering,
    mine: Option<&MeasuredCost>,
    theirs: Option<&MeasuredCost>,
) -> Dominance {
    let Some(cost) = mine.zip(theirs).and_then(|(a, b)| a.order(b)) else {
        return Dominance::Incomparable;
    };
    match (ball, cost) {
        (Ordering::Equal, Ordering::Equal) => Dominance::Equivalent,
        (Ordering::Less, Ordering::Less | Ordering::Equal) | (Ordering::Equal, Ordering::Less) => {
            Dominance::Dominates
        }
        (Ordering::Greater, Ordering::Greater | Ordering::Equal)
        | (Ordering::Equal, Ordering::Greater) => Dominance::DominatedBy,
        _ => Dominance::Incomparable,
    }
}

/// Fractional bits of the square-root upper bound on `D_hi`.
const SQRT_BITS: u32 = 64;

fn truth(quantity: CertifiedQuantity) -> Result<(), CertificateRefusal> {
    match quantity {
        CertifiedQuantity::TruthBall => Ok(()),
        CertifiedQuantity::Words(_) => Err(CertificateRefusal::QuantityKind),
    }
}

/// `Words` of a verdict on `surface`, refusing another surface or a
/// nonfinite word.
fn judged(
    judged: &SurfaceId,
    surface: &SharpSurface3,
    words: [u64; 3],
) -> Result<CertifiedQuantity, CertificateRefusal> {
    if judged != surface.id() {
        return Err(CertificateRefusal::SurfaceMismatch);
    }
    for (word, component) in words.into_iter().zip([Axis3::X, Axis3::Y, Axis3::Z]) {
        if CertificateRational::from_binary64(word).is_none() {
            return Err(CertificateRefusal::NonfiniteWord { component });
        }
    }
    Ok(CertifiedQuantity::Words(words))
}

/// One per-axis component of the discriminator ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscriminatorEntry {
    problem: ProblemId,
    surface: SurfaceId,
    axis: Axis3,
    area: CertificateRational,
    framework: FrameworkLabel,
    quantity: CertifiedQuantity,
    reference_order: Option<u32>,
    note: String,
    ball: CertificateRational,
    evidence: SupplierEvidence,
    cost: Option<MeasuredCost>,
}

impl DiscriminatorEntry {
    /// Private: the public constructors copy their source's evidence.
    fn new(
        surface: &SharpSurface3,
        framework: FrameworkLabel,
        quantity: CertifiedQuantity,
        reference_order: Option<u32>,
        ball: CertificateRational,
        evidence: SupplierEvidence,
        cost: Option<MeasuredCost>,
    ) -> Result<Self, CertificateRefusal> {
        if reference_order == Some(0) {
            return Err(CertificateRefusal::ReferenceOrder);
        }
        if ball.is_negative() {
            return Err(CertificateRefusal::NegativeRadius);
        }
        admitted(&ball)?;
        Ok(Self {
            problem: surface.problem().clone(),
            surface: surface.id().clone(),
            axis: surface.axis(),
            area: surface.area().clone(),
            framework,
            quantity,
            reference_order,
            note: String::new(),
            ball,
            evidence,
            cost,
        })
    }

    /// The bridge's admitted ball, evidence and chain reference order.
    /// Refuses `Words` (`QuantityKind`).
    pub fn from_bridge(
        bridge: &ObservationBridge,
        framework: FrameworkLabel,
        quantity: CertifiedQuantity,
        cost: Option<MeasuredCost>,
    ) -> Result<Self, CertificateRefusal> {
        truth(quantity)?;
        let ball = bridge.admitted_radius().clone();
        let order = Some(bridge.reference_order());
        Self::new(
            bridge.surface(),
            framework,
            quantity,
            order,
            ball,
            bridge.evidence(),
            cost,
        )
    }

    /// The enclosure's ball and evidence; the enclosure carries no reference,
    /// so its support order is declared. Refuses `Words` (`QuantityKind`).
    pub fn from_enclosure(
        enclosure: &TruthEnclosure,
        reference_order: u32,
        framework: FrameworkLabel,
        quantity: CertifiedQuantity,
        cost: Option<MeasuredCost>,
    ) -> Result<Self, CertificateRefusal> {
        truth(quantity)?;
        let ball = enclosure.radius().clone();
        let (surface, evidence) = (enclosure.surface(), enclosure.evidence());
        Self::new(
            surface,
            framework,
            quantity,
            Some(reference_order),
            ball,
            evidence,
            cost,
        )
    }

    /// The judged words with ball `sqrt_upper(D_hi^2) + B`, at or above
    /// `||c - N||`, rounded outward to an admitted operand. Refuses a
    /// surface other than the verdict's and nonfinite words.
    pub fn from_verdict(
        verdict: &TerminalVerdict,
        surface: &SharpSurface3,
        framework: FrameworkLabel,
        cost: Option<MeasuredCost>,
    ) -> Result<Self, CertificateRefusal> {
        let words = judged(verdict.surface(), surface, verdict.words())?;
        let far = verdict.upper_squared().sqrt_upper(SQRT_BITS)?;
        let ball = round_outward(&far.add(verdict.radius())?)?;
        Self::new(
            surface,
            framework,
            words,
            None,
            ball,
            verdict.evidence(),
            cost,
        )
    }

    /// The bounded centre words with the centre bound as ball.
    pub fn from_centre_verdict(
        verdict: &CentreVerdict,
        surface: &SharpSurface3,
        framework: FrameworkLabel,
        cost: Option<MeasuredCost>,
    ) -> Result<Self, CertificateRefusal> {
        let words = judged(verdict.surface(), surface, verdict.centre())?;
        let ball = verdict.bound().clone();
        Self::new(
            surface,
            framework,
            words,
            None,
            ball,
            verdict.evidence(),
            cost,
        )
    }

    /// The same entry with a free-form note, such as a configuration name.
    pub fn with_note(self, note: impl Into<String>) -> Self {
        Self {
            note: note.into(),
            ..self
        }
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn surface(&self) -> &SurfaceId {
        &self.surface
    }
    pub fn axis(&self) -> Axis3 {
        self.axis
    }
    pub fn framework(&self) -> FrameworkLabel {
        self.framework
    }
    pub fn quantity(&self) -> CertifiedQuantity {
        self.quantity
    }
    /// The reference support order of a truth ball; `None` for words.
    pub fn reference_order(&self) -> Option<u32> {
        self.reference_order
    }
    pub fn note(&self) -> &str {
        &self.note
    }
    /// `B_a`, in m^4/s^2.
    pub fn ball(&self) -> &CertificateRational {
        &self.ball
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    pub fn cost(&self) -> Option<&MeasuredCost> {
        self.cost.as_ref()
    }

    fn same_target(&self, other: &Self) -> Result<(), CertificateRefusal> {
        if self.problem != other.problem {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if self.axis != other.axis {
            return Err(CertificateRefusal::AxisMismatch);
        }
        if self.surface != other.surface {
            return Err(CertificateRefusal::SurfaceMismatch);
        }
        if self.quantity != other.quantity || self.reference_order != other.reference_order {
            return Err(CertificateRefusal::QuantityMismatch);
        }
        Ok(())
    }

    /// The discriminator order of `self` against `other` (module docs).
    pub fn dominance(&self, other: &Self) -> Result<Dominance, CertificateRefusal> {
        self.same_target(other)?;
        let ball = self.ball.compare(&other.ball)?;
        Ok(dominance(ball, self.cost(), other.cost()))
    }
}

/// `D(c)`: the X, Y, Z components of one candidate at one cost, with the
/// largest ball per unit area. Surfaces and quantities are kept per axis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscriminatorSummary {
    problem: ProblemId,
    surfaces: [SurfaceId; 3],
    quantities: [CertifiedQuantity; 3],
    reference_order: Option<u32>,
    normalized: CertificateRational,
    evidence: SupplierEvidence,
    cost: Option<MeasuredCost>,
}

impl DiscriminatorSummary {
    /// Refuses components out of X, Y, Z order (`AxisMismatch`) and
    /// components differing in problem, framework, quantity kind, reference
    /// or cost (`SummaryMismatch`). Evidence is the meet of the three.
    pub fn new(components: [&DiscriminatorEntry; 3]) -> Result<Self, CertificateRefusal> {
        let [first, ..] = components;
        let words = |q: CertifiedQuantity| matches!(q, CertifiedQuantity::Words(_));
        let mut normalized = CertificateRational::zero();
        let mut evidence = first.evidence;
        for (entry, axis) in components.into_iter().zip([Axis3::X, Axis3::Y, Axis3::Z]) {
            if entry.axis != axis {
                return Err(CertificateRefusal::AxisMismatch);
            }
            if entry.problem != first.problem
                || entry.framework != first.framework
                || words(entry.quantity) != words(first.quantity)
                || entry.reference_order != first.reference_order
                || entry.cost != first.cost
            {
                return Err(CertificateRefusal::SummaryMismatch);
            }
            let inverse = entry
                .area
                .reciprocal()
                .ok_or(CertificateRefusal::Capacity)?;
            normalized = normalized.max(&entry.ball.multiply(&inverse)?)?;
            evidence = evidence.meet(entry.evidence);
        }
        Ok(Self {
            problem: first.problem.clone(),
            surfaces: components.map(|e| e.surface.clone()),
            quantities: components.map(|e| e.quantity),
            reference_order: first.reference_order,
            normalized,
            evidence,
            cost: first.cost.clone(),
        })
    }

    pub fn surfaces(&self) -> &[SurfaceId; 3] {
        &self.surfaces
    }
    pub fn quantities(&self) -> [CertifiedQuantity; 3] {
        self.quantities
    }
    /// `max_a B_a/area_a`, in m^2/s^2.
    pub fn normalized(&self) -> &CertificateRational {
        &self.normalized
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
    pub fn cost(&self) -> Option<&MeasuredCost> {
        self.cost.as_ref()
    }

    /// The discriminator order on `D(c)`; refuses other problems, surfaces,
    /// quantities or references, compared axis by axis.
    pub fn dominance(&self, other: &Self) -> Result<Dominance, CertificateRefusal> {
        if self.problem != other.problem {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if self.surfaces != other.surfaces {
            return Err(CertificateRefusal::SurfaceMismatch);
        }
        if self.quantities != other.quantities || self.reference_order != other.reference_order {
            return Err(CertificateRefusal::QuantityMismatch);
        }
        let ball = self.normalized.compare(&other.normalized)?;
        Ok(dominance(ball, self.cost(), other.cost()))
    }
}

#[cfg(test)]
mod tests;

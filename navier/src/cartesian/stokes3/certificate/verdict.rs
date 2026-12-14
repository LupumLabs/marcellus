//! The two supplier operand kinds and their exact judgments.
//!
//! Judgments compare absolute tractions, so they hold only in the problem's
//! `MeanZero` pressure gauge.

use super::CertificateRefusal;
use super::arithmetic::{Capacity, CertificateRational, OPERAND_BITS};
use super::identity::{ProblemId, SurfaceId};
use super::observation::{ObservationBridge, RowBridge};
use super::problem::{GaugeRule, TerminalProblem3};
use super::surface::SharpSurface3;
use super::words::CandidateWords;
use crate::cartesian::{Axis3, ExactRational3};
use std::cmp::Ordering;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];

/// What stands behind a supplier's operands. A verdict copies it unchanged,
/// so it is never more authoritative than its supplier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SupplierEvidence {
    /// Bound to an admitted curve with its residual, continuation and
    /// complement premises for the same problem, surface, time and gauge.
    ///
    /// The supplier's reference traction is that of its reference velocity
    /// `v` with pressure `pi(v) + P`, `pi(v)` the mean-zero convective
    /// pressure of `v`, never that of the Stokes pair `(U, P)`: `pi(U) != 0`.
    Admitted,
    /// The arithmetic is exact but some supplier premise is not established.
    Conditional,
}

impl SupplierEvidence {
    /// The weaker of the two: `Admitted` only when both are.
    pub fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Admitted, Self::Admitted) => Self::Admitted,
            _ => Self::Conditional,
        }
    }
}

/// The accuracy tolerance `tau > 0` on `||c - N||`, in m^4/s^2.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TractionTolerance(CertificateRational);

pub(super) fn admitted(value: &CertificateRational) -> Result<(), CertificateRefusal> {
    if value.fits(OPERAND_BITS) {
        Ok(())
    } else {
        Err(CertificateRefusal::OperandWidth)
    }
}

impl TractionTolerance {
    pub fn new(value: CertificateRational) -> Result<Self, CertificateRefusal> {
        if value.is_negative() || value.is_zero() {
            return Err(CertificateRefusal::NonPositiveTolerance);
        }
        admitted(&value)?;
        Ok(Self(value))
    }
    pub fn value(&self) -> &CertificateRational {
        &self.0
    }
}

/// Exact-finite-instrument operand: the exact finite observation `k` lies in
/// the axis-aligned box, and `||N - k|| <= B` for the exact nonlinear target `N`.
///
/// The ball is the only charge between the finite observation and truth; the
/// candidate's own distance to the box is measured by [`compare_terminal`].
///
/// `N` is the traction of the unique solution `u` of the problem, unique among
/// solenoidal mild competitors continuous into `X_0` (Lean
/// `Uniqueness.unique_wiener`), with the pressure the mean-zero representative
/// `pi(u) + P`. `N` is absolute, so it depends on the [`GaugeRule::MeanZero`]
/// gauge: shifting the representative by `c(t)` moves `N` by
/// `-sign * area * c(t)` along the surface axis. `B` is unchanged, since it
/// bounds a difference of two tractions with a common pressure potential.
///
/// A reference-traction box encloses the traction vector of the terminal
/// reference velocity `v` on the same oriented patch in the problem's physical
/// frame. Its mean-zero pressure is `pi(v) + P`, where `pi(v)` is the reference
/// convective pressure and `P` is the common prescribed pressure potential.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TruthEnclosure {
    problem: ProblemId,
    surface: SharpSurface3,
    time: ExactRational3,
    representative: GaugeRule,
    bounds: [[CertificateRational; 2]; 3],
    radius: CertificateRational,
    evidence: SupplierEvidence,
}

pub(super) fn surface_of(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
) -> Result<(), CertificateRefusal> {
    if surface.problem() == problem.id() {
        Ok(())
    } else {
        Err(CertificateRefusal::ProblemMismatch)
    }
}

fn check_bounds(bounds: &[[CertificateRational; 2]; 3]) -> Result<(), CertificateRefusal> {
    for ([lo, hi], component) in bounds.iter().zip(AXES) {
        admitted(lo)?;
        admitted(hi)?;
        if lo.compare(hi)? == Ordering::Greater {
            return Err(CertificateRefusal::ReversedInterval { component });
        }
    }
    Ok(())
}

pub(super) fn half_diagonal_squared(
    bounds: &[[CertificateRational; 2]; 3],
) -> Result<CertificateRational, CertificateRefusal> {
    let mut sum = CertificateRational::zero();
    for [lo, hi] in bounds {
        sum = sum.add(&hi.subtract(lo)?.half()?.square()?)?;
    }
    Ok(sum)
}

impl TruthEnclosure {
    /// The supplier establishes box containment of the finite observation
    /// and the radius bound from that observation to the target.
    ///
    /// Refuses a surface of another problem, `lo > hi`, `B < 0`, and operands
    /// wider than [`OPERAND_BITS`].
    pub fn new(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        bounds: [[CertificateRational; 2]; 3],
        radius: CertificateRational,
        evidence: SupplierEvidence,
    ) -> Result<Self, CertificateRefusal> {
        surface_of(problem, surface)?;
        check_bounds(&bounds)?;
        if radius.is_negative() {
            return Err(CertificateRefusal::NegativeRadius);
        }
        admitted(&radius)?;
        Ok(Self {
            problem: problem.id().clone(),
            surface: surface.clone(),
            time: problem.time(),
            representative: problem.gauge(),
            bounds,
            radius,
            evidence,
        })
    }

    /// The caller supplies a box containing the continuation reference's
    /// terminal traction on the bridge's oriented patch, in the problem's
    /// physical frame, using the mean-zero pressure `pi(v) + P` defined by
    /// [`TruthEnclosure`].
    ///
    /// Validates interval order and endpoint bit widths against
    /// [`OPERAND_BITS`] and attaches the bridge's
    /// [`ObservationBridge::admitted_radius`] and [`SupplierEvidence`].
    pub fn from_bridge(
        bridge: &ObservationBridge,
        bounds: [[CertificateRational; 2]; 3],
    ) -> Result<Self, CertificateRefusal> {
        check_bounds(&bounds)?;
        Ok(Self {
            problem: bridge.problem().clone(),
            surface: bridge.surface().clone(),
            time: bridge.time(),
            representative: bridge.representative(),
            bounds,
            radius: bridge.admitted_radius().clone(),
            evidence: bridge.evidence(),
        })
    }

    /// The caller supplies a box containing the bound reference's terminal
    /// traction, with the frame, patch and pressure requirements of
    /// [`Self::from_bridge`].
    ///
    /// Validates interval order and endpoint bit widths against
    /// [`OPERAND_BITS`] and attaches the composed
    /// [`RowBridge::admitted_radius`] with `Conditional` evidence.
    pub fn from_rows(
        bridge: &RowBridge,
        bounds: [[CertificateRational; 2]; 3],
    ) -> Result<Self, CertificateRefusal> {
        check_bounds(&bounds)?;
        Ok(Self {
            problem: bridge.problem().clone(),
            surface: bridge.surface().clone(),
            time: bridge.time(),
            representative: bridge.representative(),
            bounds,
            radius: bridge.admitted_radius().clone(),
            evidence: bridge.evidence(),
        })
    }

    pub fn problem(&self) -> &ProblemId {
        &self.problem
    }
    pub fn surface(&self) -> &SharpSurface3 {
        &self.surface
    }
    pub fn bounds(&self) -> &[[CertificateRational; 2]; 3] {
        &self.bounds
    }
    pub fn radius(&self) -> &CertificateRational {
        &self.radius
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }

    /// The enclosure for the reversed normal: `[l, u]` becomes `[-u, -l]`.
    pub fn reversed(&self) -> Self {
        Self {
            surface: self.surface.reversed(),
            bounds: self
                .bounds
                .each_ref()
                .map(|[lo, hi]| [hi.negate(), lo.negate()]),
            ..self.clone()
        }
    }

    /// `q^2 = sum_j ((u_j - l_j)/2)^2`: the box midpoint lies within `q` of
    /// every point of the box.
    pub fn half_diagonal_squared(&self) -> Result<CertificateRational, CertificateRefusal> {
        half_diagonal_squared(&self.bounds)
    }

    /// Whether the box midpoint is within `tau` of truth: `tau - B >= 0` and
    /// `q^2 <= (tau - B)^2`. A judgment of the enclosure, never of a candidate;
    /// `false` is not a lower failure because `q` bounds distance from above.
    pub fn midpoint_meets(
        &self,
        tolerance: &TractionTolerance,
    ) -> Result<bool, CertificateRefusal> {
        let allowance = tolerance.0.subtract(&self.radius)?;
        if allowance.is_negative() {
            return Ok(false);
        }
        Ok(self
            .half_diagonal_squared()?
            .compare(&allowance.square()?)?
            != Ordering::Greater)
    }

    fn admits(
        &self,
        words: &CandidateWords,
    ) -> Result<[CertificateRational; 3], CertificateRefusal> {
        check(
            &self.problem,
            &self.surface,
            self.time,
            self.representative,
            words,
        )?;
        words.decode()
    }
}

fn check(
    problem: &ProblemId,
    surface: &SharpSurface3,
    time: ExactRational3,
    representative: GaugeRule,
    words: &CandidateWords,
) -> Result<(), CertificateRefusal> {
    if words.problem() != problem {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    if words.surface() != surface.id() {
        return Err(CertificateRefusal::SurfaceMismatch);
    }
    if words.time() != time {
        return Err(CertificateRefusal::TimeMismatch);
    }
    if words.representative() != representative {
        return Err(CertificateRefusal::RepresentativeMismatch);
    }
    Ok(())
}

/// The decision about one candidate against one truth enclosure.
///
/// Each decision is proved under the supplier's declared
/// [`SupplierEvidence`]; with `Conditional` evidence nothing is proved
/// unconditionally.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalJudgment {
    /// `||c - N|| <= tau` holds if the supplier's premises hold.
    Success,
    /// `||c - N|| > tau` holds if the supplier's premises hold.
    LowerFailure,
    /// The operands decide neither.
    ValidWide,
}

/// A judgment with the exact operands that produced it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalVerdict {
    surface: SurfaceId,
    words: [u64; 3],
    judgment: TerminalJudgment,
    lower_squared: CertificateRational,
    upper_squared: CertificateRational,
    radius: CertificateRational,
    tolerance: CertificateRational,
    evidence: SupplierEvidence,
}

impl TerminalVerdict {
    /// The judged candidate's surface.
    pub fn surface(&self) -> &SurfaceId {
        &self.surface
    }
    /// The judged words, as returned.
    pub fn words(&self) -> [u64; 3] {
        self.words
    }
    pub fn judgment(&self) -> TerminalJudgment {
        self.judgment
    }
    /// `D_lo^2`, the squared distance from the candidate to the box.
    pub fn lower_squared(&self) -> &CertificateRational {
        &self.lower_squared
    }
    /// `D_hi^2`, the squared distance from the candidate to the farthest box corner.
    pub fn upper_squared(&self) -> &CertificateRational {
        &self.upper_squared
    }
    /// `B`, charged exactly once.
    pub fn radius(&self) -> &CertificateRational {
        &self.radius
    }
    pub fn tolerance(&self) -> &CertificateRational {
        &self.tolerance
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
}

fn distances(
    bounds: &[[CertificateRational; 2]; 3],
    centre: &[CertificateRational; 3],
) -> Result<[CertificateRational; 2], Capacity> {
    let zero = CertificateRational::zero();
    let mut lower = CertificateRational::zero();
    let mut upper = CertificateRational::zero();
    for ([lo, hi], c) in bounds.iter().zip(centre) {
        let below = lo.subtract(c)?;
        let above = c.subtract(hi)?;
        let near = below.max(&zero)?.max(&above)?;
        let far = below.absolute().max(&above.absolute())?;
        lower = lower.add(&near.square()?)?;
        upper = upper.add(&far.square()?)?;
    }
    Ok([lower, upper])
}

/// Judges actual returned words against an exact-finite-instrument enclosure.
///
/// With `D_lo^2 = sum_j max(l_j - c_j, 0, c_j - u_j)^2` and
/// `D_hi^2 = sum_j max(|c_j - l_j|, |c_j - u_j|)^2`, the triangle inequality
/// gives `max(0, D_lo - B) <= ||c - N|| <= D_hi + B`. Without square roots:
/// Success iff `tau - B >= 0` and `D_hi^2 <= (tau - B)^2`; LowerFailure iff
/// `D_lo^2 > (tau + B)^2`; otherwise ValidWide. Equality at tolerance succeeds.
///
/// Identity, time and representative are checked before any arithmetic.
/// Lower failure and valid-wide are verdicts, not refusals.
pub fn compare_terminal(
    enclosure: &TruthEnclosure,
    words: &CandidateWords,
    tolerance: &TractionTolerance,
) -> Result<TerminalVerdict, CertificateRefusal> {
    let centre = enclosure.admits(words)?;
    let [lower, upper] = distances(&enclosure.bounds, &centre)?;
    let tau = &tolerance.0;
    let allowance = tau.subtract(&enclosure.radius)?;
    let refusal = tau.add(&enclosure.radius)?;
    let meets =
        !allowance.is_negative() && upper.compare(&allowance.square()?)? != Ordering::Greater;
    let misses = lower.compare(&refusal.square()?)? == Ordering::Greater;
    // Exclusive: each term of D_lo^2 is at most the matching term of D_hi^2,
    // so D_lo <= D_hi; and B >= 0 gives 0 <= tau - B <= tau + B whenever
    // meets holds. Then D_lo^2 <= D_hi^2 <= (tau - B)^2 <= (tau + B)^2,
    // contradicting misses. Testing meets first is therefore no priority rule.
    let judgment = if meets {
        TerminalJudgment::Success
    } else if misses {
        TerminalJudgment::LowerFailure
    } else {
        TerminalJudgment::ValidWide
    };
    Ok(TerminalVerdict {
        surface: words.surface().clone(),
        words: words.words(),
        judgment,
        lower_squared: lower,
        upper_squared: upper,
        radius: enclosure.radius.clone(),
        tolerance: tau.clone(),
        evidence: enclosure.evidence,
    })
}

/// Direct-centre operand: an upper bound on `||c - N||` for one decoded
/// centre `c`, already including decoding, reconstruction and observation.
///
/// It has no box and no ball. Its only judgment is [`CentreBound::judge`],
/// a direct comparison with `tau`; it cannot reach [`compare_terminal`], so a ball
/// cannot be charged on top of it:
///
/// ```compile_fail,E0308
/// use navier::cartesian::{CandidateWords, CentreBound, TractionTolerance, compare_terminal};
/// fn charge_twice(bound: &CentreBound, words: &CandidateWords, tolerance: &TractionTolerance) {
///     let _ = compare_terminal(bound, words, tolerance);
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CentreBound {
    problem: ProblemId,
    surface: SharpSurface3,
    time: ExactRational3,
    representative: GaugeRule,
    centre: [u64; 3],
    bound: CertificateRational,
    evidence: SupplierEvidence,
}

/// The decision of a direct centre bound. An upper bound alone never proves
/// a lower failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CentreJudgment {
    Success,
    ValidWide,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CentreVerdict {
    surface: SurfaceId,
    centre: [u64; 3],
    judgment: CentreJudgment,
    bound: CertificateRational,
    tolerance: CertificateRational,
    evidence: SupplierEvidence,
}

impl CentreVerdict {
    /// The bounded centre's surface.
    pub fn surface(&self) -> &SurfaceId {
        &self.surface
    }
    /// The bounded centre words, equal in value to the judged words.
    pub fn centre(&self) -> [u64; 3] {
        self.centre
    }
    pub fn judgment(&self) -> CentreJudgment {
        self.judgment
    }
    pub fn bound(&self) -> &CertificateRational {
        &self.bound
    }
    pub fn tolerance(&self) -> &CertificateRational {
        &self.tolerance
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }
}

impl CentreBound {
    /// Refuses a surface of another problem, a nonfinite centre word, a
    /// negative bound, and a bound wider than [`OPERAND_BITS`].
    pub fn new(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
        centre: [u64; 3],
        bound: CertificateRational,
        evidence: SupplierEvidence,
    ) -> Result<Self, CertificateRefusal> {
        surface_of(problem, surface)?;
        for (word, component) in centre.into_iter().zip(AXES) {
            if CertificateRational::from_binary64(word).is_none() {
                return Err(CertificateRefusal::NonfiniteWord { component });
            }
        }
        if bound.is_negative() {
            return Err(CertificateRefusal::NegativeRadius);
        }
        admitted(&bound)?;
        Ok(Self {
            problem: problem.id().clone(),
            surface: surface.clone(),
            time: problem.time(),
            representative: problem.gauge(),
            centre,
            bound,
            evidence,
        })
    }

    pub fn centre(&self) -> [u64; 3] {
        self.centre
    }
    pub fn bound(&self) -> &CertificateRational {
        &self.bound
    }
    pub fn evidence(&self) -> SupplierEvidence {
        self.evidence
    }

    /// The bound for the reversed normal. Both the centre and the target
    /// negate, and `||(-c) - (-N)|| = ||c - N||`, so the bound is unchanged.
    pub fn reversed(&self) -> Self {
        Self {
            surface: self.surface.reversed(),
            centre: self.centre.map(|word| word ^ (1 << 63)),
            ..self.clone()
        }
    }

    /// Success iff the bound is at most `tau`. The candidate must claim the
    /// same problem, surface, time and representative, and decode to exactly
    /// the bounded centre, so `+0.0` and `-0.0` agree.
    pub fn judge(
        &self,
        words: &CandidateWords,
        tolerance: &TractionTolerance,
    ) -> Result<CentreVerdict, CertificateRefusal> {
        check(
            &self.problem,
            &self.surface,
            self.time,
            self.representative,
            words,
        )?;
        let decoded = words.decode()?;
        for (value, word) in decoded.iter().zip(self.centre) {
            if CertificateRational::from_binary64(word).as_ref() != Some(value) {
                return Err(CertificateRefusal::CentreMismatch);
            }
        }
        let judgment = match self.bound.compare(&tolerance.0)? {
            Ordering::Greater => CentreJudgment::ValidWide,
            _ => CentreJudgment::Success,
        };
        Ok(CentreVerdict {
            surface: self.surface.id().clone(),
            centre: self.centre,
            judgment,
            bound: self.bound.clone(),
            tolerance: tolerance.0.clone(),
            evidence: self.evidence,
        })
    }
}

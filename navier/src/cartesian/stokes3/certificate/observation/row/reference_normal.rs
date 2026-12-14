//! Signed Cauchy traction of terminal polynomial references.

use super::super::super::problem::{AxisPressure3, ForcingConvention, TerminalMode3};
use super::super::super::reference::{
    ArchivedNormalMode, ArchivedSecondSlab, DegreeTwo, ReferenceBound, TerminalNormalRow,
};
use super::super::super::verdict::{TerminalJudgment, TractionTolerance};
use super::super::super::words::CandidateWords;
use super::{
    CertificateRational, CertificateRefusal, Enclosure, FieldClass, GaugeRule, SharpSurface3,
    SupplierEvidence, TerminalProblem3, admitted,
};
use super::{FRACTION, midpoint_word, phase_of, pi_fixed, raw_phase_word, sinc_fixed, word};
use crate::cartesian::{
    Axis3, ExactRational3, InitialSineMode3, PatchOrientation3, PeriodicPatch3, RationalTurn3,
    TurnSpan3,
};
use std::cmp::Ordering;

/// Ordered physical words for Lean's primary comparison at 1/16 s.
#[rustfmt::skip]
fn primary_problem() -> Result<TerminalProblem3, CertificateRefusal> {
    let q = |n, d| ExactRational3::new(n, d).expect("fixed primary rational");
    let t = |n, d| RationalTurn3::new(n, d).expect("fixed primary turn");
    let mode = |k, v, phase, p| TerminalMode3::new(InitialSineMode3::new(k, v, phase), p);
    TerminalProblem3::new(
        [q(2, 1), q(3, 1), q(5, 1)],
        q(1, 20),
        q(1, 16),
        [
            mode([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], t(1, 7), q(1, 10)),
            mode([1, -1, 2], [q(1, 20), q(9, 40), q(1, 8)], t(2, 9), q(-7, 100)),
            mode([2, 1, -1], [q(1, 25), q(-3, 50), q(1, 10)], t(3, 11), q(1, 25)),
        ],
        [
            AxisPressure3::new(q(2, 25), t(1, 13)),
            AxisPressure3::new(q(3, 50), t(2, 17)),
            AxisPressure3::new(q(-1, 20), t(3, 19)),
        ],
        GaugeRule::MeanZero,
        ForcingConvention::StationaryLinearReference,
        FieldClass::Real,
    )
}

fn primary_surface(problem: &TerminalProblem3) -> Result<SharpSurface3, CertificateRefusal> {
    let t = |n, d| RationalTurn3::new(n, d).expect("fixed primary turn");
    let h = |n, d| TurnSpan3::new(n, d).expect("fixed primary span");
    SharpSurface3::new(
        problem,
        PeriodicPatch3::new(
            Axis3::X,
            PatchOrientation3::Positive,
            t(7, 20),
            [t(9, 10), t(22, 25)],
            [h(4, 15), h(6, 25)],
        ),
    )
}

fn at_most(
    left: &CertificateRational,
    right: &CertificateRational,
) -> Result<bool, CertificateRefusal> {
    Ok(left.compare(right)? != Ordering::Greater)
}

fn horizon_cap(
    powers: &[CertificateRational; 4],
    time: &CertificateRational,
) -> Result<CertificateRational, CertificateRefusal> {
    let mut sum = CertificateRational::zero();
    for coefficient in powers.iter().rev() {
        sum = sum.multiply(time)?.add(coefficient)?;
    }
    Ok(sum)
}

/// Exactly the hypotheses of `DegreeTwoPrimaryComparison` that this native
/// computation targets. Numeric cap failures are reference refusals.
fn check_finite_caps(
    mass: &[CertificateRational; 4],
    first_moment: &[CertificateRational; 4],
    defect: &[CertificateRational; 7],
    time: ExactRational3,
) -> Result<(), CertificateRefusal> {
    let time = CertificateRational::exact(time);
    for (powers, cap, which) in [
        (
            mass,
            CertificateRational::new(818, 1000)?,
            ReferenceBound::Velocity,
        ),
        (
            first_moment,
            CertificateRational::new(3822, 1000)?,
            ReferenceBound::Derivative,
        ),
    ] {
        if !at_most(&horizon_cap(powers, &time)?, &cap)? {
            return Err(CertificateRefusal::ReferenceBoundExceeded { cell: 0, which });
        }
    }
    let limits = [
        (152, 1 << 32),
        (2824, 1 << 32),
        (4704, 1000),
        (548, 1000),
        (494, 1000),
        (0, 1),
        (0, 1),
    ];
    for (value, (n, d)) in defect.iter().zip(limits) {
        if !at_most(value, &CertificateRational::new(n, d)?)? {
            return Err(CertificateRefusal::ReferenceBoundExceeded {
                cell: 0,
                which: ReferenceBound::Residual,
            });
        }
    }
    Ok(())
}

/// The signed interval with the fixed theorem's continuum radius already charged.
/// Its constructor binds the single primary fixture to the same Taylor computation.
struct TerminalNormal {
    surface: SharpSurface3,
    time: ExactRational3,
    representative: GaugeRule,
    proposal: [CertificateRational; 2],
    bounds: [CertificateRational; 2],
}

#[derive(Debug)]
struct NormalVerdict {
    word: u64,
    signed_error: [CertificateRational; 2],
    judgment: TerminalJudgment,
    evidence: SupplierEvidence,
}

#[derive(Debug, PartialEq, Eq)]
enum NormalAdmissionError {
    Certificate(CertificateRefusal),
    ProposalOutsidePrimaryInterval,
}

impl From<CertificateRefusal> for NormalAdmissionError {
    fn from(cause: CertificateRefusal) -> Self {
        Self::Certificate(cause)
    }
}

impl TerminalNormal {
    fn primary(
        problem: &TerminalProblem3,
        surface: &SharpSurface3,
    ) -> Result<Self, NormalAdmissionError> {
        if problem.id() != primary_problem()?.id() || surface.problem() != problem.id() {
            return Err(CertificateRefusal::ProblemMismatch.into());
        }
        if surface.id() != primary_surface(problem)?.id() {
            return Err(CertificateRefusal::SurfaceMismatch.into());
        }
        let reference = DegreeTwo::new(problem)?;
        let caps = reference.finite_caps()?;
        check_finite_caps(&caps.mass, &caps.first_moment, &caps.defect, problem.time())?;
        let proposal = signed_normal(&reference, surface)?;
        let [lower, upper] = &proposal;
        admitted(lower)?;
        admitted(upper)?;
        if !at_most(lower, upper)? {
            return Err(CertificateRefusal::ReversedInterval {
                component: Axis3::X,
            }
            .into());
        }
        if !at_most(&CertificateRational::new(20_013, 1_000_000)?, lower)?
            || !at_most(upper, &CertificateRational::new(20_014, 1_000_000)?)?
        {
            return Err(NormalAdmissionError::ProposalOutsidePrimaryInterval);
        }
        let radius = CertificateRational::new(808, 1_000_000)?;
        let bounds = [
            lower.subtract(&radius).map_err(CertificateRefusal::from)?,
            upper.add(&radius).map_err(CertificateRefusal::from)?,
        ];
        Ok(Self {
            surface: surface.clone(),
            time: problem.time(),
            representative: problem.gauge(),
            proposal,
            bounds,
        })
    }

    fn compare(
        &self,
        words: &CandidateWords,
        tolerance: &TractionTolerance,
    ) -> Result<NormalVerdict, CertificateRefusal> {
        if words.problem() != self.surface.problem() {
            return Err(CertificateRefusal::ProblemMismatch);
        }
        if words.surface() != self.surface.id() {
            return Err(CertificateRefusal::SurfaceMismatch);
        }
        if words.time() != self.time {
            return Err(CertificateRefusal::TimeMismatch);
        }
        if words.representative() != self.representative {
            return Err(CertificateRefusal::RepresentativeMismatch);
        }
        let component = self.surface.axis();
        let word = words.words()[component.index()];
        compare_normal_word(word, component, &self.bounds, tolerance)
    }
}

fn compare_normal_word(
    word: u64,
    component: Axis3,
    bounds: &[CertificateRational; 2],
    tolerance: &TractionTolerance,
) -> Result<NormalVerdict, CertificateRefusal> {
    let centre = CertificateRational::from_binary64(word)
        .ok_or(CertificateRefusal::NonfiniteWord { component })?;
    let [lower, upper] = bounds;
    let err_lo = centre.subtract(upper)?;
    let err_hi = centre.subtract(lower)?;
    let positive = tolerance.value();
    let negative = positive.negate();
    let judgment = if at_most(&negative, &err_lo)? && at_most(&err_hi, positive)? {
        TerminalJudgment::Success
    } else if !at_most(&err_lo, positive)? || !at_most(&negative, &err_hi)? {
        TerminalJudgment::LowerFailure
    } else {
        TerminalJudgment::ValidWide
    };
    Ok(NormalVerdict {
        word,
        signed_error: [err_lo, err_hi],
        judgment,
        evidence: SupplierEvidence::Conditional,
    })
}

/// Lift a signed Q48 enclosure into the existing directed dyadic arithmetic.
fn phase_enclosure([lower, upper]: [i128; 2]) -> Result<Enclosure, CertificateRefusal> {
    Enclosure::integer(lower)?
        .hull(Enclosure::integer(upper)?)
        .shifted(-(FRACTION as i32))
}

/// The real part of the normalized patch character with its original turn.
fn patch_weight(
    patch: PeriodicPatch3,
    frequency: [i64; 3],
    original: u64,
    pi: [i128; 2],
) -> Result<Enclosure, CertificateRefusal> {
    let a = patch.axis().index();
    let sinc = Enclosure::integer(1)?;
    let [first_span, second_span] = patch.spans();
    let first = sinc_fixed(frequency[(a + 1) % 3], first_span, pi)?;
    if first == [0, 0] {
        return Ok(Enclosure::ZERO);
    }
    let [lower, upper] = first;
    let sinc = sinc.multiply(phase_enclosure([i128::from(lower), i128::from(upper)])?)?;
    let second = sinc_fixed(frequency[(a + 2) % 3], second_span, pi)?;
    if second == [0, 0] {
        return Ok(Enclosure::ZERO);
    }
    let [lower, upper] = second;
    let sinc = sinc.multiply(phase_enclosure([i128::from(lower), i128::from(upper)])?)?;
    let angle = midpoint_word(patch, frequency).wrapping_add(original);
    sinc.multiply(phase_enclosure(phase_of(angle)[0])?)
}

fn prescribed_cosine(
    patch: PeriodicPatch3,
    frequency: [i64; 3],
    phase: RationalTurn3,
    amplitude: crate::cartesian::ExactRational3,
    pi: [i128; 2],
) -> Result<Enclosure, CertificateRefusal> {
    let turn = word(
        1,
        u64::from(phase.numerator()),
        u64::from(phase.denominator()),
    );
    patch_weight(patch, frequency, turn, pi)?.scale(&CertificateRational::exact(amplitude))
}

/// The component along the patch axis. The Taylor owner fixes the problem,
/// terminal time and mean-zero gauge. Surface orientation acts on the whole sum.
pub(super) fn signed_normal(
    reference: &DegreeTwo<'_>,
    surface: &SharpSurface3,
) -> Result<[CertificateRational; 2], CertificateRefusal> {
    signed_normal_rows(reference.problem(), surface, |axis| {
        reference.normal_rows(axis)
    })
}

/// Use the supplied exact second-slab coefficients on the original problem
/// and wrapped X patch. Reversing that same patch reverses the signed bounds.
fn archived_signed_normal(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    duration: ExactRational3,
    rows: &[ArchivedNormalMode; 31],
) -> Result<[CertificateRational; 2], CertificateRefusal> {
    if problem.id() != primary_problem()?.id() || surface.problem() != problem.id() {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    let original = primary_surface(problem)?;
    if surface.id() != original.id() && surface.id() != original.reversed().id() {
        return Err(CertificateRefusal::SurfaceMismatch);
    }
    let endpoint = ArchivedSecondSlab::new(problem, duration, rows)?;
    signed_normal_rows(problem, surface, |axis| endpoint.normal_rows(axis))
}

fn signed_normal_rows<I>(
    problem: &TerminalProblem3,
    surface: &SharpSurface3,
    rows: impl FnOnce(Axis3) -> Result<I, CertificateRefusal>,
) -> Result<[CertificateRational; 2], CertificateRefusal>
where
    I: Iterator<Item = Result<TerminalNormalRow, CertificateRefusal>>,
{
    if surface.problem() != problem.id() {
        return Err(CertificateRefusal::ProblemMismatch);
    }
    let patch = surface.patch();
    let pi = pi_fixed()?;
    let phases = super::problem_phases(problem);
    let mut sum = Enclosure::ZERO;
    for row in rows(patch.axis())? {
        let row = row?;
        if row.viscous == Enclosure::ZERO && row.pressure == Enclosure::ZERO {
            continue;
        }
        let weight = patch_weight(patch, row.frequency, raw_phase_word(row.raw, phases), pi)?;
        // The exact negative mode is conjugate and contributes the same real scalar.
        sum = sum.sum(
            weight
                .multiply(row.viscous.subtract(row.pressure)?)?
                .shifted(1)?,
        )?;
    }
    // These are original real cosine amplitudes. Each already includes both signs,
    // and the Cartesian axis terms need not belong to the velocity lattice.
    for mode in problem.modes() {
        let sine = mode.sine();
        sum = sum.subtract(prescribed_cosine(
            patch,
            sine.frequency().map(i64::from),
            sine.phase(),
            mode.pressure(),
            pi,
        )?)?;
    }
    for (a, term) in problem.axis_pressure().iter().enumerate() {
        let frequency = std::array::from_fn(|j| i64::from(a == j));
        sum = sum.subtract(prescribed_cosine(
            patch,
            frequency,
            term.phase(),
            term.amplitude(),
            pi,
        )?)?;
    }
    finish_signed_normal(sum, surface)
}

fn finish_signed_normal(
    sum: Enclosure,
    surface: &SharpSurface3,
) -> Result<[CertificateRational; 2], CertificateRefusal> {
    let signed = sum.scale(surface.area())?;
    let oriented = match surface.orientation() {
        PatchOrientation3::Positive => signed,
        PatchOrientation3::Negative => signed.negate(),
    };
    Ok([
        oriented.lower().to_rational()?,
        oriented.upper().to_rational()?,
    ])
}

#[cfg(test)]
mod tests;

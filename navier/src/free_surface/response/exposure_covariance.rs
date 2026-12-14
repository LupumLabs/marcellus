//! Decision of one exposure-variance correction from bound moment evidence.
//!
//! For one rectangle and shutter with normalized area-time weight, `r` is the
//! retained slope, `s` the omitted slope and `C f = f - E f`. The correction
//! `DeltaV = V(r+s) - V(r) = 2m + t` has `m = E[C r C s]` and `t = E[(C s)^2]`.
//! The retained variance `v = E[(C r)^2]` enters only through `m^2 <= v t`.
//!
//! A claim names the acquisition and tolerance the caller wants decided. A
//! witness binds evidence to the acquisition its producer read. Both carry the
//! same canonical words and the kernel compares them literally, because a
//! witness for one mask, rectangle, shutter or direction can flip the verdict
//! of another. That the evidence encloses the named acquisition is the
//! producer's premise; nothing here checks it. `ExposureIdentity::
//! moment_witness` produces `Moments` evidence from the identity's words.

use super::{
    CellLocalTime, Coefficients, HorizontalObservationMask, MODES, Method, Parameters, ProbedCell,
};
use crate::free_surface::phase::TurnCoordinate;

mod kernel;
mod moments;

pub use moments::ExposureMomentRefusal;

/// Largest admitted `q` in the common denominator `2^q`.
pub const EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS: u32 = 62;
/// Exclusive magnitude bound of every evidence and tolerance numerator.
/// With `q <= 62` every intermediate of the kernel stays inside `i128`.
pub const EXPOSURE_COVARIANCE_WORD_LIMIT: i64 = 1 << 62;
/// Most committed cells one lineage admits.
pub const EXPOSURE_COVARIANCE_MAX_CELLS: usize = 256;
/// One turn in exact Q64 rectangle coordinates.
pub const EXPOSURE_TURN_Q64: u128 = 1 << 64;

const MAGNITUDE_BITS: u64 = 0x7fff_ffff_ffff_ffff;
const EXPONENT_BITS: u64 = 0x7ff0_0000_0000_0000;
const ONE_BITS: u64 = 0x3ff0_0000_0000_0000;

/// One part of the acquisition words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposurePart {
    Parameters,
    Lineage,
    Mask,
    Rectangle,
    Shutter,
    Direction,
}

/// One numeric word of a tolerance or witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureWord {
    FractionalBits,
    Tolerance,
    /// `E r`.
    RetainedMean,
    /// `E s`.
    OmittedMean,
    /// `E[r s]`.
    Cross,
    /// `E[s^2]`.
    OmittedSquare,
    /// Upper bound of `v`.
    RetainedVariance,
    /// Upper bound `B^2` of `t`.
    OmittedVariance,
}

/// Evidence that no source can satisfy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureInconsistency {
    /// Every admitted `t` is negative, or `B^2 < 0`.
    OmittedVariance,
    /// The retained variance bound is negative.
    RetainedVariance,
    /// `t_hi = 0` or `v_hi = 0` forces `m = 0` and no admitted mean allows
    /// it, or, with `v_hi > 0`, the outward `(m, t)` box misses
    /// `m^2 <= v_hi t`.
    CauchySchwarz,
}

/// Refusals publish no interval and assert nothing about the acquisition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureRefusal {
    /// Claim and witness carry different words for this part.
    Mismatch(ExposurePart),
    /// Construction only: these words denote no admitted exposure.
    Acquisition(ExposurePart),
    NegativeTolerance,
    /// The tolerance and the evidence use different denominators.
    Scale,
    /// A word lies outside its admitted range.
    Range(ExposureWord),
    /// An interval has `lower > upper`.
    Malformed(ExposureWord),
    /// The words admit no source: no square-integrable slope pair `(r, s)` on
    /// any probability space has its moments in the enclosures, with
    /// `Var r <= v_hi` when given. Detection is sound, and complete at
    /// stage-1 precision for balls, for moments without `v_hi` and for
    /// moments with `v_hi = 0` or `t_hi = 0`. With `v_hi > 0` the
    /// Cauchy-Schwarz test runs on the outward-rounded box, so words that
    /// admit no source may still be decided, vacuously. Whether the named
    /// acquisition's own slopes fit the witness is the producer's obligation
    /// and is not checked here.
    Inconsistent(ExposureInconsistency),
}

/// Words of one committed cell, as the exposure moments read them, copied
/// from the receipt the commit recorded. Heights are binary64 cosine and sine
/// coefficients per mode. Stage times are the receipt's stored words, so a
/// one-stage (backward Euler) cell repeats its end time; its second-stage
/// heights are zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureCellWords {
    steps: u64,
    start: u64,
    duration: u64,
    stage_times: [u64; 2],
    stages: u8,
    source_height: [[u64; 2]; MODES],
    stage_height: [[[u64; 2]; MODES]; 2],
}

fn height_words(values: &Coefficients) -> [[u64; 2]; MODES] {
    std::array::from_fn(|mode| values[mode].height.map(f64::to_bits))
}

impl ExposureCellWords {
    fn committed(cell: &ProbedCell<'_>) -> Self {
        let receipt = cell.receipt();
        let mut stage_height = [[[0; 2]; MODES]; 2];
        for (words, stage) in stage_height.iter_mut().zip(receipt.stages()) {
            *words = height_words(stage);
        }
        Self {
            steps: cell.steps(),
            start: receipt.start.to_bits(),
            duration: receipt.duration.to_bits(),
            stage_times: receipt.stage_times.map(f64::to_bits),
            stages: match receipt.method {
                Method::BackwardEuler => 1,
                Method::RadauIIA => 2,
            },
            source_height: height_words(&receipt.source),
            stage_height,
        }
    }

    /// The committed cell's step count.
    pub const fn steps(&self) -> u64 {
        self.steps
    }

    pub const fn start(&self) -> u64 {
        self.start
    }

    pub const fn duration(&self) -> u64 {
        self.duration
    }

    pub const fn stage_times(&self) -> [u64; 2] {
        self.stage_times
    }

    pub const fn stages(&self) -> u8 {
        self.stages
    }

    pub const fn source_height(&self) -> [[u64; 2]; MODES] {
        self.source_height
    }

    pub const fn stage_height(&self) -> [[[u64; 2]; MODES]; 2] {
        self.stage_height
    }
}

/// The ordered committed cells of one exposure and their shared parameters.
///
/// Every cell is kept literally rather than summarized: the moments depend on
/// every cell's heights, so a lineage named by its ends or by a digest would
/// let distinct histories share one identity. Words are only ever copied from
/// committed cells, so each one is what the commit path recorded; nothing is
/// re-derived here. Storage is sized to the admitted cells.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposureLineage {
    parameters: Parameters,
    cells: Box<[ExposureCellWords]>,
}

impl ExposureLineage {
    /// Admits 1 to 256 committed cells in commit order: consecutive step
    /// counts, each endpoint clock word equal to the next start, and each
    /// cell's recorded predecessor equal to the previous receipt (the
    /// relation the probe keeps across vertical transfers).
    pub fn new(cells: &[ProbedCell<'_>]) -> Result<Self, ExposureRefusal> {
        let Some(first) = cells.first() else {
            return Err(ExposureRefusal::Acquisition(ExposurePart::Lineage));
        };
        if cells.len() > EXPOSURE_COVARIANCE_MAX_CELLS
            || !cells.windows(2).all(|pair| follows(&pair[0], &pair[1]))
        {
            return Err(ExposureRefusal::Acquisition(ExposurePart::Lineage));
        }
        Ok(Self {
            parameters: first.receipt().operator.parameters,
            cells: cells.iter().map(ExposureCellWords::committed).collect(),
        })
    }

    /// Original parameter words; the predecessor relation makes them common.
    pub const fn parameters(&self) -> Parameters {
        self.parameters
    }

    pub fn count(&self) -> usize {
        self.cells.len()
    }

    pub fn cells(&self) -> &[ExposureCellWords] {
        &self.cells
    }
}

// Adjacency as the probe records it, also used by the staged footprint producer.
fn follows(previous: &ProbedCell<'_>, next: &ProbedCell<'_>) -> bool {
    let receipt = previous.receipt();
    let end = receipt.stage_times[receipt.method.stages() - 1];
    previous.steps().checked_add(1) == Some(next.steps())
        && end.to_bits() == next.receipt().start.to_bits()
        && next.footprint_matches_predecessor(previous)
}

/// An axis-aligned torus rectangle in exact Q64 turns. Each axis runs forward
/// from its origin and may wrap; a span of `EXPOSURE_TURN_Q64` is the whole
/// axis and a zero span is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureRectangle {
    origin: [TurnCoordinate; 2],
    span_q64: [u128; 2],
}

impl ExposureRectangle {
    pub fn new(origin: [TurnCoordinate; 2], span_q64: [u128; 2]) -> Result<Self, ExposureRefusal> {
        if !span_q64
            .iter()
            .all(|span| (1..=EXPOSURE_TURN_Q64).contains(span))
        {
            return Err(ExposureRefusal::Acquisition(ExposurePart::Rectangle));
        }
        Ok(Self { origin, span_q64 })
    }

    pub const fn origin(&self) -> [TurnCoordinate; 2] {
        self.origin
    }

    pub const fn span_q64(&self) -> [u128; 2] {
        self.span_q64
    }
}

/// Canonical words of one acquisition: the committed lineage with its
/// parameters, paired mask, rectangle, shutter and slope direction.
///
/// The words fix one acquisition, and any producer binding evidence to them
/// must use these conventions:
///
/// * The height is the exact finite field, not a numerical readout:
///   `eta(x, theta) = sum over modes m and phases p of h_mp(theta) phi_mp(x)`
///   with the normalized phases `phi_mc = sqrt(2) cos(k0 WAVES[m] . x)` and
///   `phi_ms = sqrt(2) sin(k0 WAVES[m] . x)`, `x` in metres. Each `h_mp`
///   interpolates the cell's committed height words exactly in local time:
///   linearly through the source and stage at `theta = 0, 1` (backward
///   Euler), quadratically through the source and both stages at
///   `theta = 0, 1/3, 1` (Radau IIA). `Operator::readout` approximates this
///   field numerically.
/// * The slope is `grad(eta)`, dimensionless.
/// * The projected slope is `d . grad(eta)` with the direction words `d`
///   used as given, never normalized. A vector of length `|d|` scales
///   `DeltaV` by `|d|^2`; only a unit vector gives the variance along that
///   direction. A zero direction is refused.
/// * `r` projects the retained modes and `s` the omitted ones, each with both
///   real phases.
/// * The weight is uniform over the rectangle and over physical elapsed time.
///   Each cell contributes its original duration word times its covered local
///   time (`duration * theta`, as `ProbeInstant` reads it): `[open, close]` in
///   a single cell, otherwise `[open, 1]` in the first, `[0, close]` in the
///   last and `[0, 1]` between. Stage clock words only check adjacency.
///
/// Words are kept as given, including signed zeros, so equality is literal;
/// value-equal but bit-different acquisitions are refused, never conflated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposureIdentity {
    lineage: ExposureLineage,
    mask: HorizontalObservationMask,
    rectangle: ExposureRectangle,
    shutter: [CellLocalTime; 2],
    direction: [u64; 2],
}

impl ExposureIdentity {
    /// The shutter opens in the first cell and closes in the last; it must
    /// expose positive time. The mask retains both real phases of each
    /// selected mode. The direction is two finite binary64 words, not both
    /// zero.
    pub fn new(
        lineage: ExposureLineage,
        mask: HorizontalObservationMask,
        rectangle: ExposureRectangle,
        shutter: [CellLocalTime; 2],
        direction: [u64; 2],
    ) -> Result<Self, ExposureRefusal> {
        if !exposes_time(lineage.count(), shutter) {
            return Err(ExposureRefusal::Acquisition(ExposurePart::Shutter));
        }
        if direction
            .iter()
            .any(|bits| bits & EXPONENT_BITS == EXPONENT_BITS)
            || direction.iter().all(|bits| bits & MAGNITUDE_BITS == 0)
        {
            return Err(ExposureRefusal::Acquisition(ExposurePart::Direction));
        }
        Ok(Self {
            lineage,
            mask,
            rectangle,
            shutter,
            direction,
        })
    }

    pub const fn lineage(&self) -> &ExposureLineage {
        &self.lineage
    }

    pub const fn mask(&self) -> HorizontalObservationMask {
        self.mask
    }

    pub const fn rectangle(&self) -> ExposureRectangle {
        self.rectangle
    }

    /// Opening local time in the first cell and closing time in the last.
    pub const fn shutter(&self) -> [CellLocalTime; 2] {
        self.shutter
    }

    /// Binary64 words of the projection vector, used as given.
    pub const fn direction(&self) -> [u64; 2] {
        self.direction
    }
}

// Local times lie in [0, 1], where magnitude bits order the values.
fn exposes_time(count: usize, shutter: [CellLocalTime; 2]) -> bool {
    let open = shutter[0].bits() & MAGNITUDE_BITS;
    let close = shutter[1].bits() & MAGNITUDE_BITS;
    match count {
        1 => open < close,
        2 => open != ONE_BITS || close != 0,
        _ => true,
    }
}

/// Enclosures `[lower, upper]` of `E r`, `E s`, `E[r s]` and `E[s^2]` as
/// numerators over `2^fractional_bits`, with an optional upper bound on `v`.
/// Only an upper bound on `v` is representable: a lower bound of `v` or `t`
/// is unsound in a Cauchy-Schwarz cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MomentEvidence {
    fractional_bits: u32,
    retained_mean: [i64; 2],
    omitted_mean: [i64; 2],
    cross: [i64; 2],
    omitted_square: [i64; 2],
    retained_variance_upper: Option<i64>,
}

impl MomentEvidence {
    pub fn new(
        fractional_bits: u32,
        retained_mean: [i64; 2],
        omitted_mean: [i64; 2],
        cross: [i64; 2],
        omitted_square: [i64; 2],
        retained_variance_upper: Option<i64>,
    ) -> Result<Self, ExposureRefusal> {
        let witness = Self {
            fractional_bits,
            retained_mean,
            omitted_mean,
            cross,
            omitted_square,
            retained_variance_upper,
        };
        kernel::admit_moments(&witness)?;
        Ok(witness)
    }

    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    pub const fn retained_mean(&self) -> [i64; 2] {
        self.retained_mean
    }

    pub const fn omitted_mean(&self) -> [i64; 2] {
        self.omitted_mean
    }

    pub const fn cross(&self) -> [i64; 2] {
        self.cross
    }

    pub const fn omitted_square(&self) -> [i64; 2] {
        self.omitted_square
    }

    pub const fn retained_variance_upper(&self) -> Option<i64> {
        self.retained_variance_upper
    }
}

/// Upper bounds on `v` and on `B^2` with `||C s|| <= B`, over
/// `2^fractional_bits`. It accepts exactly when `eps >= B^2` and
/// `4 v_hi B^2 <= (eps - B^2)^2`, and never proves a violation, because
/// `s = 0` always fits the ball.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BallEvidence {
    fractional_bits: u32,
    retained_variance_upper: i64,
    omitted_variance_upper: i64,
}

impl BallEvidence {
    pub fn new(
        fractional_bits: u32,
        retained_variance_upper: i64,
        omitted_variance_upper: i64,
    ) -> Result<Self, ExposureRefusal> {
        let witness = Self {
            fractional_bits,
            retained_variance_upper,
            omitted_variance_upper,
        };
        kernel::admit_ball(&witness)?;
        Ok(witness)
    }

    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    pub const fn retained_variance_upper(&self) -> i64 {
        self.retained_variance_upper
    }

    pub const fn omitted_variance_upper(&self) -> i64 {
        self.omitted_variance_upper
    }
}

/// Evidence kinds. A later kind, such as a generator witness, adds a variant
/// here without changing the decision or verdict types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureEvidence {
    Moments(MomentEvidence),
    Ball(BallEvidence),
}

/// Tolerance `numerator / 2^fractional_bits`, on the witness denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureTolerance {
    fractional_bits: u32,
    numerator: i64,
}

impl ExposureTolerance {
    /// Admits `0 <= numerator < 2^62` and `fractional_bits <= 62`.
    ///
    /// The kernel never rounds a tolerance. For one off the grid, such as
    /// 1/500, the caller picks the direction, knowing which claim it makes:
    /// rounding down is conservative for Accept (acceptance at the smaller
    /// tolerance holds at the true one) and liberal for Violation; rounding
    /// up is conservative for Violation and liberal for Accept.
    pub fn new(numerator: i64, fractional_bits: u32) -> Result<Self, ExposureRefusal> {
        let tolerance = Self {
            fractional_bits,
            numerator,
        };
        kernel::admit_tolerance(&tolerance)?;
        Ok(tolerance)
    }

    pub const fn numerator(&self) -> i64 {
        self.numerator
    }

    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }
}

/// The acquisition and tolerance a caller wants decided.
#[derive(Debug, PartialEq, Eq)]
pub struct ExposureClaim {
    identity: ExposureIdentity,
    tolerance: ExposureTolerance,
}

impl ExposureClaim {
    pub const fn new(identity: ExposureIdentity, tolerance: ExposureTolerance) -> Self {
        Self {
            identity,
            tolerance,
        }
    }

    pub const fn identity(&self) -> &ExposureIdentity {
        &self.identity
    }

    pub const fn tolerance(&self) -> ExposureTolerance {
        self.tolerance
    }

    /// Decides this claim from a witness for the same acquisition.
    ///
    /// The verdict is the rule on the returned interval `[L, U]`: Accept when
    /// `-eps <= L` and `U <= eps`, Violation when `U < -eps` or `L > eps`,
    /// otherwise Unresolved. Moments give an outward `(m, t)` box by interval
    /// evaluation, which is sound but loses the dependence through `E s`.
    /// `[L, U]` is the exact range of `2m + t` over that box, cut by
    /// `m^2 <= v_hi t` when `v_hi` is given (a ball is the box
    /// `t in [0, B^2]`), rounded outward to the witness grid. The tolerance
    /// lies on that grid, so acceptance equals the decision on the exact
    /// range; a violation at an irrational endpoint may be missed by less than
    /// one grid unit.
    ///
    /// `ExposureVerdict` states what a verdict quantifies over and
    /// `ExposureRefusal::Inconsistent` which impossible words are refused.
    ///
    /// # Errors
    ///
    /// Checks, in order: the tolerance, the identity part by part (parameters,
    /// lineage, mask, rectangle, shutter, direction), the evidence words, the
    /// common denominator, then consistency.
    pub fn decide<'a>(
        &'a self,
        witness: &'a ExposureWitness,
    ) -> Result<ExposureDecision<'a>, ExposureRefusal> {
        let outcome = kernel::decide(self, witness)?;
        Ok(ExposureDecision {
            claim: self,
            witness,
            interval: outcome.interval,
            verdict: outcome.verdict,
        })
    }
}

/// Evidence bound to the acquisition its producer read.
#[derive(Debug, PartialEq, Eq)]
pub struct ExposureWitness {
    identity: ExposureIdentity,
    evidence: ExposureEvidence,
}

impl ExposureWitness {
    pub const fn new(identity: ExposureIdentity, evidence: ExposureEvidence) -> Self {
        Self { identity, evidence }
    }

    pub const fn identity(&self) -> &ExposureIdentity {
        &self.identity
    }

    pub const fn evidence(&self) -> ExposureEvidence {
        self.evidence
    }
}

/// Outward closed interval of `DeltaV`, as numerators over `2^fractional_bits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureInterval {
    fractional_bits: u32,
    lower: i128,
    upper: i128,
}

impl ExposureInterval {
    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    pub const fn lower(&self) -> i128 {
        self.lower
    }

    pub const fn upper(&self) -> i128 {
        self.upper
    }
}

/// A verdict quantifies over every source the witness words admit: every
/// square-integrable slope pair `(r, s)` on some probability space whose
/// moments lie in the enclosures. It describes the named acquisition only
/// under the producer premise that the acquisition's own slopes are such a
/// source, and it never certifies that a source exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureVerdict {
    /// `|DeltaV| <= eps` for every source the evidence admits.
    Accept,
    /// `|DeltaV| > eps` for every source the evidence admits.
    Violation,
    /// Neither rule holds on the returned interval. This includes the
    /// sub-grid band: an exact endpoint beyond the tolerance by less than one
    /// grid unit, at an irrational or off-grid value, rounds outward onto the
    /// tolerance and is not reported as a violation.
    Unresolved,
}

/// A complete decision. It borrows the claim and witness it was decided on,
/// so the verdict stays tied to those exact words without copying them.
#[derive(Debug)]
pub struct ExposureDecision<'a> {
    claim: &'a ExposureClaim,
    witness: &'a ExposureWitness,
    interval: ExposureInterval,
    verdict: ExposureVerdict,
}

impl<'a> ExposureDecision<'a> {
    pub const fn claim(&self) -> &'a ExposureClaim {
        self.claim
    }

    pub const fn witness(&self) -> &'a ExposureWitness {
        self.witness
    }

    pub const fn interval(&self) -> ExposureInterval {
        self.interval
    }

    pub const fn verdict(&self) -> ExposureVerdict {
        self.verdict
    }
}

#[cfg(test)]
mod tests;

//! Calibration of exposure thresholds across declared groups.
//!
//! Records pair committed exposure decisions with a predictor's base
//! intervals; a calibration computes a threshold from the records' scores in
//! integer words and widens fresh base intervals by it. The statistical
//! contract, what is checked, what is declared and what is claimed, is
//! documented on the exported `ExposureCalibration`.

use super::{
    CellLocalTime, EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS, ExposureDecision, ExposureIdentity,
    ExposurePart, ExposureTolerance, HorizontalObservationMask,
};
use std::fmt;

mod kernel;

/// Most groups one calibration admits.
pub const EXPOSURE_CALIBRATION_MAX_GROUPS: usize = 1 << 12;
/// Most records one calibration admits, over all groups.
pub const EXPOSURE_CALIBRATION_MAX_RECORDS: usize = 1 << 16;
/// The precision `p` of the directed masses and requirement, `2^p`.
pub const EXPOSURE_CALIBRATION_PRECISION_BITS: u32 = 62;

/// One word of a calibration input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureCalibrationWord {
    /// The precision `p`; above 62 it is refused by the kernel. Public entries
    /// always use `EXPOSURE_CALIBRATION_PRECISION_BITS`.
    Precision,
    /// A denominator exponent above 62.
    FractionalBits,
    /// An end of a base interval, admitted when `|w| < 2^62`.
    Base,
    /// An end of a reference interval.
    Reference,
    /// An outward score, admitted when below `2^62`.
    Score,
    /// A finite threshold word, admitted when below `2^62`.
    Threshold,
    /// A tolerance, admitted when `0 <= eps < 2^62`.
    Tolerance,
}

/// Refusals publish no threshold, interval or verdict. Under the contract on
/// [`ExposureCalibration`] every refusal reads as the whole line and never
/// accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureCalibrationRefusal {
    /// The level's denominator is zero.
    ZeroDenominator,
    /// The level is not below one: `n >= d`.
    Level,
    /// No calibration group.
    Empty,
    /// More than `EXPOSURE_CALIBRATION_MAX_GROUPS` groups.
    TooManyGroups,
    /// This group holds no record.
    EmptyGroup { group: usize },
    /// More than `EXPOSURE_CALIBRATION_MAX_RECORDS` records in all.
    TooManyRecords,
    /// A word lies outside its admitted range.
    Range(ExposureCalibrationWord),
    /// An interval has `lower > upper`: `Base` or `Reference`.
    Malformed(ExposureCalibrationWord),
    /// Words on different denominators `2^q`.
    Scale,
    /// A record or the fresh acquisition differs from the first record in
    /// this part of the target kind: `Mask`, `Rectangle` (spans only),
    /// `Shutter` or `Direction`.
    Kind(ExposurePart),
    /// This calibration group has no record at the prescribed index.
    ShortGroup { group: usize },
}

/// The miss level `a = numerator / denominator`; the claimed coverage is at
/// least `1 - a`. Admitted when `0 <= numerator < denominator`, so `a = 0`
/// is admitted and always gives an infinite threshold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureCalibrationLevel {
    numerator: u64,
    denominator: u64,
}

impl ExposureCalibrationLevel {
    pub fn new(numerator: u64, denominator: u64) -> Result<Self, ExposureCalibrationRefusal> {
        let level = Self {
            numerator,
            denominator,
        };
        kernel::admit_level(&level)?;
        Ok(level)
    }

    pub const fn numerator(&self) -> u64 {
        self.numerator
    }

    pub const fn denominator(&self) -> u64 {
        self.denominator
    }
}

/// Which acquisition of the fresh group the coverage claim is about. The
/// selection is part of the contract: a threshold calibrated under one says
/// nothing about another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureSelection {
    /// One acquisition drawn uniformly from the fresh group, with randomness
    /// independent of the calibration and the threshold given the fresh
    /// group. Every record of calibration group `g` weighs `1 / N_g`
    /// (equal-group pooling). The coverage is the expected covered fraction
    /// of the fresh group, not a promise for an acquisition picked after
    /// looking at the threshold.
    Uniform,
    /// The fresh group's acquisition at this position in record order. Each
    /// calibration group is reduced to its record there; a group without one
    /// is refused, never skipped. Declared: the fresh group has the position,
    /// positions mean the same rule in every group, and neither the index
    /// nor the record order is chosen from any group's records.
    Prescribed(usize),
    /// Every acquisition of the fresh group at once. Each calibration group
    /// is reduced to its largest score.
    Maximum,
}

/// A base interval `[lower, upper]` over `2^fractional_bits`, made by a
/// predictor outside this module. Admitted when `fractional_bits <= 62`,
/// both ends satisfy `|w| < 2^62` and `lower <= upper`. That the predictor
/// was fitted on data outside the calibration and fresh groups is declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureBaseInterval {
    fractional_bits: u32,
    lower: i64,
    upper: i64,
}

impl ExposureBaseInterval {
    pub fn new(
        lower: i64,
        upper: i64,
        fractional_bits: u32,
    ) -> Result<Self, ExposureCalibrationRefusal> {
        if fractional_bits > EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS {
            return Err(ExposureCalibrationRefusal::Range(
                ExposureCalibrationWord::FractionalBits,
            ));
        }
        kernel::admit_base([lower, upper])?;
        Ok(Self {
            fractional_bits,
            lower,
            upper,
        })
    }

    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    pub const fn lower(&self) -> i64 {
        self.lower
    }

    pub const fn upper(&self) -> i64 {
        self.upper
    }
}

/// The words that make two acquisitions the same target kind: the paired
/// mask, the rectangle spans, the shutter and the direction, all literal.
/// Parameters, lineage and rectangle origin are not part of the kind and may
/// vary across the population the groups sample. Spans are in torus turns, so
/// under different `k0` words equal spans are different metre rectangles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposureTargetKind {
    mask: HorizontalObservationMask,
    span_q64: [u128; 2],
    shutter: [CellLocalTime; 2],
    direction: [u64; 2],
}

impl ExposureTargetKind {
    fn of(identity: &ExposureIdentity) -> Self {
        Self {
            mask: identity.mask(),
            span_q64: identity.rectangle().span_q64(),
            shutter: identity.shutter(),
            direction: identity.direction(),
        }
    }

    /// The first part in which `identity` differs from this kind.
    fn admit(&self, identity: &ExposureIdentity) -> Result<(), ExposureCalibrationRefusal> {
        let other = Self::of(identity);
        let part = if self.mask != other.mask {
            ExposurePart::Mask
        } else if self.span_q64 != other.span_q64 {
            ExposurePart::Rectangle
        } else if self.shutter != other.shutter {
            ExposurePart::Shutter
        } else if self.direction != other.direction {
            ExposurePart::Direction
        } else {
            return Ok(());
        };
        Err(ExposureCalibrationRefusal::Kind(part))
    }

    pub const fn mask(&self) -> HorizontalObservationMask {
        self.mask
    }

    pub const fn span_q64(&self) -> [u128; 2] {
        self.span_q64
    }

    pub const fn shutter(&self) -> [CellLocalTime; 2] {
        self.shutter
    }

    pub const fn direction(&self) -> [u64; 2] {
        self.direction
    }
}

/// One calibration record: a committed decision, whose interval is the
/// reference, and the base interval for the same acquisition. It borrows the
/// decision, so the reference stays tied to the words it was decided on.
#[derive(Clone, Copy, Debug)]
pub struct ExposureCalibrationRecord<'a> {
    decision: &'a ExposureDecision<'a>,
    base: ExposureBaseInterval,
}

impl<'a> ExposureCalibrationRecord<'a> {
    /// # Errors
    ///
    /// In order: `Scale` unless the base and the decision interval share
    /// their denominator; the base words again; `Malformed(Reference)` for a
    /// reversed interval; `Range(Score)` unless the score is below `2^62`. A
    /// refusal voids the calibration attempt the record was made for: the
    /// record is never dropped (see [`ExposureCalibration`]).
    pub fn new(
        decision: &'a ExposureDecision<'a>,
        base: ExposureBaseInterval,
    ) -> Result<Self, ExposureCalibrationRefusal> {
        let record = Self { decision, base };
        record.score()?;
        Ok(record)
    }

    pub const fn decision(&self) -> &'a ExposureDecision<'a> {
        self.decision
    }

    pub const fn base(&self) -> ExposureBaseInterval {
        self.base
    }

    fn identity(&self) -> &'a ExposureIdentity {
        self.decision.claim().identity()
    }

    fn score(&self) -> Result<u64, ExposureCalibrationRefusal> {
        let reference = self.decision.interval();
        if reference.fractional_bits() != self.base.fractional_bits {
            return Err(ExposureCalibrationRefusal::Scale);
        }
        kernel::score(
            [self.base.lower, self.base.upper],
            [reference.lower(), reference.upper()],
        )
    }
}

/// A calibration threshold over the contract's denominator. Only a
/// calibration makes one, and only it applies one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureThreshold {
    word: Option<u64>,
}

impl ExposureThreshold {
    /// The least score word reaching the requirement, below `2^62`, or
    /// `None` when no word reaches it: then the calibrated interval is the
    /// whole line and every verdict is Unresolved.
    pub const fn word(&self) -> Option<u64> {
        self.word
    }
}

/// The statistical contract a threshold was computed under, stored with it:
/// a threshold is applied only through the calibration that holds both.
/// Group sizes are kept literally, one word per group, as the lineage keeps
/// its cells: they are bounded by the group limit, and a digest would let
/// distinct contracts share one record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExposureCalibrationContract {
    selection: ExposureSelection,
    level: ExposureCalibrationLevel,
    sizes: Box<[usize]>,
    kind: ExposureTargetKind,
    fractional_bits: u32,
    precision: u32,
    requirement: u128,
}

impl ExposureCalibrationContract {
    pub const fn selection(&self) -> ExposureSelection {
        self.selection
    }

    pub const fn level(&self) -> ExposureCalibrationLevel {
        self.level
    }

    /// The number `K` of calibration groups.
    pub fn groups(&self) -> usize {
        self.sizes.len()
    }

    /// Each calibration group's record count `N_g`, in group order, before
    /// any reducing selection.
    pub fn sizes(&self) -> &[usize] {
        &self.sizes
    }

    pub const fn kind(&self) -> &ExposureTargetKind {
        &self.kind
    }

    /// The denominator exponent of every score, base and tolerance word.
    pub const fn fractional_bits(&self) -> u32 {
        self.fractional_bits
    }

    /// The precision `p` of the masses and the requirement.
    pub const fn precision(&self) -> u32 {
        self.precision
    }

    /// The requirement `ceil((K + 1)(d - n) 2^p / d)` the masses were
    /// compared with. After `Prescribed` or `Maximum` every reduced group
    /// weighs `2^p`, and the threshold is the reduced score of rank
    /// `ceil(requirement / 2^p) = ceil((K + 1)(1 - a))`, infinite when that
    /// rank exceeds `K`.
    pub const fn requirement(&self) -> u128 {
        self.requirement
    }
}

/// A threshold with its contract, borrowing the groups it was computed from.
///
/// # Rule
///
/// The calibrated target is the represented history's variance correction
/// `DeltaV` of one target kind: the quantity an `ExposureDecision` encloses
/// in its interval `[L, U]`. A record pairs one committed decision with a base
/// interval `[l, u]` from a predictor outside this crate. Its score word is
/// `max(0, l - L, U - u)` with no range cut, since `DeltaV` is signed. The
/// caller partitions records into groups. From `K` groups and a miss level
/// `a = n / d` the threshold `q` is the least score word `s` with
/// `sum_g floor(c_g(s) 2^p / N_g) >= ceil((K + 1)(d - n) 2^p / d)` at
/// `p = 62`, where group `g` holds `N_g` scores (one after a reducing
/// selection), `c_g(s)` of them at most `s`; it is infinite when no word
/// reaches the requirement. Masses round down and the requirement up, with no
/// renormalization, so every word the rule accepts also meets the exact rule
/// `sum_g c_g(s) / N_g >= (K + 1)(1 - a)`. [`apply`](Self::apply) widens a
/// fresh base interval to `[l - q, u + q]`.
///
/// # Checked
///
/// Every record borrows a committed decision by construction. `calibrate`
/// checks that all records share one target kind and one denominator,
/// compared literally, every word range, the level, the group structure and
/// the prescribed index. `apply` checks only that the fresh identity has the
/// contract's kind and that its base and tolerance use the contract's
/// denominator.
///
/// # Declared
///
/// Declared by the caller, never inferred or checked:
///
/// * the `K` calibration groups and the fresh group are exchangeable as whole
///   records, sizes and within-group dependence unrestricted; the fresh group
///   is none of the calibration groups; groups were formed, and the
///   calibration groups chosen (which and how many), before and
///   independently of their records, none dropped after looking;
/// * every base interval, of the records and of the fresh acquisition, comes
///   from one predictor fitted and chosen on other groups;
/// * each reference encloses its record's `DeltaV`, which is the producer
///   premise of its decision;
/// * level, selection (with its index) and tolerance were fixed in advance
///   and independently of every group's records, calibration and fresh
///   alike, so that exchangeability holds given them. Fixing them before
///   calling `calibrate` is not enough when the choice reads any group's
///   data: an index chosen from a feature of the fresh group can make
///   coverage zero;
/// * the acquisition passed to `apply` is the one the selection names. Under
///   `Uniform` it is drawn uniformly from the fresh group with randomness
///   independent of the calibration groups and the threshold, given the
///   fresh group: a choice that depends on `q` voids the claim. Under
///   `Prescribed` it is the fresh group's acquisition at the index, and the
///   record order within every group is fixed independently of the records:
///   an order sorted by score would make the index a data-chosen acquisition.
///   Under `Maximum` it may be any of the fresh group's acquisitions, chosen
///   in any way. `apply` cannot tell: a `Uniform` threshold applied at a
///   prescribed position can cover it with probability zero;
/// * every refusal on the way to a verdict is read as the whole line and
///   never accepts: of the witnesses and decisions behind the records, of
///   `ExposureCalibrationRecord::new`, of `calibrate` (which can depend on
///   which groups calibrate, through the record limit or a short group under
///   `Prescribed`) and of `apply`. A record that cannot be made voids the
///   whole attempt; it is never dropped or replaced.
///
/// No type here records these premises, so none can be set to look checked.
///
/// # Claimed
///
/// Under those premises the named fresh acquisition's `DeltaV` (under
/// `Maximum`, every acquisition's at once) lies in `[l - q, u + q]` with
/// probability at least `1 - a`, over the calibration groups, the fresh group
/// and the selection's draw. Hence `P(Accept and |DeltaV| > eps) <= a`. The
/// probability is unconditional over refusals: it does not hold given that
/// no refusal occurred, or given the realized threshold. This crate does not
/// prove the bound; it computes the directed rule above, which its tests
/// compare with exact rational arithmetic.
///
/// Not claimed: tolerance claims (content at a confidence), which this
/// version does not issue; anything about one realized threshold; coverage
/// conditional on the absence of refusals; a joint claim for several fresh
/// groups decided with one calibration, whose events are dependent; the
/// violation fraction among accepted cases, which can reach
/// `min(1, a / P(Accept))`; violations of the tolerance; the physical sea.
///
/// `Debug` prints the contract, the threshold and the record count, never the
/// borrowed records, so its length is bounded by the group limit.
pub struct ExposureCalibration<'a> {
    groups: &'a [Vec<ExposureCalibrationRecord<'a>>],
    contract: ExposureCalibrationContract,
    threshold: ExposureThreshold,
}

impl<'a> ExposureCalibration<'a> {
    /// Calibrates the groups, records in order, under `selection` at `level`
    /// with precision `2^62`. The threshold is found by bisection over the
    /// score word domain, sort-free with 62 fixed steps.
    ///
    /// # Errors
    ///
    /// Checks, in order: the level; the group structure (no group, too many
    /// groups, the first empty group, too many records); each record in
    /// order against the first (denominator, then kind part by part) and its
    /// score words; the prescribed index against every group.
    pub fn calibrate(
        groups: &'a [Vec<ExposureCalibrationRecord<'a>>],
        selection: ExposureSelection,
        level: ExposureCalibrationLevel,
    ) -> Result<Self, ExposureCalibrationRefusal> {
        kernel::admit_level(&level)?;
        shape(groups)?;
        // `shape` admits at least one group and no empty one.
        let Some(first) = groups.first().and_then(|group| group.first()) else {
            return Err(ExposureCalibrationRefusal::Empty);
        };
        let kind = ExposureTargetKind::of(first.identity());
        let fractional_bits = first.base.fractional_bits;
        let mut scores = Vec::with_capacity(groups.len());
        for group in groups {
            let mut words = Vec::with_capacity(group.len());
            for record in group {
                if record.base.fractional_bits != fractional_bits {
                    return Err(ExposureCalibrationRefusal::Scale);
                }
                kind.admit(record.identity())?;
                words.push(record.score()?);
            }
            scores.push(words);
        }
        let slices: Vec<&[u64]> = scores.iter().map(Vec::as_slice).collect();
        let outcome = kernel::threshold(
            EXPOSURE_CALIBRATION_PRECISION_BITS,
            &level,
            selection,
            &slices,
        )?;
        Ok(Self {
            groups,
            contract: ExposureCalibrationContract {
                selection,
                level,
                sizes: groups.iter().map(Vec::len).collect(),
                kind,
                fractional_bits,
                precision: EXPOSURE_CALIBRATION_PRECISION_BITS,
                requirement: outcome.requirement,
            },
            threshold: ExposureThreshold {
                word: outcome.threshold,
            },
        })
    }

    pub const fn groups(&self) -> &'a [Vec<ExposureCalibrationRecord<'a>>] {
        self.groups
    }

    pub const fn contract(&self) -> &ExposureCalibrationContract {
        &self.contract
    }

    pub const fn threshold(&self) -> ExposureThreshold {
        self.threshold
    }

    /// Widens a fresh base interval for `identity` by the threshold and
    /// decides it at `tolerance`: Accept iff the threshold is finite,
    /// `-eps <= l - q` and `u + q <= eps`; otherwise Unresolved.
    ///
    /// Only the kind and the denominators are checked. That `identity` is a
    /// fresh acquisition from a group outside the calibration, the one the
    /// calibrated selection names, is a declared premise of the contract on
    /// [`ExposureCalibration`]; the verdict means nothing without it.
    ///
    /// # Errors
    ///
    /// Checks, in order: the identity's kind part by part, the base and the
    /// tolerance denominators against the contract, then the words. A refusal
    /// reads as the whole line and never accepts.
    pub fn apply<'c>(
        &'c self,
        identity: &'c ExposureIdentity,
        base: ExposureBaseInterval,
        tolerance: ExposureTolerance,
    ) -> Result<ExposureCalibratedDecision<'c>, ExposureCalibrationRefusal> {
        self.contract.kind.admit(identity)?;
        let bits = self.contract.fractional_bits;
        if base.fractional_bits != bits || tolerance.fractional_bits() != bits {
            return Err(ExposureCalibrationRefusal::Scale);
        }
        let applied = kernel::apply(
            [base.lower, base.upper],
            tolerance.numerator(),
            self.threshold.word,
        )?;
        Ok(ExposureCalibratedDecision {
            calibration: self,
            identity,
            base,
            tolerance,
            interval: applied
                .interval
                .map(|[lower, upper]| ExposureCalibratedInterval {
                    fractional_bits: bits,
                    lower,
                    upper,
                }),
            verdict: applied.verdict,
        })
    }
}

/// The structure checks of `calibrate`, which the kernel repeats on the
/// score slices.
fn shape(groups: &[Vec<ExposureCalibrationRecord<'_>>]) -> Result<(), ExposureCalibrationRefusal> {
    if groups.is_empty() {
        return Err(ExposureCalibrationRefusal::Empty);
    }
    if groups.len() > EXPOSURE_CALIBRATION_MAX_GROUPS {
        return Err(ExposureCalibrationRefusal::TooManyGroups);
    }
    if let Some(group) = groups.iter().position(Vec::is_empty) {
        return Err(ExposureCalibrationRefusal::EmptyGroup { group });
    }
    let total: usize = groups.iter().map(Vec::len).sum();
    if total > EXPOSURE_CALIBRATION_MAX_RECORDS {
        return Err(ExposureCalibrationRefusal::TooManyRecords);
    }
    Ok(())
}

/// The calibrated interval `[l - q, u + q]` over `2^fractional_bits`, for a
/// finite threshold `q`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExposureCalibratedInterval {
    fractional_bits: u32,
    lower: i128,
    upper: i128,
}

impl ExposureCalibratedInterval {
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

/// A calibrated verdict bounds a joint frequency only. Unlike
/// `ExposureVerdict`, which quantifies over every source a witness admits, it
/// says nothing about the one acquisition decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExposureCalibratedVerdict {
    /// `[l - q, u + q]` lies in `[-eps, eps]`. Under the premises declared on
    /// [`ExposureCalibration`], its claim gives
    /// `P(Accept and |DeltaV| > eps) <= a`, over the calibration groups and
    /// the fresh draw; this crate does not prove it. Not a bound on the risk
    /// among accepted cases.
    Accept,
    /// Not accepted, including every infinite threshold. This version issues
    /// no violation verdict.
    Unresolved,
}

/// A calibrated decision. It borrows the calibration and the fresh identity,
/// so the verdict stays tied to the contract and the words it was made on.
/// `Debug` prints the calibration's summary and this decision's words, not
/// the identity.
pub struct ExposureCalibratedDecision<'a> {
    calibration: &'a ExposureCalibration<'a>,
    identity: &'a ExposureIdentity,
    base: ExposureBaseInterval,
    tolerance: ExposureTolerance,
    interval: Option<ExposureCalibratedInterval>,
    verdict: ExposureCalibratedVerdict,
}

impl<'a> ExposureCalibratedDecision<'a> {
    pub const fn calibration(&self) -> &'a ExposureCalibration<'a> {
        self.calibration
    }

    pub const fn identity(&self) -> &'a ExposureIdentity {
        self.identity
    }

    pub const fn base(&self) -> ExposureBaseInterval {
        self.base
    }

    pub const fn tolerance(&self) -> ExposureTolerance {
        self.tolerance
    }

    /// `[l - q, u + q]`, or `None` for an infinite threshold.
    pub const fn interval(&self) -> Option<ExposureCalibratedInterval> {
        self.interval
    }

    pub const fn verdict(&self) -> ExposureCalibratedVerdict {
        self.verdict
    }
}

// Summaries: a derived `Debug` would expand every borrowed record's claim and
// witness, up to 2^16 records of 256 cells each.
impl fmt::Debug for ExposureCalibration<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExposureCalibration")
            .field("records", &self.contract.sizes.iter().sum::<usize>())
            .field("contract", &self.contract)
            .field("threshold", &self.threshold)
            .finish_non_exhaustive()
    }
}

impl fmt::Debug for ExposureCalibratedDecision<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExposureCalibratedDecision")
            .field("calibration", self.calibration)
            .field("base", &self.base)
            .field("tolerance", &self.tolerance)
            .field("interval", &self.interval)
            .field("verdict", &self.verdict)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests;

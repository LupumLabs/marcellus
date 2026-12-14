use std::fmt;

use crate::{RationalValue, ellipsoid_curl::Rational};

use super::super::reserve;
use super::{
    Basis, ChargedField, PlanarCoarseField, PlanarFineField, PlanarLoopObservationError,
    PlanarLoopObservationWitness, PlanarTimeEdgeError, PlanarWhitneyRemap, RetainedDirection, dot,
    midpoint_factors, pair, predict_loop, verify_lifted_step, word,
};
use PlanarLoopObservationError::{Allocation, Arithmetic, Tolerance};

mod kernel;

type Row = [Rational; 2];
type Gram = (Rational, Rational, Rational);
const ZERO_GRAM: Gram = (Rational::ZERO, Rational::ZERO, Rational::ZERO);

/// A chronological vacuum midpoint word and the loop readings it declares.
#[derive(Clone, Copy, Debug)]
pub struct PlanarLoopWord<'a> {
    /// Positive durations in the units of the registered original masses.
    pub durations: &'a [RationalValue],
    /// Strictly increasing counts of completed steps, including zero if requested.
    /// At least one prefix must be declared.
    pub prefixes: &'a [usize],
}

impl PlanarLoopWord<'_> {
    /// Maximum number of steps in a checked word.
    pub const MAX_STEPS: usize = 64;
}

/// Field information to retain with the original-mass coarse projection.
#[derive(Clone, Copy, Debug)]
pub enum PlanarLoopWordRetention<'a> {
    /// Retain just the coarse projection.
    CoarseOnly,
    /// Retain one linear combination of the hidden contributions to the
    /// declared signed loop readings. Supply one weight per prefix, in order.
    /// The combination must have a nonzero hidden component.
    One(&'a [RationalValue]),
    /// Retain both hidden oscillator coordinates for exact reads.
    Both,
}

impl PlanarWhitneyRemap {
    /// Prepare signed loop reads of one fixed-reference word on this annulus.
    ///
    /// The witness and midpoint Gauss charge use the same coordinates as
    /// [Self::verify_loop_observation]. At capture, one budget is checked against
    /// the original field and one squared tolerance covers the declared prefixes.
    /// Preparation can refuse exact rational intermediates outside the supported width.
    pub fn verify_loop_word(
        &self,
        schedule: PlanarLoopWord<'_>,
        midpoint_gauss: RationalValue,
        retention: PlanarLoopWordRetention<'_>,
        witness: PlanarLoopObservationWitness<'_>,
    ) -> Result<VerifiedPlanarLoopWord<'_>, PlanarLoopWordError> {
        validate_schedule(schedule, retention)?;
        let basis = Basis::verify(self, witness.projected, witness.wave)?;
        let rows = prefix_rows(schedule, &basis)?;
        let response = Response::new(rows, retention, &basis)?;
        let mut durations = reserve(schedule.durations.len()).ok_or(Allocation)?;
        durations.extend_from_slice(schedule.durations);
        let mut prefixes = reserve(schedule.prefixes.len()).ok_or(Allocation)?;
        prefixes.extend_from_slice(schedule.prefixes);
        Ok(VerifiedPlanarLoopWord {
            basis,
            durations,
            prefixes,
            midpoint_gauss,
            response,
        })
    }
}

fn validate_schedule(
    schedule: PlanarLoopWord<'_>,
    retention: PlanarLoopWordRetention<'_>,
) -> Result<(), PlanarLoopWordError> {
    let steps = schedule.durations.len();
    if steps > PlanarLoopWord::MAX_STEPS {
        return Err(PlanarLoopWordError::WordLength { steps });
    }
    for (index, duration) in schedule.durations.iter().enumerate() {
        if duration.numerator <= 0 {
            return Err(PlanarLoopWordError::NonPositiveDuration { prefix: index + 1 });
        }
    }
    if schedule.prefixes.is_empty() {
        return Err(PlanarLoopWordError::NoPrefixes);
    }
    let mut previous = None;
    for (index, &prefix) in schedule.prefixes.iter().enumerate() {
        if prefix > steps || previous.is_some_and(|prior| prior >= prefix) {
            return Err(PlanarLoopWordError::InvalidPrefix { index, prefix });
        }
        previous = Some(prefix);
    }
    if let PlanarLoopWordRetention::One(weights) = retention
        && weights.len() != schedule.prefixes.len()
    {
        return Err(PlanarLoopWordError::WeightCount {
            expected: schedule.prefixes.len(),
            actual: weights.len(),
        });
    }
    Ok(())
}

fn prefix_rows(
    schedule: PlanarLoopWord<'_>,
    basis: &Basis<'_>,
) -> Result<Vec<Row>, PlanarLoopObservationError> {
    let mut rows = reserve(schedule.prefixes.len()).ok_or(Allocation)?;
    let mut row = [basis.wave_loop, Rational::ZERO];
    if schedule.prefixes == [0] {
        rows.push(row);
        return Ok(rows);
    }
    let frequency_squared = basis
        .wave_energy
        .positive_reciprocal()
        .and_then(|inverse| basis.flux_energy.mul(inverse))
        .ok_or(Arithmetic)?;
    let mut previous = 0;
    for &prefix in schedule.prefixes {
        for &duration in &schedule.durations[previous..prefix] {
            let h = word(duration);
            let (diagonal, flux_to_wave, inverse) =
                midpoint_factors(frequency_squared, h).ok_or(Arithmetic)?;
            let wave_to_flux = h.mul(inverse).ok_or(Arithmetic)?;
            // All Cayley factors use the same generator, so the next factor
            // can be applied on the right of the original-history row.
            let (a, b) = kernel::advance_row(row[0], row[1], diagonal, flux_to_wave, wave_to_flux)
                .ok_or(Arithmetic)?;
            row = [a, b];
        }
        rows.push(row);
        previous = prefix;
    }
    Ok(rows)
}

/// Checked word data bound to the original registered annulus.
#[derive(Debug)]
pub struct VerifiedPlanarLoopWord<'mesh> {
    basis: Basis<'mesh>,
    durations: Vec<RationalValue>,
    prefixes: Vec<usize>,
    midpoint_gauss: RationalValue,
    response: Response,
}

impl<'mesh> VerifiedPlanarLoopWord<'mesh> {
    /// Capture once, with the original energy budget and the joint squared
    /// tolerance in loop units. The bound covers all declared prefixes of
    /// fields within the original energy budget that share the coarse projection,
    /// Gauss datum and retained values.
    /// Capture can refuse exact rational intermediates outside the supported width.
    pub fn capture(
        &self,
        fine: PlanarFineField<'_>,
        energy_budget: RationalValue,
        squared_tolerance: RationalValue,
    ) -> Result<CapturedPlanarLoopWord<'_, 'mesh>, PlanarLoopWordError> {
        let available = ChargedField::capture(
            &self.basis,
            fine,
            self.midpoint_gauss,
            energy_budget,
            squared_tolerance,
        )?;
        let (memory, retained_charge, gram) = self
            .response
            .capture(available.field.hidden, available.hidden_energy)
            .ok_or(Arithmetic)?;
        check_tolerance(
            &self.basis,
            available.remaining(retained_charge)?,
            word(squared_tolerance),
            gram,
        )?;
        Ok(CapturedPlanarLoopWord {
            plan: self,
            coarse: available.field.coarse,
            memory,
            squared_tolerance,
        })
    }
}

/// Coarse projection and retained information from one original fine capture.
#[derive(Debug)]
pub struct CapturedPlanarLoopWord<'plan, 'mesh> {
    plan: &'plan VerifiedPlanarLoopWord<'mesh>,
    coarse: PlanarCoarseField,
    memory: Memory<'plan>,
    squared_tolerance: RationalValue,
}

impl CapturedPlanarLoopWord<'_, '_> {
    /// Exact original-mass coarse projection at capture.
    pub const fn coarse(&self) -> &PlanarCoarseField {
        &self.coarse
    }

    /// Count of the additional captured field scalars.
    pub const fn retained_count(&self) -> usize {
        match self.memory {
            Memory::CoarseOnly => 0,
            Memory::One { .. } => 1,
            Memory::Both { .. } => 2,
        }
    }

    /// Check the lifted coarse arrival after every step, in chronological order,
    /// and return signed estimates at the declared prefixes of the original fine history.
    ///
    /// Supply one endpoint per duration, including steps with no requested read.
    /// Prefix zero uses the captured coarse projection as its coarse state.
    /// Replay can refuse exact rational intermediates or outputs outside the supported width.
    pub fn read(
        &self,
        coarse_arrivals: &[PlanarCoarseField],
    ) -> Result<PlanarLoopWordEstimates, PlanarLoopWordError> {
        self.verify_arrivals(coarse_arrivals)?;
        let basis = &self.plan.basis;
        let offset = basis.loop_offset(&self.coarse, self.plan.midpoint_gauss)?;
        let mut estimates = reserve(self.plan.prefixes.len()).ok_or(Allocation)?;
        for (index, &prefix) in self.plan.prefixes.iter().enumerate() {
            let coarse = if prefix == 0 {
                &self.coarse
            } else {
                &coarse_arrivals[prefix - 1]
            };
            let hidden = self.memory.predict(index).ok_or(Arithmetic)?;
            let value = predict_loop(basis, coarse, offset, hidden)?;
            estimates.push(PlanarLoopPrefixEstimate { prefix, value });
        }
        Ok(PlanarLoopWordEstimates {
            estimates,
            squared_error_bound: self.squared_tolerance,
        })
    }

    fn verify_arrivals(
        &self,
        coarse_arrivals: &[PlanarCoarseField],
    ) -> Result<(), PlanarLoopWordError> {
        if coarse_arrivals.len() != self.plan.durations.len() {
            return Err(PlanarLoopWordError::ArrivalCount {
                expected: self.plan.durations.len(),
                actual: coarse_arrivals.len(),
            });
        }
        if coarse_arrivals.is_empty() {
            return Ok(());
        }
        let basis = &self.plan.basis;
        let mut before = basis.inject(&self.coarse)?;
        for (index, (&duration, arrival)) in
            self.plan.durations.iter().zip(coarse_arrivals).enumerate()
        {
            let prefix = index + 1;
            let after = basis
                .inject(arrival)
                .map_err(|error| PlanarLoopWordError::Lift { prefix, error })?;
            verify_lifted_step(basis, duration, &before, &after)
                .map_err(|error| PlanarLoopWordError::Midpoint { prefix, error })?;
            before = after;
        }
        Ok(())
    }
}

/// One estimate of literal loop circulation, identified by its original prefix.
#[derive(Clone, Copy, Debug)]
pub struct PlanarLoopPrefixEstimate {
    /// Count of completed original steps.
    pub prefix: usize,
    /// Signed loop estimate in the registered physical units.
    pub value: RationalValue,
}

/// Estimates in declaration order with a single joint error certificate.
#[derive(Debug)]
pub struct PlanarLoopWordEstimates {
    estimates: Vec<PlanarLoopPrefixEstimate>,
    squared_error_bound: RationalValue,
}

impl PlanarLoopWordEstimates {
    /// Read the signed estimates at their declared prefixes.
    pub fn estimates(&self) -> &[PlanarLoopPrefixEstimate] {
        &self.estimates
    }

    /// Bound on the sum of squared errors over the declared prefixes.
    pub const fn squared_error_bound(&self) -> RationalValue {
        self.squared_error_bound
    }
}

/// Failure to prepare, capture or replay a declared loop word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlanarLoopWordError {
    /// A reference, field, budget or arithmetic check failed.
    Observation(PlanarLoopObservationError),
    /// The word exceeds the supported step count.
    WordLength {
        /// Submitted number of steps.
        steps: usize,
    },
    /// A duration is zero or negative.
    NonPositiveDuration {
        /// Prefix reached by the invalid step.
        prefix: usize,
    },
    /// The declaration has no reads.
    NoPrefixes,
    /// A prefix is out of range or fails strict ordering.
    InvalidPrefix {
        /// Position in the prefix declaration.
        index: usize,
        /// Submitted count of completed steps.
        prefix: usize,
    },
    /// The retained combination has the wrong number of weights.
    WeightCount {
        /// Number of declared reads.
        expected: usize,
        /// Number of supplied weights.
        actual: usize,
    },
    /// Replay requires one coarse arrival per declared step.
    ArrivalCount {
        /// Number of declared steps.
        expected: usize,
        /// Number of supplied arrivals.
        actual: usize,
    },
    /// A supplied coarse endpoint could not be lifted in the registered order.
    Lift {
        /// Prefix of the failing endpoint.
        prefix: usize,
        /// Shape, arithmetic or allocation failure.
        error: PlanarLoopObservationError,
    },
    /// A supplied lifted step failed the original midpoint equations.
    Midpoint {
        /// Prefix reached by the failing step.
        prefix: usize,
        /// Original midpoint replay failure.
        error: PlanarTimeEdgeError,
    },
}

impl From<PlanarLoopObservationError> for PlanarLoopWordError {
    fn from(error: PlanarLoopObservationError) -> Self {
        Self::Observation(error)
    }
}

impl fmt::Display for PlanarLoopWordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Observation(error) => error.fmt(f),
            Self::WordLength { steps } => write!(
                f,
                "loop word has {steps} steps, maximum {}",
                PlanarLoopWord::MAX_STEPS
            ),
            Self::NonPositiveDuration { prefix } => write!(
                f,
                "loop word step at prefix {prefix} needs a positive duration"
            ),
            Self::NoPrefixes => f.write_str("loop word requires at least one read"),
            Self::InvalidPrefix { index, prefix } => write!(
                f,
                "loop word prefix {prefix} at index {index} is out of range or order"
            ),
            Self::WeightCount { expected, actual } => write!(
                f,
                "loop word needs {expected} retention weights, received {actual}"
            ),
            Self::ArrivalCount { expected, actual } => write!(
                f,
                "loop word needs {expected} coarse arrivals, received {actual}"
            ),
            Self::Lift { prefix, error } => {
                write!(f, "loop word lift at prefix {prefix} failed with {error}")
            }
            Self::Midpoint { prefix, error } => write!(
                f,
                "loop word midpoint at prefix {prefix} failed with {error}"
            ),
        }
    }
}

impl std::error::Error for PlanarLoopWordError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Observation(error) | Self::Lift { error, .. } => Some(error),
            Self::Midpoint { error, .. } => Some(error),
            _ => None,
        }
    }
}

#[derive(Debug)]
enum Response {
    CoarseOnly(Gram),
    One {
        direction: RetainedDirection,
        factors: Vec<Rational>,
        gram: Gram,
    },
    Both(Vec<Row>),
}

impl Response {
    fn new(
        rows: Vec<Row>,
        retention: PlanarLoopWordRetention<'_>,
        basis: &Basis<'_>,
    ) -> Result<Self, PlanarLoopObservationError> {
        match retention {
            PlanarLoopWordRetention::CoarseOnly => {
                let gram = rows
                    .into_iter()
                    .try_fold(ZERO_GRAM, |gram, [left, right]| {
                        kernel::add_outer(gram, left, right)
                    })
                    .ok_or(Arithmetic)?;
                Ok(Self::CoarseOnly(gram))
            }
            PlanarLoopWordRetention::One(weights) => Self::one(rows, weights, basis),
            PlanarLoopWordRetention::Both => Ok(Self::Both(rows)),
        }
    }

    fn one(
        rows: Vec<Row>,
        weights: &[RationalValue],
        basis: &Basis<'_>,
    ) -> Result<Self, PlanarLoopObservationError> {
        let inverse_mass = [
            basis.wave_energy.positive_reciprocal().ok_or(Arithmetic)?,
            basis.flux_energy.positive_reciprocal().ok_or(Arithmetic)?,
        ];
        let mut combination = [Rational::ZERO; 2];
        for (&weight, row) in weights.iter().zip(&rows) {
            let weight = word(weight);
            combination[0] = row[0]
                .mul(weight)
                .and_then(|term| combination[0].add(term))
                .ok_or(Arithmetic)?;
            combination[1] = row[1]
                .mul(weight)
                .and_then(|term| combination[1].add(term))
                .ok_or(Arithmetic)?;
        }
        let direction = RetainedDirection::new(combination, inverse_mass)?;
        let mut factors = reserve(rows.len()).ok_or(Allocation)?;
        let mut gram = ZERO_GRAM;
        for row in rows {
            let factor = pair(row, combination, inverse_mass)
                .and_then(|inner| inner.mul(direction.inverse_energy))
                .ok_or(Arithmetic)?;
            let residual = [
                combination[0]
                    .mul(factor)
                    .and_then(|term| row[0].sub(term))
                    .ok_or(Arithmetic)?,
                combination[1]
                    .mul(factor)
                    .and_then(|term| row[1].sub(term))
                    .ok_or(Arithmetic)?,
            ];
            gram = kernel::add_outer(gram, residual[0], residual[1]).ok_or(Arithmetic)?;
            factors.push(factor);
        }
        Ok(Self::One {
            direction,
            factors,
            gram,
        })
    }

    fn capture(
        &self,
        hidden: Row,
        hidden_energy: Rational,
    ) -> Option<(Memory<'_>, Rational, Gram)> {
        match self {
            Self::CoarseOnly(gram) => Some((Memory::CoarseOnly, Rational::ZERO, *gram)),
            Self::One {
                direction,
                factors,
                gram,
            } => {
                let (value, charge) = direction.capture(hidden)?;
                Some((Memory::One { value, factors }, charge, *gram))
            }
            Self::Both(rows) => Some((Memory::Both { hidden, rows }, hidden_energy, ZERO_GRAM)),
        }
    }
}

#[derive(Debug)]
enum Memory<'plan> {
    CoarseOnly,
    One {
        value: Rational,
        factors: &'plan [Rational],
    },
    Both {
        hidden: Row,
        rows: &'plan [Row],
    },
}

impl Memory<'_> {
    fn predict(&self, index: usize) -> Option<Rational> {
        match self {
            Self::CoarseOnly => Some(Rational::ZERO),
            Self::One { value, factors } => factors[index].mul(*value),
            Self::Both { hidden, rows } => dot(rows[index], *hidden),
        }
    }
}

fn check_tolerance(
    basis: &Basis<'_>,
    remaining: Rational,
    squared_tolerance: Rational,
    gram: Gram,
) -> Result<(), PlanarLoopObservationError> {
    let (first, cross, second) = gram;
    if remaining.same(Rational::ZERO)
        || (first.same(Rational::ZERO) && cross.same(Rational::ZERO) && second.same(Rational::ZERO))
    {
        return Ok(());
    }
    let (left, off, right) = kernel::weighted_slack(
        basis.wave_energy,
        basis.flux_energy,
        remaining,
        squared_tolerance,
        gram,
    )
    .ok_or(Arithmetic)?;
    if !super::super::kernel::slack_psd(left, off, right).ok_or(Arithmetic)? {
        return Err(Tolerance);
    }
    Ok(())
}

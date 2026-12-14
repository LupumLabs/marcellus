//! Exact affine scores on a discrete, pre-firing schedule.

use std::num::NonZeroU32;

pub(super) const SCALE: u32 = 8;
const DIMENSION: usize = 2;
const MAX_SAMPLES: usize = 16;
const MAX_TERMS: usize = DIMENSION + 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Tick(pub u16);

/// Coefficients and offsets are measured in eighths of a guard unit.
#[derive(Debug, Clone, Copy)]
pub(super) struct Row {
    pub coefficients: [i32; DIMENSION],
    pub offset: i32,
}

impl Row {
    // Both the score and the admitted point have denominator SCALE.
    fn evaluate(self, point: [i32; DIMENSION]) -> i64 {
        let [a, b] = self.coefficients.map(i64::from);
        let [x, y] = point.map(i64::from);
        a * x + b * y + i64::from(self.offset) * i64::from(SCALE)
    }

    fn bounds_from_below(self, estimate: Self, radius: u32) -> bool {
        let difference: i64 = self
            .coefficients
            .into_iter()
            .zip(estimate.coefficients)
            .map(|(actual, estimated)| (i64::from(actual) - i64::from(estimated)).abs())
            .sum();
        i64::from(self.offset) - i64::from(estimate.offset) + i64::from(radius) >= difference
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Sample {
    pub at: Tick,
    pub row: Row,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct Term {
    pub at: Tick,
    pub weight: NonZeroU32,
    pub estimate: Row,
    pub radius: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum AdmissionError {
    SampleCount { actual: usize },
    SampleOrder { previous: Tick, at: Tick },
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum DeadlineError {
    Support { actual: usize },
    TermOrder { previous: Tick, at: Tick },
    AfterDeadline(Tick),
    UnknownSample(Tick),
    UnsoundRow(Tick),
    Inconclusive { numerator: i128, denominator: u64 },
}

/// One guard on a common frozen schedule, with strictly increasing sample times.
/// The admitted rows define the exact episode model used by this example.
#[derive(Debug, Clone, Copy)]
pub(super) struct Schedule<'rows> {
    samples: &'rows [Sample],
}

impl<'rows> Schedule<'rows> {
    pub(super) fn admit(samples: &'rows [Sample]) -> Result<Self, AdmissionError> {
        if !(1..=MAX_SAMPLES).contains(&samples.len()) {
            return Err(AdmissionError::SampleCount {
                actual: samples.len(),
            });
        }
        for pair in samples.windows(2) {
            if pair[0].at >= pair[1].at {
                return Err(AdmissionError::SampleOrder {
                    previous: pair[0].at,
                    at: pair[1].at,
                });
            }
        }
        Ok(Self { samples })
    }

    pub(super) fn certify_deadline(
        self,
        through: Tick,
        terms: &[Term],
    ) -> Result<CertifiedDeadline<'rows>, DeadlineError> {
        if !(1..=MAX_TERMS).contains(&terms.len()) {
            return Err(DeadlineError::Support {
                actual: terms.len(),
            });
        }

        let mut previous = None;
        let mut total_weight = 0_u64;
        let mut coefficients = [0_i128; DIMENSION];
        let mut offset = 0_i128;
        for term in terms {
            if let Some(last) = previous
                && last >= term.at
            {
                return Err(DeadlineError::TermOrder {
                    previous: last,
                    at: term.at,
                });
            }
            if term.at > through {
                return Err(DeadlineError::AfterDeadline(term.at));
            }
            let index = self
                .samples
                .binary_search_by_key(&term.at, |sample| sample.at)
                .map_err(|_| DeadlineError::UnknownSample(term.at))?;
            if !self.samples[index]
                .row
                .bounds_from_below(term.estimate, term.radius)
            {
                return Err(DeadlineError::UnsoundRow(term.at));
            }

            // Three u32 weights times widened i32 scores and u32 radii fit in i128.
            let weight = i128::from(term.weight.get());
            for (sum, coefficient) in coefficients.iter_mut().zip(term.estimate.coefficients) {
                *sum += weight * i128::from(coefficient);
            }
            offset += weight * (i128::from(term.estimate.offset) - i128::from(term.radius));
            total_weight += u64::from(term.weight.get());
            previous = Some(term.at);
        }

        let lower = offset - coefficients.into_iter().map(i128::abs).sum::<i128>();
        let denominator = total_weight * u64::from(SCALE);
        let numerator = u128::try_from(lower).map_err(|_| DeadlineError::Inconclusive {
            numerator: lower,
            denominator,
        })?;
        Ok(CertifiedDeadline {
            schedule: self,
            through,
            numerator,
            denominator,
        })
    }
}

/// Every point in the admitted cube has an enabled sample by this tick on the frozen schedule.
/// The margin is a lower bound on the best scheduled score for each point.
#[derive(Debug)]
pub(super) struct CertifiedDeadline<'rows> {
    schedule: Schedule<'rows>,
    through: Tick,
    numerator: u128,
    denominator: u64,
}

impl<'rows> CertifiedDeadline<'rows> {
    pub(super) fn samples(&self) -> &'rows [Sample] {
        self.schedule.samples
    }

    pub(super) fn through(&self) -> Tick {
        self.through
    }

    pub(super) fn margin(&self) -> (u128, u64) {
        (self.numerator, self.denominator)
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct OutsideCube {
    pub coordinate: usize,
    pub numerator: i32,
}

#[derive(Debug)]
enum State {
    Waiting { next: usize },
    Fired(Tick),
}

#[derive(Debug)]
pub(super) struct Episode<'rows> {
    schedule: Schedule<'rows>,
    point: [i32; DIMENSION],
    state: State,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum SampleError {
    OutOfOrder { expected: Tick, at: Tick },
    Complete,
    AlreadyFired(Tick),
}

#[derive(Debug)]
pub(super) enum Observation<'owner, 'rows> {
    Absent(Tick),
    Ready(PreparedFiring<'owner, 'rows>),
}

impl<'rows> Episode<'rows> {
    pub(super) fn new(
        schedule: Schedule<'rows>,
        point: [i32; DIMENSION],
    ) -> Result<Self, OutsideCube> {
        for (coordinate, numerator) in point.into_iter().enumerate() {
            if numerator.unsigned_abs() > SCALE {
                return Err(OutsideCube {
                    coordinate,
                    numerator,
                });
            }
        }
        Ok(Self {
            schedule,
            point,
            state: State::Waiting { next: 0 },
        })
    }

    /// Inspection cannot skip a sample. Only a strictly negative score advances the prefix.
    pub(super) fn observe(&mut self, at: Tick) -> Result<Observation<'_, 'rows>, SampleError> {
        let next = match self.state {
            State::Waiting { next } => next,
            State::Fired(first) => return Err(SampleError::AlreadyFired(first)),
        };
        let sample = self
            .schedule
            .samples
            .get(next)
            .ok_or(SampleError::Complete)?;
        if sample.at != at {
            return Err(SampleError::OutOfOrder {
                expected: sample.at,
                at,
            });
        }
        if sample.row.evaluate(self.point) < 0 {
            self.state = State::Waiting { next: next + 1 };
            Ok(Observation::Absent(at))
        } else {
            Ok(Observation::Ready(PreparedFiring { owner: self, at }))
        }
    }
}

/// Authority for the first enabled sample of this owner. Dropping it leaves the sample pending.
#[derive(Debug)]
#[must_use]
pub(super) struct PreparedFiring<'owner, 'rows> {
    owner: &'owner mut Episode<'rows>,
    at: Tick,
}

impl PreparedFiring<'_, '_> {
    pub(super) fn commit(self) -> Tick {
        self.owner.state = State::Fired(self.at);
        self.at
    }
}

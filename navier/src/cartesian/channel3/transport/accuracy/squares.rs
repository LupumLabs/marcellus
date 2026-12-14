//! Exact stage momentum squares retain the actual immutable preparation.

use super::{AccuracyRow3, PreparedChannelTransport3};
use crate::cartesian::channel3::ChannelCancellation3;
use crate::reference::{Register, quartic, quartic_squares::RowSquares};

/// Each credit admits one fixed 46-term evaluation and 132-limb exact square.
/// These credits are separate from the transport solver's row/FFT/band budget.
/// Cancellation is observed before debit; an admitted row finishes.
#[derive(Debug)]
pub struct AccuracyRowBudget3 {
    remaining: u64,
    cancellation: Option<ChannelCancellation3>,
}

impl AccuracyRowBudget3 {
    pub fn new(rows: u64) -> Self {
        Self {
            remaining: rows,
            cancellation: None,
        }
    }

    pub fn with_cancellation(rows: u64, cancellation: ChannelCancellation3) -> Self {
        Self {
            remaining: rows,
            cancellation: Some(cancellation),
        }
    }

    pub fn remaining(&self) -> u64 {
        self.remaining
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum StageMomentumSquares3Error {
    #[error("stage {stage} is outside the prepared method's {stages} stages")]
    Stage { stage: usize, stages: usize },
    #[error("cannot represent {actual} prepared stage faces in a u64 count")]
    FaceCount { actual: usize },
    #[error("cannot represent stage {stage} face cursor {face} on this platform")]
    Cursor { stage: usize, face: u64 },
    #[error("exact stage {stage} momentum inspection cancelled before face {face}")]
    Cancelled { stage: usize, face: usize },
    #[error("exact stage {stage} momentum inspection has no row credit for face {face}")]
    Work { stage: usize, face: usize },
    #[error("prepared stage {stage} could not capture face {face}")]
    Capture { stage: usize, face: usize },
    #[error("nonfinite factor at stage {stage}, face {face}, term {term}, factor {factor}")]
    Nonfinite {
        stage: usize,
        face: usize,
        term: usize,
        factor: usize,
    },
    #[error("exact stage {stage} momentum-square capacity refused face {face}")]
    Capacity { stage: usize, face: usize },
    #[error("exact stage {stage} momentum-square row count refused face {face}")]
    RowLimit { stage: usize, face: usize },
}

/// Canonical faces `0..count` for one stage of this exact prepared owner.
///
/// The private count is the sole cursor. No supplied row can be appended.
/// The numerator has units `2^-8592` and includes the captured row's factor16.
///
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedChannelTransport3;
/// fn live_prefix_blocks_commit<'s, 'a>(prepared: PreparedChannelTransport3<'s, 'a>) {
///     let prefix = prepared.stage_momentum_squares(0).unwrap();
///     let _ = prepared.commit();
///     let _ = prefix.numerator();
/// }
/// ```
#[derive(Debug)]
#[must_use = "retain the prefix to resume or finish this prepared stage"]
pub struct StageMomentumSquares3<'r, 's, 'a> {
    prepared: &'r PreparedChannelTransport3<'s, 'a>,
    stage: usize,
    sum: RowSquares,
}

/// Complete canonical face coverage for one stage, retaining its prepared owner.
///
/// Exactly `S/2^8592 = sum rowQ² = 16 sum scaledResidual²`; converting to
/// a residual norm also requires the method's sigma and the stored timestep.
/// No normalized bound, certificate or installation authority is provided.
///
/// ```compile_fail,E0505
/// use navier::cartesian::{AccuracyRowBudget3, PreparedChannelTransport3, StageMomentumSquares3Outcome};
/// fn live_sum_blocks_commit<'s, 'a>(prepared: PreparedChannelTransport3<'s, 'a>) {
///     let mut prefix = prepared.stage_momentum_squares(0).unwrap();
///     prefix.advance(usize::MAX, &mut AccuracyRowBudget3::new(u64::MAX)).unwrap();
///     let complete = match prefix.finish() {
///         StageMomentumSquares3Outcome::Complete(complete) => complete,
///         StageMomentumSquares3Outcome::Pending(_) => return,
///     };
///     let _ = prepared.commit();
///     let _ = complete.numerator();
/// }
/// ```
#[derive(Debug)]
pub struct CompleteStageMomentumSquares3<'r, 's, 'a> {
    prepared: &'r PreparedChannelTransport3<'s, 'a>,
    stage: usize,
    sum: RowSquares,
}

#[derive(Debug)]
#[must_use = "pending prefixes can resume; complete sums retain the prepared owner"]
pub enum StageMomentumSquares3Outcome<'r, 's, 'a> {
    Pending(StageMomentumSquares3<'r, 's, 'a>),
    Complete(CompleteStageMomentumSquares3<'r, 's, 'a>),
}

/// The actual admission call, with a per-stage count rather than stage*face work.
fn begin(
    prepared: &PreparedChannelTransport3<'_, '_>,
    stage: usize,
) -> Result<RowSquares, StageMomentumSquares3Error> {
    let stages = prepared.receipt.forcing.method().descriptor().stages();
    if stage >= stages {
        return Err(StageMomentumSquares3Error::Stage { stage, stages });
    }
    let actual = prepared
        .state
        .current
        .pair
        .velocity
        .operator
        .layout
        .face_count();
    let limit = match u64::try_from(actual) {
        Ok(limit) => limit,
        Err(_) => return Err(StageMomentumSquares3Error::FaceCount { actual }),
    };
    Ok(RowSquares::new(limit))
}

/// An explicit word-only conversion; the existing capture type stays unchanged.
fn arithmetic_terms(row: &AccuracyRow3) -> [quartic::Term; 46] {
    let mut terms = [quartic::Term {
        coefficient: 0,
        factors: [0; 4],
    }; 46];
    let mut index = 0;
    while index < 46 {
        terms[index] = quartic::Term {
            coefficient: row.terms[index].coefficient,
            factors: row.terms[index].factors,
        };
        index += 1;
    }
    terms
}

/// All ordinary exits return owned state, including consumed work after refusal.
struct Transition3 {
    sum: RowSquares,
    work: u64,
    result: Result<bool, StageMomentumSquares3Error>,
}

/// The runtime wrapper invokes this exact owner-reading transition. It accepts
/// no supplied row or residual. True means one canonical face was appended.
fn step_row(
    prepared: &PreparedChannelTransport3<'_, '_>,
    stage: usize,
    mut sum: RowSquares,
    mut work: u64,
    cancelled: bool,
) -> Transition3 {
    if sum.count() == sum.limit() {
        return Transition3 {
            sum,
            work,
            result: Ok(false),
        };
    }
    let cursor = sum.count();
    let face = match usize::try_from(cursor) {
        Ok(face) => face,
        Err(_) => {
            return Transition3 {
                sum,
                work,
                result: Err(StageMomentumSquares3Error::Cursor {
                    stage,
                    face: cursor,
                }),
            };
        }
    };
    if cancelled {
        return Transition3 {
            sum,
            work,
            result: Err(StageMomentumSquares3Error::Cancelled { stage, face }),
        };
    }
    if work == 0 {
        return Transition3 {
            sum,
            work,
            result: Err(StageMomentumSquares3Error::Work { stage, face }),
        };
    }
    work -= 1;
    let captured = match prepared.accuracy_row(stage, face) {
        Some(row) => row,
        None => {
            return Transition3 {
                sum,
                work,
                result: Err(StageMomentumSquares3Error::Capture { stage, face }),
            };
        }
    };
    let terms = arithmetic_terms(&captured);
    let row = match quartic::evaluate(&terms) {
        Ok(row) => row,
        Err(quartic::Error::Nonfinite { term, factor }) => {
            return Transition3 {
                sum,
                work,
                result: Err(StageMomentumSquares3Error::Nonfinite {
                    stage,
                    face,
                    term,
                    factor,
                }),
            };
        }
        Err(quartic::Error::Capacity) => {
            return Transition3 {
                sum,
                work,
                result: Err(StageMomentumSquares3Error::Capacity { stage, face }),
            };
        }
    };
    let result = match sum.push(&row) {
        Ok(()) => Ok(true),
        Err(crate::reference::quartic_squares::Error::RowLimit) => {
            Err(StageMomentumSquares3Error::RowLimit { stage, face })
        }
        Err(crate::reference::quartic_squares::Error::Capacity) => {
            Err(StageMomentumSquares3Error::Capacity { stage, face })
        }
    };
    Transition3 { sum, work, result }
}

fn complete(sum: &RowSquares) -> bool {
    sum.count() == sum.limit()
}

/// Owns every mutable arithmetic/work field while retaining the actual owner
/// as a shared input. Cancellation is sampled anew before each possible row.
fn advance_rows(
    prepared: &PreparedChannelTransport3<'_, '_>,
    stage: usize,
    mut sum: RowSquares,
    mut work: u64,
    max_rows: usize,
    cancellation: &Option<ChannelCancellation3>,
) -> Transition3 {
    let mut remaining = max_rows;
    let mut result = Ok(false);
    while remaining > 0 {
        if complete(&sum) {
            break;
        }
        let cancelled = match cancellation {
            Some(handle) => handle.is_cancelled(),
            None => false,
        };
        let transition = step_row(prepared, stage, sum, work, cancelled);
        sum = transition.sum;
        work = transition.work;
        match transition.result {
            Ok(true) => remaining -= 1,
            Ok(false) => break,
            Err(error) => {
                result = Err(error);
                break;
            }
        }
    }
    Transition3 { sum, work, result }
}

impl<'s, 'a> PreparedChannelTransport3<'s, 'a> {
    /// Starts exact inspection of one stage without consuming work.
    pub fn stage_momentum_squares(
        &self,
        stage: usize,
    ) -> Result<StageMomentumSquares3<'_, 's, 'a>, StageMomentumSquares3Error> {
        Ok(StageMomentumSquares3 {
            prepared: self,
            stage,
            sum: begin(self, stage)?,
        })
    }
}

impl<'r, 's, 'a> StageMomentumSquares3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedChannelTransport3<'s, 'a> {
        self.prepared
    }
    pub fn stage(&self) -> usize {
        self.stage
    }
    pub fn count(&self) -> u64 {
        self.sum.count()
    }
    pub fn face_count(&self) -> u64 {
        self.sum.limit()
    }
    pub fn numerator(&self) -> &Register<264> {
        self.sum.numerator()
    }

    /// Visits at most max_rows next faces. Complete and zero-quota calls are
    /// no-ops; errors retain all successful rows and any already consumed work.
    pub fn advance(
        &mut self,
        max_rows: usize,
        budget: &mut AccuracyRowBudget3,
    ) -> Result<(), StageMomentumSquares3Error> {
        let transition = advance_rows(
            self.prepared,
            self.stage,
            self.sum.clone(),
            budget.remaining,
            max_rows,
            &budget.cancellation,
        );
        self.sum = transition.sum;
        budget.remaining = transition.work;
        match transition.result {
            Ok(_) => Ok(()),
            Err(error) => Err(error),
        }
    }

    pub fn finish(self) -> StageMomentumSquares3Outcome<'r, 's, 'a> {
        if complete(&self.sum) {
            StageMomentumSquares3Outcome::Complete(CompleteStageMomentumSquares3 {
                prepared: self.prepared,
                stage: self.stage,
                sum: self.sum,
            })
        } else {
            StageMomentumSquares3Outcome::Pending(self)
        }
    }
}

impl<'r, 's, 'a> CompleteStageMomentumSquares3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedChannelTransport3<'s, 'a> {
        self.prepared
    }
    pub fn stage(&self) -> usize {
        self.stage
    }
    pub fn count(&self) -> u64 {
        self.sum.count()
    }
    pub fn face_count(&self) -> u64 {
        self.sum.limit()
    }
    pub fn numerator(&self) -> &Register<264> {
        self.sum.numerator()
    }
}

#[cfg(test)]
mod tests;

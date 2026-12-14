//! Exact squared momentum prefixes retaining the actual prepared pair.

use super::{PreparedStokes3, Stokes3Budget, Stokes3Error};
use crate::reference::{Register, squares, squares::RowSquares, triple};

mod step;

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum MomentumSquares3Error {
    #[error("cannot represent {actual} prepared momentum faces in an exact row count")]
    FaceCount { actual: usize },
    #[error("cannot represent exact momentum-square cursor {face} as a face index")]
    Cursor { face: u64 },
    #[error("exact momentum-square budget refused face {face}: {source}")]
    Budget { face: usize, source: Stokes3Error },
    #[error("exact momentum-square traversal could not capture face {face}")]
    Capture { face: usize },
    #[error("exact momentum evaluation failed at face {face}: {source}")]
    Evaluation { face: usize, source: triple::Error },
    #[error("exact momentum-square accumulation failed at face {face}: {source}")]
    Accumulation { face: usize, source: squares::Error },
}

/// An exact sum for canonical faces `0..count`, on the `2^-6444` lattice.
///
/// The count is the sole cursor. Only this pair's next face can be appended;
/// the private limit is its actual face count. No row history is retained.
///
/// ```compile_fail,E0505
/// use navier::cartesian::PreparedStokes3;
/// fn live_prefix_blocks_commit<'s, 'a>(prepared: PreparedStokes3<'s, 'a>) {
///     let prefix = prepared.momentum_squares().unwrap();
///     let _outcome = prepared.commit();
///     let _ = prefix.numerator();
/// }
/// ```
#[derive(Debug)]
#[must_use = "retain the prefix to resume or finish the prepared-pair traversal"]
pub struct MomentumSquares3<'r, 's, 'a> {
    prepared: &'r PreparedStokes3<'s, 'a>,
    sum: RowSquares,
}

/// The complete unweighted sum of squared timestep-scaled momentum rows.
///
/// Completion establishes face coverage and retains the same prepared borrow.
/// Physical weighting, error bounds and installation require separate contracts.
///
/// ```compile_fail,E0505
/// use navier::cartesian::{PreparedStokes3, Stokes3Budget, MomentumSquares3Outcome};
/// fn live_sum_blocks_commit<'s, 'a>(prepared: PreparedStokes3<'s, 'a>) {
///     let mut prefix = prepared.momentum_squares().unwrap();
///     prefix.advance(usize::MAX, &mut Stokes3Budget::new(u64::MAX)).unwrap();
///     let complete = match prefix.finish() {
///         MomentumSquares3Outcome::Complete(complete) => complete,
///         MomentumSquares3Outcome::Pending(_) => return,
///     };
///     let _outcome = prepared.commit();
///     let _ = complete.numerator();
/// }
/// ```
#[derive(Debug)]
pub struct CompleteMomentumSquares3<'r, 's, 'a> {
    prepared: &'r PreparedStokes3<'s, 'a>,
    sum: RowSquares,
}

/// Consuming completion retains an unfinished prefix without allocation.
#[derive(Debug)]
#[must_use = "pending prefixes can resume; complete sums retain the prepared pair"]
pub enum MomentumSquares3Outcome<'r, 's, 'a> {
    Pending(MomentumSquares3<'r, 's, 'a>),
    Complete(CompleteMomentumSquares3<'r, 's, 'a>),
}

impl<'s, 'a> PreparedStokes3<'s, 'a> {
    /// Starts read-only exact momentum inspection without spending work.
    pub fn momentum_squares(&self) -> Result<MomentumSquares3<'_, 's, 'a>, MomentumSquares3Error> {
        let actual = self.source().velocity().operator().grid().face_count();
        let limit =
            u64::try_from(actual).map_err(|_| MomentumSquares3Error::FaceCount { actual })?;
        Ok(MomentumSquares3 {
            prepared: self,
            sum: RowSquares::new(limit),
        })
    }
}

impl<'r, 's, 'a> MomentumSquares3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedStokes3<'s, 'a> {
        self.prepared
    }

    pub fn count(&self) -> u64 {
        self.sum.count()
    }

    pub fn face_count(&self) -> u64 {
        self.sum.limit()
    }

    pub fn numerator(&self) -> &Register<198> {
        self.sum.numerator()
    }

    /// Processes at most `max_rows` next faces, retaining every successful prefix.
    ///
    /// One credit is debited before each capture/evaluate/square operation.
    /// Cancellation is checked only before debit; a started row finishes.
    /// Refusal retains earlier successes and spent work. Completion and a zero
    /// quota are no-ops. Inspection does not change the preparation receipt.
    pub fn advance(
        &mut self,
        max_rows: usize,
        budget: &mut Stokes3Budget,
    ) -> Result<(), MomentumSquares3Error> {
        let mut remaining = max_rows;
        loop {
            let face = match step::next_face(&self.sum, remaining) {
                Ok(Some(face)) => face,
                Ok(None) => return Ok(()),
                Err(error) => return Err(MomentumSquares3Error::Cursor { face: error.face }),
            };
            let cancelled = budget.observe_cancellation();
            let operator = self.prepared.source.current.velocity.operator;
            // These frozen references and timestep copy have no effects.
            // The step reads selected field words only after its debit.
            let fields = self.prepared.momentum_fields();
            match step::step_row(
                &operator.grid,
                &fields,
                face,
                cancelled,
                &mut budget.remaining,
                &mut self.sum,
            ) {
                Ok(()) => remaining -= 1,
                Err(step::StepError::Budget(error)) => {
                    let source = match error {
                        super::work::DebitError::Cancelled => Stokes3Error::Cancelled,
                        super::work::DebitError::Work => Stokes3Error::Work,
                    };
                    return Err(MomentumSquares3Error::Budget { face, source });
                }
                Err(step::StepError::Capture) => {
                    return Err(MomentumSquares3Error::Capture { face });
                }
                Err(step::StepError::Evaluation(source)) => {
                    return Err(MomentumSquares3Error::Evaluation { face, source });
                }
                Err(step::StepError::Accumulation(source)) => {
                    return Err(MomentumSquares3Error::Accumulation { face, source });
                }
            }
        }
    }

    pub fn finish(self) -> MomentumSquares3Outcome<'r, 's, 'a> {
        if self.sum.count() == self.sum.limit() {
            MomentumSquares3Outcome::Complete(CompleteMomentumSquares3 {
                prepared: self.prepared,
                sum: self.sum,
            })
        } else {
            MomentumSquares3Outcome::Pending(self)
        }
    }
}

impl<'r, 's, 'a> CompleteMomentumSquares3<'r, 's, 'a> {
    pub fn prepared(&self) -> &'r PreparedStokes3<'s, 'a> {
        self.prepared
    }

    pub fn count(&self) -> u64 {
        self.sum.count()
    }

    pub fn face_count(&self) -> u64 {
        self.sum.limit()
    }

    pub fn numerator(&self) -> &Register<198> {
        self.sum.numerator()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cartesian::{
        Grid3, GridLimits, PeriodicStokes3, Stokes3Cancellation, Stokes3Limits, StokesState3,
    };

    fn operator() -> PeriodicStokes3 {
        let grid = Grid3::new(
            [3; 3],
            [1.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        PeriodicStokes3::new(grid, 0.25).unwrap()
    }

    fn prepare<'s, 'a>(
        op: &'a PeriodicStokes3,
        state: &'s mut StokesState3<'a>,
    ) -> PreparedStokes3<'s, 'a> {
        state
            .prepare(
                op.force(vec![0.0; 81]).unwrap(),
                0.1,
                Stokes3Limits {
                    workspace_values: 8192,
                    momentum: 1e-8,
                    divergence: 1e-8,
                    velocity_imaginary: 1e-8,
                    pressure_imaginary: 1e-8,
                    work_balance: 1e-8,
                },
                &mut Stokes3Budget::new(100_000),
            )
            .unwrap()
    }

    #[test]
    fn reached_nonfinite_refusal_and_retry_keep_prefix_and_spent_debits() {
        let op = operator();
        let mut state = op.state(vec![0.0; 81], vec![0.0; 27], 0.0).unwrap();
        let mut prepared = prepare(&op, &mut state);
        // Safe construction admits finite forcing; exercise a defensive
        // boundary without granting public mutation of the prepared pair.
        prepared.receipt.force.values[0] = 1.0;
        prepared.receipt.force.values[3] = f64::NAN;
        let mut prefix = prepared.momentum_squares().unwrap();
        let mut allowance = Stokes3Budget::new(5);
        prefix.advance(3, &mut allowance).unwrap();
        let before = prefix.sum.clone();
        assert_ne!(prefix.numerator(), &Register::ZERO);
        for remaining in [1, 0] {
            assert!(matches!(
                prefix.advance(1, &mut allowance),
                Err(MomentumSquares3Error::Evaluation {
                    face: 3,
                    source: triple::Error::Nonfinite {
                        term: 16,
                        factor: 2
                    },
                })
            ));
            assert_eq!(prefix.sum, before);
            assert_eq!(allowance.remaining(), remaining);
        }
        assert!(matches!(
            prefix.advance(1, &mut allowance),
            Err(MomentumSquares3Error::Budget {
                face: 3,
                source: Stokes3Error::Work,
            })
        ));
        assert_eq!(prefix.sum, before);
        assert_eq!(allowance.remaining(), 0);
        assert_eq!(prefix.count(), 3);
        assert_eq!(prefix.face_count(), 81);
        assert!(std::ptr::eq(prefix.prepared(), &prepared));
        assert!(matches!(
            prefix.finish(),
            MomentumSquares3Outcome::Pending(_)
        ));
    }

    #[test]
    fn cancellation_after_committed_rows_retains_prefix_and_unspent_allowance() {
        let op = operator();
        let mut state = op.state(vec![0.0; 81], vec![0.0; 27], 0.0).unwrap();
        let prepared = prepare(&op, &mut state);
        let mut prefix = prepared.momentum_squares().unwrap();
        let cancellation = Stokes3Cancellation::default();
        let mut allowance = Stokes3Budget::with_cancellation(5, cancellation.clone());
        prefix.advance(3, &mut allowance).unwrap();
        let before = prefix.sum.clone();
        assert_eq!(allowance.remaining(), 2);
        cancellation.cancel();
        assert!(matches!(
            prefix.advance(1, &mut allowance),
            Err(MomentumSquares3Error::Budget {
                face: 3,
                source: Stokes3Error::Cancelled,
            })
        ));
        assert_eq!(prefix.sum, before);
        assert_eq!(allowance.remaining(), 2);
        assert!(std::ptr::eq(prefix.prepared(), &prepared));
    }

    #[test]
    fn one_row_capture_refusal_follows_debit_and_budget_refusal_precedes_capture() {
        let op = operator();
        let mut state = op.state(vec![0.0; 81], vec![0.0; 27], 0.0).unwrap();
        let prepared = prepare(&op, &mut state);
        let fields = prepared.momentum_fields();
        let face = op.grid().face_count();
        let mut sum = RowSquares::new(face as u64);
        let row = prepared.momentum_row(0).unwrap();
        sum.push(&row.evaluate().unwrap()).unwrap();
        let before = sum.clone();

        let mut no_credit = 0;
        assert_eq!(
            step::step_row(op.grid(), &fields, face, false, &mut no_credit, &mut sum),
            Err(step::StepError::Budget(
                super::super::work::DebitError::Work
            ))
        );
        assert_eq!(sum, before);
        assert_eq!(no_credit, 0);

        let mut credit = 1;
        assert_eq!(
            step::step_row(op.grid(), &fields, face, true, &mut credit, &mut sum),
            Err(step::StepError::Budget(
                super::super::work::DebitError::Cancelled
            ))
        );
        assert_eq!(sum, before);
        assert_eq!(credit, 1);
        assert_eq!(
            step::step_row(op.grid(), &fields, face, false, &mut credit, &mut sum),
            Err(step::StepError::Capture)
        );
        assert_eq!(sum, before);
        assert_eq!(credit, 0);
    }

    #[test]
    fn prepared_budget_cancellation_precedes_zero_count_and_no_funds() {
        let cancellation = Stokes3Cancellation::default();
        cancellation.cancel();
        let mut allowance = Stokes3Budget::with_cancellation(0, cancellation);
        assert_eq!(allowance.charge(0), Err(Stokes3Error::Cancelled));
        assert_eq!(allowance.charge(1), Err(Stokes3Error::Cancelled));
        assert_eq!(allowance.remaining(), 0);
        let mut empty = Stokes3Budget::new(0);
        assert_eq!(empty.charge(0), Ok(()));
        assert_eq!(empty.charge(1), Err(Stokes3Error::Work));
        assert_eq!(empty.remaining(), 0);
    }
}

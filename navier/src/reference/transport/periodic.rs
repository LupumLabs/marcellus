//! Bounded periodic assembly retaining native face order and rounded words.

pub mod audit;

use super::{FaceOverflow, face};
use crate::reference::operations::FiniteBinary64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Rate {
    Right,
    Left,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InputError {
    Dimension { actual: usize },
    NegativeRate { rate: Rate },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Overflow {
    pub face: usize,
    pub stage: FaceOverflow,
}

/// An immutable finite source with nonnegative rates and 3..=64 cells.
#[derive(Debug)]
pub struct Periodic<'a> {
    source: &'a [FiniteBinary64],
    right_rate: FiniteBinary64,
    left_rate: FiniteBinary64,
}

/// Finite results become observable only after every face succeeds.
#[derive(Debug)]
pub struct Derivative {
    values: [FiniteBinary64; 64],
    cells: usize,
}

impl Derivative {
    pub fn values(&self) -> &[FiniteBinary64] {
        &self.values[..self.cells]
    }
}

impl<'a> Periodic<'a> {
    #[allow(clippy::manual_range_contains)] // Keep admission inside checked scalar lowering.
    pub fn new(
        source: &'a [FiniteBinary64],
        right_rate: FiniteBinary64,
        left_rate: FiniteBinary64,
    ) -> Result<Self, InputError> {
        let cells = source.len();
        if cells < 3 || cells > 64 {
            return Err(InputError::Dimension { actual: cells });
        }
        if right_rate.is_negative() {
            return Err(InputError::NegativeRate { rate: Rate::Right });
        }
        if left_rate.is_negative() {
            return Err(InputError::NegativeRate { rate: Rate::Left });
        }
        Ok(Self {
            source,
            right_rate,
            left_rate,
        })
    }

    /// Reserves an audit before assembly; every subsequent refusal retains the debit.
    pub fn evaluate_audited(
        &self,
        budget: &mut crate::reference::rhs::AuditBudget,
    ) -> Result<audit::AuditedDerivative, audit::AuditedError> {
        audit::evaluate(self.source, self.right_rate, self.left_rate, budget)
    }

    /// Assesses a candidate using an integer reference reconstruction.
    ///
    /// Successful work costs two RHS audits and one endpoint audit. Refusals
    /// retain every debit already made. The report owns all captured words.
    pub fn assess_endpoint(
        &self,
        candidate: &[u64],
        duration: crate::reference::duration::Duration,
        limit: audit::EndpointLimit,
        rhs_budget: &mut crate::reference::rhs::AuditBudget,
        endpoint_budget: &mut audit::EndpointBudget,
    ) -> Result<audit::EndpointReport, audit::EndpointAuditError> {
        audit::assess_endpoint(
            self,
            candidate,
            duration,
            limit,
            rhs_budget,
            endpoint_budget,
        )
    }

    /// Starts every accumulator at positive zero and commits each face locally.
    ///
    /// The first overflow drops the entire private buffer. This reference does
    /// not execute native floating arithmetic or install simulation state.
    pub fn evaluate(&self) -> Result<Derivative, Overflow> {
        assemble(self.source, self.right_rate, self.left_rate)
    }
}

fn assemble(
    source: &[FiniteBinary64],
    right_rate: FiniteBinary64,
    left_rate: FiniteBinary64,
) -> Result<Derivative, Overflow> {
    let cells = source.len();
    let mut values = [FiniteBinary64::ZERO; 64];
    let mut cell = 0;
    while cell < cells {
        let next = (cell + 1) % cells;
        let update = match face(
            right_rate,
            left_rate,
            source[cell],
            source[next],
            values[cell],
            values[next],
        ) {
            Ok(update) => update,
            Err(stage) => return Err(Overflow { face: cell, stage }),
        };
        values[cell] = update.left();
        values[next] = update.right();
        cell += 1;
    }
    Ok(Derivative { values, cells })
}

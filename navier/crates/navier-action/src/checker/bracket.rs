//! Pairing of certified dual lower bounds and primal upper bounds into exact
//! `[lower, upper]` action brackets.

use core::convert::Infallible;

use navier_core::{BudgetExceeded, CanonicalId, Checked, Verdict, WorkBudget, WorkMeter};
use num_rational::BigRational;
use num_traits::{Signed, ToPrimitive, Zero};
use thiserror::Error;

use crate::poly::{cmp_canonical_rational, eq_canonical_rational, rational_words};

use super::{CertifiedLowerBound, CertifiedUpperBound};

/// Errors combining certified lower and upper bounds into a [`CertifiedBracket`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ActionError {
    #[error("lower and upper certificates do not bind the same canonical SlabModel")]
    ModelMismatch,
    #[error("certified lower bound exceeds certified upper bound")]
    InvertedBracket,
    #[error("work budget exhausted while pairing bracket: {0}")]
    Budget(#[from] BudgetExceeded),
}

/// Exact certified `[lower, upper]` bracket for a single canonical
/// [`crate::model::SlabModel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedBracket {
    lower: CertifiedLowerBound,
    upper: CertifiedUpperBound,
}

impl CertifiedBracket {
    /// Conservative read-word cost for pairing `lower` and `upper` (model-identity
    /// byte comparison plus quadratic rational cross-multiplication for `price <= action`).
    pub fn pair_work(lower: &CertifiedLowerBound, upper: &CertifiedUpperBound) -> u64 {
        let id_words = (lower.model_id().as_bytes().len() as u64)
            .div_ceil(8)
            .saturating_add((upper.model_id().as_bytes().len() as u64).div_ceil(8))
            .max(1);
        let cmp_w = rational_words(lower.price()).saturating_add(rational_words(upper.action()));
        id_words.saturating_add(cmp_w.saturating_mul(cmp_w))
    }

    /// Pairs a certified lower bound and upper bound after verifying identity match
    /// and `lower <= upper`.
    pub fn new(
        lower: CertifiedLowerBound,
        upper: CertifiedUpperBound,
    ) -> Result<Self, ActionError> {
        if lower.model_id() != upper.model_id() {
            return Err(ActionError::ModelMismatch);
        }
        if cmp_canonical_rational(lower.price(), upper.action()).is_gt() {
            return Err(ActionError::InvertedBracket);
        }
        Ok(Self { lower, upper })
    }

    /// Pairs a certified lower bound and upper bound under `budget`, reserving
    /// identity and cross-multiplication comparison work BEFORE comparing.
    pub fn new_metered(
        lower: CertifiedLowerBound,
        upper: CertifiedUpperBound,
        budget: WorkBudget,
    ) -> Checked<Self, Infallible, Infallible, ActionError> {
        let mut meter = WorkMeter::new(budget);
        let work = Self::pair_work(&lower, &upper);
        let verdict = match meter.charge_read_words(work) {
            Err(b) => Verdict::Refused(ActionError::Budget(b)),
            Ok(()) => match Self::new(lower, upper) {
                Ok(bracket) => Verdict::Certified(bracket),
                Err(err) => Verdict::Refused(err),
            },
        };
        Checked::new(verdict, meter.used())
    }

    /// Canonical model identity shared by both bounds.
    pub fn model_id(&self) -> &CanonicalId {
        self.lower.model_id()
    }

    /// Exact certified lower bound.
    pub fn lower(&self) -> &CertifiedLowerBound {
        &self.lower
    }

    /// Exact certified upper bound.
    pub fn upper(&self) -> &CertifiedUpperBound {
        &self.upper
    }

    /// Exact rational width `upper - lower >= 0`.
    pub fn absolute_gap(&self) -> BigRational {
        self.upper.action() - self.lower.price()
    }

    /// Exact rational relative gap `(upper - lower) / upper`.
    ///
    /// Returns `Some(0)` for an exact bracket (including `[0, 0]`), and `None`
    /// when the bracket has positive width with `upper <= 0` so a relative ratio
    /// is undefined.
    pub fn relative_gap(&self) -> Option<BigRational> {
        if self.is_exact() {
            Some(BigRational::zero())
        } else if self.upper.action().is_positive() {
            Some(self.absolute_gap() / self.upper.action())
        } else {
            None
        }
    }

    /// Exact rational relative gap `(upper - lower) / lower` referenced to the
    /// certified lower bound.
    ///
    /// Returns `Some((upper - lower) / lower)` iff `lower > 0`, and `None`
    /// whenever `lower <= 0` (including `[0, 0]`) so division by a non-positive
    /// lower bound is never performed.
    pub fn relative_gap_vs_lower(&self) -> Option<BigRational> {
        if self.lower.price().is_positive() {
            Some(self.absolute_gap() / self.lower.price())
        } else {
            None
        }
    }

    /// Returns `true` iff the lower and upper bounds coincide identically.
    pub fn is_exact(&self) -> bool {
        eq_canonical_rational(self.lower.price(), self.upper.action())
    }

    /// Diagnostic `f64` summary `(lower, upper, rel_gap)` for display only.
    /// `rel_gap` is `None` when [`Self::relative_gap`] is undefined.
    pub fn display_f64(&self) -> (f64, f64, Option<f64>) {
        (
            self.lower.price().to_f64().unwrap_or(f64::NAN),
            self.upper.action().to_f64().unwrap_or(f64::NAN),
            self.relative_gap().map(|g| g.to_f64().unwrap_or(f64::NAN)),
        )
    }
}

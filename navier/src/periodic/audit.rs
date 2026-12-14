//! Native RHS results and immutable snapshots of their exact audit inputs.

use super::PeriodicTransport;
use crate::{
    NumericalError,
    reference::{
        Register,
        rhs::{AuditBudget, AuditError, Words},
    },
};

#[derive(Debug, thiserror::Error)]
pub enum AuditedRhsError {
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    #[error(transparent)]
    Audit(#[from] AuditError),
}

/// Owns the actual source, derivative and rate words used by one RHS audit.
///
/// The exact L1 discrepancy is `numerator / 2^2148`. This grants no tolerance
/// approval, installation authority or bound against unrounded physical rates.
#[derive(Debug)]
pub struct RhsAudit {
    source: [u64; 64],
    derivative: [u64; 64],
    cells: usize,
    right_rate: u64,
    left_rate: u64,
    numerator: Register<66>,
}

impl RhsAudit {
    pub fn words(&self) -> Words<'_> {
        Words {
            source: &self.source[..self.cells],
            derivative: &self.derivative[..self.cells],
            right_rate: self.right_rate,
            left_rate: self.left_rate,
        }
    }

    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }
}

/// The returned derivative stays paired with its immutable audit until consumed.
#[derive(Debug)]
pub struct AuditedRhs {
    values: Vec<f64>,
    audit: RhsAudit,
}

impl AuditedRhs {
    pub fn values(&self) -> &[f64] {
        &self.values
    }

    pub fn audit(&self) -> &RhsAudit {
        &self.audit
    }

    /// The report continues to describe its captured words after separation.
    pub fn into_parts(self) -> (Vec<f64>, RhsAudit) {
        (self.values, self.audit)
    }
}

impl PeriodicTransport {
    /// Evaluates the existing RHS once, then audits its actual returned words.
    ///
    /// Charges before dimension and native validation. Every ordinary refusal
    /// after reservation spends one credit. Bounds the grid before native work;
    /// the native RHS retains its existing allocation behavior. No physical
    /// state is installed and no positive discrepancy is automatically refused.
    pub fn rhs_audited(
        &self,
        source: &[f64],
        budget: &mut AuditBudget,
    ) -> Result<AuditedRhs, AuditedRhsError> {
        let attempt = budget.charge()?;
        if self.cells > 64 {
            return Err(AuditError::Dimension { actual: self.cells }.into());
        }
        let values = self.rhs(source)?;
        let mut source_words = [0; 64];
        let mut derivative_words = [0; 64];
        for cell in 0..self.cells {
            source_words[cell] = source[cell].to_bits();
            derivative_words[cell] = values[cell].to_bits();
        }
        let right_rate = self.right_rate.to_bits();
        let left_rate = self.left_rate.to_bits();
        let residual = attempt.evaluate(Words {
            source: &source_words[..self.cells],
            derivative: &derivative_words[..self.cells],
            right_rate,
            left_rate,
        })?;
        let numerator = residual.numerator().clone();
        let audit = RhsAudit {
            source: source_words,
            derivative: derivative_words,
            cells: self.cells,
            right_rate,
            left_rate,
            numerator,
        };
        Ok(AuditedRhs { values, audit })
    }
}

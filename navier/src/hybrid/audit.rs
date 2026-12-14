//! Owned word acquisition for the exact candidate behind a release capability.

use super::{Acceptance, HybridError, Particle, PreparedRelease, Simulation, State};
use crate::reference::{
    Register,
    release::audit::{AuditBudget, AuditError, Words},
};

#[derive(Debug, thiserror::Error)]
pub enum AuditedReleaseError {
    #[error(transparent)]
    Preparation(#[from] HybridError),
    #[error(transparent)]
    Audit(#[from] AuditError),
}

struct Snapshot {
    source: [u64; 64],
    candidate: [u64; 64],
    cells: usize,
    length: u64,
    position: u64,
    stock: u64,
}

impl Snapshot {
    #[allow(clippy::manual_range_contains)] // Keep admission inside checked scalar lowering.
    fn capture(
        source: &[f64],
        candidate: &[f64],
        length: f64,
        particle: Option<Particle>,
    ) -> Result<Self, AuditedReleaseError> {
        let cells = source.len();
        if cells < 3 || cells > 64 {
            return Err(AuditError::Dimension { actual: cells }.into());
        }
        let candidate_cells = candidate.len();
        if candidate_cells != cells {
            return Err(AuditError::Shape {
                source_cells: cells,
                candidate_cells,
            }
            .into());
        }
        let particle = match particle {
            Some(particle) => particle,
            None => return Err(HybridError::NoParticle.into()),
        };
        let mut snapshot = Self {
            source: [0; 64],
            candidate: [0; 64],
            cells,
            length: length.to_bits(),
            position: particle.position.to_bits(),
            stock: particle.salt_amount.to_bits(),
        };
        for cell in 0..cells {
            snapshot.source[cell] = source[cell].to_bits();
            snapshot.candidate[cell] = candidate[cell].to_bits();
        }
        Ok(snapshot)
    }

    fn words(&self) -> Words<'_> {
        Words {
            source: &self.source[..self.cells],
            candidate: &self.candidate[..self.cells],
            length: self.length,
            position: self.position,
            stock: self.stock,
        }
    }
}

/// Exact discrepancy and the native words used to compute it.
///
/// The distance is `numerator / (2^1074 * scaled_length)`. This report owns its
/// snapshots and grants no commit capability or tolerance-based acceptance.
pub struct ReleaseAudit {
    snapshot: Snapshot,
    scaled_length: Register<33>,
    numerator: Register<66>,
}

impl ReleaseAudit {
    pub fn words(&self) -> Words<'_> {
        self.snapshot.words()
    }

    pub fn scaled_length(&self) -> &Register<33> {
        &self.scaled_length
    }

    pub fn numerator(&self) -> &Register<66> {
        &self.numerator
    }
}

/// The audited candidate and its sole release capability remain inseparable.
/// Dropping this value cancels installation without refunding audit work.
///
/// ```compile_fail
/// fn replace(pending: &mut navier::hybrid::PreparedAuditedRelease<'_>) {
///     pending.candidate().dissolved()[0] = 0.0;
/// }
/// ```
pub struct PreparedAuditedRelease<'a> {
    prepared: PreparedRelease<'a>,
    audit: ReleaseAudit,
}

impl PreparedAuditedRelease<'_> {
    pub fn candidate(&self) -> &State {
        self.prepared.candidate()
    }

    pub fn audit(&self) -> &ReleaseAudit {
        &self.audit
    }

    /// Installs the same candidate whose words the returned audit retains.
    pub fn commit(self) -> (State, Acceptance, ReleaseAudit) {
        let (retired, acceptance) = self.prepared.commit();
        (retired, acceptance, self.audit)
    }
}

impl Simulation {
    /// Prepares, audits and installs one release under the measured policy.
    ///
    /// Refusal preserves the live state and firing allowance. Audit work stays
    /// charged when acquisition has begun.
    #[allow(clippy::question_mark)] // Retain the returned mutable owner in lowering.
    pub fn release_audited(
        &mut self,
        budget: &mut AuditBudget,
    ) -> Result<(State, Acceptance, ReleaseAudit), AuditedReleaseError> {
        let prepared = match self.prepare_release_audited(budget) {
            Ok(prepared) => prepared,
            Err(error) => return Err(error),
        };
        Ok(prepared.commit())
    }

    /// Prepares under the existing measured policy, then audits the exact candidate.
    ///
    /// Preparation refusal spends no audit credit. Once prepared, exhaustion
    /// precedes snapshot validation; every other audit refusal spends one credit.
    /// Audit acquisition uses fixed storage for 64 cells without heap allocation.
    /// Native preparation retains its existing allocation behavior.
    #[allow(clippy::question_mark)] // Keep the prepared owner explicit in checked lowering.
    pub fn prepare_release_audited(
        &mut self,
        budget: &mut AuditBudget,
    ) -> Result<PreparedAuditedRelease<'_>, AuditedReleaseError> {
        let length = self.model.length();
        let prepared = match self.prepare_release() {
            Ok(prepared) => prepared,
            Err(error) => return Err(AuditedReleaseError::Preparation(error)),
        };
        audit_prepared(prepared, length, budget)
    }
}

#[allow(clippy::question_mark)] // Aeneas needs explicit backward owners on refusal.
fn audit_prepared<'a>(
    prepared: PreparedRelease<'a>,
    length: f64,
    budget: &mut AuditBudget,
) -> Result<PreparedAuditedRelease<'a>, AuditedReleaseError> {
    let attempt = match budget.charge() {
        Ok(attempt) => attempt,
        Err(error) => return Err(AuditedReleaseError::Audit(error)),
    };
    let snapshot = match Snapshot::capture(
        &prepared.state.dissolved,
        &prepared.candidate.dissolved,
        length,
        prepared.state.particle,
    ) {
        Ok(snapshot) => snapshot,
        Err(error) => return Err(error),
    };
    let residual = match attempt.evaluate(snapshot.words()) {
        Ok(residual) => residual,
        Err(error) => return Err(AuditedReleaseError::Audit(error)),
    };
    let scaled_length = residual.scaled_length().clone();
    let numerator = residual.numerator().clone();
    Ok(PreparedAuditedRelease {
        prepared,
        audit: ReleaseAudit {
            snapshot,
            scaled_length,
            numerator,
        },
    })
}

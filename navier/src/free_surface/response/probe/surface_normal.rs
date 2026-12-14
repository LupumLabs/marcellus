//! Authenticated surface-only endpoint coefficient query. No spatial phase sum.
use super::*;

pub const PROBE_SURFACE_NORMAL_WORK: u64 = PROBE_COMMIT_WORK + SURFACE_NORMAL_WORK_BOUND;

/// A refusal of this surface-only observation, without changing the probe cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeSurfaceNormalRefusal {
    History,
    Depth,
    Terms(SurfaceNormalRefusal),
    Budget,
    Cancelled,
}

/// Exact one-mode/phase surface coefficients attached to an actual committed cell.
/// The retained horizontal site is provenance; no Fourier phase has been applied.
#[derive(Debug)]
pub struct ProbeSurfaceNormalTerms<'r, 'o> {
    cell: &'r ProbedCell<'o>,
    location: ProbeLocation,
    instant: ProbeInstant,
    terms: SurfaceNormalTerms<'r, 'o>,
}

impl<'r, 'o> ProbeSurfaceNormalTerms<'r, 'o> {
    pub const fn cell(&self) -> &'r ProbedCell<'o> {
        self.cell
    }
    pub const fn location(&self) -> ProbeLocation {
        self.location
    }
    pub const fn instant(&self) -> ProbeInstant {
        self.instant
    }
    pub const fn terms(&self) -> &SurfaceNormalTerms<'r, 'o> {
        &self.terms
    }
}

impl<'o> ResponseProbe<'o> {
    /// Authenticates the current actual commit and r=1 site before debiting work.
    /// This query neither follows a new commit nor installs any state.
    ///
    /// ```compile_fail
    /// use navier::free_surface::response::*;
    /// fn consume_borrowed_cell(probe: &ResponseProbe<'_>, cell: ProbedCell<'_>, budget: &mut Budget) {
    ///     let terms = probe.surface_normal_terms(
    ///         &cell, 0, 0, SurfaceNormalSide::EndLeft, budget).unwrap();
    ///     let receipt = cell.into_receipt();
    ///     let _ = terms.terms().normal_defect_coefficient();
    /// }
    /// ```
    pub fn surface_normal_terms<'r>(
        &self,
        cell: &'r ProbedCell<'o>,
        mode: usize,
        phase: usize,
        side: SurfaceNormalSide,
        budget: &mut Budget,
    ) -> Result<ProbeSurfaceNormalTerms<'r, 'o>, ProbeSurfaceNormalRefusal> {
        if !self.matches_cell(cell) {
            return Err(ProbeSurfaceNormalRefusal::History);
        }
        if self.location.depth.bits() != 0x3ff0_0000_0000_0000 {
            return Err(ProbeSurfaceNormalRefusal::Depth);
        }
        if mode >= MODES {
            return Err(ProbeSurfaceNormalRefusal::Terms(SurfaceNormalRefusal::Mode));
        }
        if phase >= 2 {
            return Err(ProbeSurfaceNormalRefusal::Terms(
                SurfaceNormalRefusal::Phase,
            ));
        }
        match budget.charge_core(PROBE_SURFACE_NORMAL_WORK) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(ProbeSurfaceNormalRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => return Err(ProbeSurfaceNormalRefusal::Cancelled),
        }
        let mut exact_budget = Budget {
            remaining: SURFACE_NORMAL_WORK_BOUND,
            cancellation: budget.cancellation.clone(),
        };
        let terms = cell
            .receipt
            .surface_normal_terms(mode, phase, side, &mut exact_budget)
            .map_err(ProbeSurfaceNormalRefusal::Terms)?;
        let instant = ProbeInstant {
            start: cell.receipt.start.to_bits(),
            duration: cell.receipt.duration.to_bits(),
            stage_times: cell.receipt.stage_times.map(f64::to_bits),
            theta: side.theta_bits(),
            temporal: cell.receipt.method.descriptor(),
            side: side.probe_side(),
        };
        Ok(ProbeSurfaceNormalTerms {
            cell,
            location: self.location,
            instant,
            terms,
        })
    }
}

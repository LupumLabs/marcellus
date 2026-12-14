//! Authenticated full-normalized-torus geometry, not a point or optical readout.
use super::*;
use crate::free_surface::response::catalogue_observation::{self, Components};

pub const PROBE_CATALOGUE_OBSERVATION_WORK: u64 =
    PROBE_COMMIT_WORK + CATALOGUE_OBSERVATION_WORK_BOUND;

/// Additional fixed source storage; caller-owned cell/history behind loans is excluded.
/// This is not a compiler/ABI stack or process RSS bound.
pub const CATALOGUE_OBSERVATION_WORKSPACE_BYTES: usize =
    std::mem::size_of::<CatalogueObservation<'static, 'static>>() + 96 * 1024;
const _: () = assert!(CATALOGUE_OBSERVATION_WORKSPACE_BYTES <= 128 * 1024);

/// Privately completed geometric observation borrowing an actual committed cell.
#[derive(Debug)]
#[must_use = "the catalogue observation borrows its actual committed cell"]
pub struct CatalogueObservation<'r, 'o> {
    cell: &'r ProbedCell<'o>,
    location: ProbeLocation,
    instant: ProbeInstant,
    words: CatalogueObservationWords,
    components: Components,
}

impl<'r, 'o> CatalogueObservation<'r, 'o> {
    pub const fn cell(&self) -> &'r ProbedCell<'o> {
        self.cell
    }
    pub const fn location(&self) -> ProbeLocation {
        self.location
    }
    pub const fn instant(&self) -> ProbeInstant {
        self.instant
    }
    pub const fn words(&self) -> &CatalogueObservationWords {
        &self.words
    }
    pub const fn acquisition(&self) -> CatalogueAcquisition {
        CatalogueAcquisition::FullNormalizedTorus
    }
    pub fn height_coefficient(
        &self,
        mode: usize,
        phase: usize,
    ) -> Option<CatalogueHeightCoefficient<'_>> {
        self.components.height(mode, phase)
    }
    pub fn full_slope_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.components.full_energy()
    }
    pub fn retained_slope_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.components.retained_energy()
    }
    pub fn omitted_slope_energy(&self) -> CatalogueSlopeEnergy<'_> {
        self.components.omitted_energy()
    }
    pub const fn full_mean_nz(&self) -> CatalogueNzInterval {
        self.components.full_nz()
    }
    pub const fn retained_mean_nz(&self) -> CatalogueNzInterval {
        self.components.retained_nz()
    }
    /// Q64 upper bound on |mean(n_z(full))-mean(n_z(retained))|, at most 1.
    /// Means use normalized full-torus area rather than a point observation.
    /// This is not a bound on the difference of averaged full normal vectors.
    pub const fn mean_nz_difference_upper_q64(&self) -> u128 {
        self.components.difference_q64()
    }
}

impl<'o> ResponseProbe<'o> {
    /// Full normalized-torus acquisition at the exact named cell-local time.
    /// The probe's r=1 site is retained as provenance, not used as a spatial point.
    /// History/depth refusal precedes debit; insufficient work spends nothing.
    /// Cancellation is inspected after debit and before publication. No partial
    /// observation or state/cursor change is published on refusal.
    /// Selected-kernel source qualification and the native borrowing/budget
    /// wrapper remain distinct boundaries.
    ///
    /// ```compile_fail
    /// use navier::free_surface::response::*;
    /// fn consume_borrowed<'o>(probe: &ResponseProbe<'o>, cell: ProbedCell<'o>, budget: &mut Budget) {
    ///     let observation = probe.catalogue_observation(&cell, CellLocalTime::new(0.5).unwrap(),
    ///         HorizontalObservationMask::new([true, false, false]), budget).unwrap();
    ///     let receipt = cell.into_receipt();
    ///     let _ = observation.full_mean_nz();
    /// }
    /// ```
    pub fn catalogue_observation<'r>(
        &self,
        cell: &'r ProbedCell<'o>,
        time: CellLocalTime,
        mask: HorizontalObservationMask,
        budget: &mut Budget,
    ) -> Result<CatalogueObservation<'r, 'o>, CatalogueObservationRefusal> {
        if !self.matches_cell(cell) {
            return Err(CatalogueObservationRefusal::History);
        }
        if self.location.depth.bits() != 0x3ff0_0000_0000_0000 {
            return Err(CatalogueObservationRefusal::Depth);
        }
        match budget.charge_core(PROBE_CATALOGUE_OBSERVATION_WORK) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(CatalogueObservationRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => {
                return Err(CatalogueObservationRefusal::Cancelled);
            }
        }
        let capture = |mode, phase| {
            cell.receipt
                .capture(mode, phase, 0, Equation::Kinematic)
                .ok_or(CatalogueObservationRefusal::Context)
        };
        let words = CatalogueObservationWords {
            rows: [
                [capture(0, 0)?, capture(0, 1)?],
                [capture(1, 0)?, capture(1, 1)?],
                [capture(2, 0)?, capture(2, 1)?],
            ],
            time,
            mask,
        };
        let components = catalogue_observation::evaluate(&words)?;
        match budget.charge_core(0) {
            Ok(()) => (),
            Err(BudgetCoreFailure::Work) => return Err(CatalogueObservationRefusal::Budget),
            Err(BudgetCoreFailure::Cancelled) => {
                return Err(CatalogueObservationRefusal::Cancelled);
            }
        }
        let instant = ProbeInstant {
            start: cell.receipt.start.to_bits(),
            duration: cell.receipt.duration.to_bits(),
            stage_times: cell.receipt.stage_times.map(f64::to_bits),
            theta: time.bits(),
            temporal: cell.receipt.method.descriptor(),
            side: time.side(),
        };
        Ok(CatalogueObservation {
            cell,
            location: self.location,
            instant,
            words,
            components,
        })
    }
}

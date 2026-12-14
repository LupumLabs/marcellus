//! Uniform rectangle and exposure of the finite committed surface.

use crate::free_surface::phase::TurnCoordinate;

use super::{Budget, BudgetCoreFailure, CellLocalTime, MODES, PROBE_COMMIT_WORK, ProbedCell};

mod moments;
mod projection;
mod scaled;
pub use moments::FootprintInterval;
use moments::{ExposureMoments, ExposureReference, Interval, Moments, ScaledMoments, Space};
use scaled::ScaledInterval;

type Calc<T> = Result<T, FootprintRefusal>;

/// One turn in the rectangle's exact fixed-point coordinates.
pub const FOOTPRINT_TURN_Q64: u128 = 1 << 64;
/// Maximum number of borrowed witnesses in one exposure, including its ends.
pub const FOOTPRINT_MAX_CELLS: usize = 256;
/// Fixed work allowance for the spatial factors of one rectangle.
pub const FOOTPRINT_SETUP_WORK: u64 = 1 << 16;
/// Work allowance per supplied cell, including provenance and time weighting.
pub const FOOTPRINT_CELL_WORK: u64 = PROBE_COMMIT_WORK + (1 << 16);
/// Fixed source-work allowance for one directional projection. Credits cover
/// scalar or limb batches in eight triple products, two 99-limb signed
/// reductions, and two directed endpoint encodings.
pub const FOOTPRINT_DIRECTION_WORK: u64 = 1 << 13;
/// Source-level live storage for observation or projection, including the result.
/// The caller's borrowed witnesses and compiler or ABI stack overhead are excluded.
pub const FOOTPRINT_WORKSPACE_BYTES: usize = 32 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FootprintRefusal {
    /// A rectangle span is zero or exceeds a turn.
    Rectangle,
    /// The supplied cells and local endpoints cover no positive time.
    Exposure,
    /// The exposure exceeds `FOOTPRINT_MAX_CELLS`.
    CellLimit,
    /// Witnesses are out of order, skip a step, or fail to meet in clock words.
    Gap,
    /// Adjacent witnesses disagree on the original physical predecessor.
    History,
    /// The budget lacks the work allowance for the requested operation.
    Budget,
    Cancelled,
    /// An outward interval could not be represented in finite arithmetic.
    ArithmeticCapacity,
    /// A direction component is nonfinite.
    Direction,
}

fn charge(budget: &mut Budget, work: u64) -> Result<(), FootprintRefusal> {
    budget.charge_core(work).map_err(|error| match error {
        BudgetCoreFailure::Work => FootprintRefusal::Budget,
        BudgetCoreFailure::Cancelled => FootprintRefusal::Cancelled,
    })
}

/// An axis-aligned rectangle on the horizontal torus, in exact Q64 turns.
/// Each axis runs forward from its origin and may wrap through zero. A span
/// of `FOOTPRINT_TURN_Q64` covers the complete axis. One turn is `2*pi/k0` metres.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FootprintRectangle {
    origin: [TurnCoordinate; 2],
    span_q64: [u128; 2],
}

impl FootprintRectangle {
    pub fn new(origin: [TurnCoordinate; 2], span_q64: [u128; 2]) -> Result<Self, FootprintRefusal> {
        if !span_q64
            .into_iter()
            .all(|span| (1..=FOOTPRINT_TURN_Q64).contains(&span))
        {
            return Err(FootprintRefusal::Rectangle);
        }
        Ok(Self { origin, span_q64 })
    }

    pub const fn origin(self) -> [TurnCoordinate; 2] {
        self.origin
    }

    pub const fn span_q64(self) -> [u128; 2] {
        self.span_q64
    }
}

/// A borrowed list of actual commits and exact opening and closing local times.
/// The opening is in the first cell and the closing is in the last. Intervening
/// cells have full coverage. Physical time in a cell is its original duration
/// times local time. Rounded clock words are used only for checking adjacency.
#[derive(Clone, Copy, Debug)]
pub struct FootprintExposure<'a, 'o> {
    cells: &'a [ProbedCell<'o>],
    start: CellLocalTime,
    end: CellLocalTime,
}

impl<'a, 'o> FootprintExposure<'a, 'o> {
    /// Admits the count and endpoints. `observe` checks the committed lineage.
    pub fn new(
        cells: &'a [ProbedCell<'o>],
        start: CellLocalTime,
        end: CellLocalTime,
    ) -> Result<Self, FootprintRefusal> {
        if cells.len() > FOOTPRINT_MAX_CELLS {
            return Err(FootprintRefusal::CellLimit);
        }
        let start_theta = f64::from_bits(start.bits());
        let end_theta = f64::from_bits(end.bits());
        if cells.is_empty()
            || (cells.len() == 1 && start_theta >= end_theta)
            || (cells.len() == 2 && start_theta == 1.0 && end_theta == 0.0)
        {
            return Err(FootprintRefusal::Exposure);
        }
        Ok(Self { cells, start, end })
    }

    pub const fn cells(self) -> &'a [ProbedCell<'o>] {
        self.cells
    }

    pub const fn start(self) -> CellLocalTime {
        self.start
    }

    pub const fn end(self) -> CellLocalTime {
        self.end
    }

    /// Credits precharged in full per observation, including zero-measure ends.
    pub const fn work_bound(self) -> u64 {
        FOOTPRINT_SETUP_WORK + self.cells.len() as u64 * FOOTPRINT_CELL_WORK
    }

    /// Computes outward enclosures of the finite polynomial surface statistics.
    /// Adjacent commits must agree on step, clock, and original physical
    /// predecessor words. A vertical transfer preserves those words and height,
    /// including when the probe is rebound. Bit-identical physical histories
    /// are equivalent even when their witnesses come from different probes.
    ///
    /// The means and covariance use uniform physical area and elapsed time.
    /// Cosine and sine are the response's `sqrt(2)`-normalized phases, and
    /// each slope multiplies the phase derivative by the physical wavevector
    /// `k0 * WAVES[m]`. The covariance averages slope fluctuations about the
    /// single space-time mean. Endpoint values have zero time measure.
    ///
    /// Insufficient work spends no credits. After charging, cancellation is
    /// checked between cells and before returning. Refusals publish no result.
    pub fn observe(
        self,
        rectangle: FootprintRectangle,
        budget: &mut Budget,
    ) -> Result<FootprintObservation<'a, 'o>, FootprintRefusal> {
        charge(budget, self.work_bound())?;
        for pair in self.cells.windows(2) {
            charge(budget, 0)?;
            let previous = &pair[0];
            let next = &pair[1];
            let previous_receipt = previous.receipt();
            let endpoint = previous_receipt.stage_times()[previous_receipt.method().stages() - 1];
            if previous.steps().checked_add(1) != Some(next.steps())
                || endpoint.to_bits() != next.receipt().start().to_bits()
            {
                return Err(FootprintRefusal::Gap);
            }
            if !next.footprint_matches_predecessor(previous) {
                return Err(FootprintRefusal::History);
            }
        }
        let space = Space::new(
            rectangle.origin.map(TurnCoordinate::word),
            rectangle.span_q64,
        )?;
        let moments = self.average(&space, budget)?;
        charge(budget, 0)?;
        Ok(FootprintObservation {
            exposure: self,
            rectangle,
            moments,
        })
    }

    fn local_times(self, index: usize) -> [f64; 2] {
        let start = if index == 0 {
            f64::from_bits(self.start.bits())
        } else {
            0.0
        };
        let end = if index + 1 == self.cells.len() {
            f64::from_bits(self.end.bits())
        } else {
            1.0
        };
        [start, end]
    }

    fn cell_moments(
        self,
        index: usize,
        space: &Space,
        reference: &ExposureReference,
    ) -> Calc<ScaledMoments> {
        let receipt = self.cells[index].receipt();
        let mut heights = [[[0.0; 2]; MODES]; 3];
        heights[0] = std::array::from_fn(|mode| receipt.source()[mode].height);
        for (vertices, stage) in heights[1..].iter_mut().zip(receipt.stages()) {
            *vertices = std::array::from_fn(|mode| stage[mode].height);
        }
        space.cell(
            reference,
            receipt.method(),
            heights,
            self.local_times(index),
        )
    }

    fn cell_weight(self, index: usize) -> Calc<ScaledInterval> {
        let duration = self.cells[index].receipt().duration();
        if !duration.is_finite() || duration <= 0.0 {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        let [start, end] = self.local_times(index).map(ScaledInterval::point);
        Ok(end.sub(start).mul(ScaledInterval::point(duration)))
    }

    fn average(self, space: &Space, budget: &mut Budget) -> Calc<Moments> {
        let first = usize::from(f64::from_bits(self.start.bits()) == 1.0);
        let last = self.cells.len() - usize::from(f64::from_bits(self.end.bits()) == 0.0);
        charge(budget, 0)?;
        let receipt = self.cells[first].receipt();
        let reference = ExposureReference::new(
            std::array::from_fn(|mode| receipt.source()[mode].height),
            f64::from_bits(receipt.operator().parameters().bits()[5]),
        )?;
        let first_moments = self.cell_moments(first, space, &reference)?;
        if first + 1 == last {
            return first_moments.encode(space, &reference);
        }

        let mut moments = ExposureMoments::new(first_moments, self.cell_weight(first)?);
        for index in first + 1..last {
            charge(budget, 0)?;
            moments.add_cell(
                self.cell_moments(index, space, &reference)?,
                self.cell_weight(index)?,
                space,
            )?;
        }
        moments.encode(space, &reference)
    }
}

/// Enclosures for a rectangle on an authenticated, borrowed commit history.
#[derive(Debug)]
pub struct FootprintObservation<'a, 'o> {
    exposure: FootprintExposure<'a, 'o>,
    rectangle: FootprintRectangle,
    moments: Moments,
}

impl<'a, 'o> FootprintObservation<'a, 'o> {
    pub const fn exposure(&self) -> FootprintExposure<'a, 'o> {
        self.exposure
    }

    pub const fn rectangle(&self) -> FootprintRectangle {
        self.rectangle
    }

    /// Height above the reference plane, in metres.
    pub const fn mean_height(&self) -> FootprintInterval {
        self.moments.height
    }

    /// Mean dimensionless physical slope, ordered x then y.
    pub const fn mean_slope(&self) -> [FootprintInterval; 2] {
        self.moments.slope
    }

    /// Dimensionless squared-slope covariance in xx, xy, yy order.
    pub const fn slope_covariance(&self) -> [FootprintInterval; 3] {
        self.moments.covariance
    }

    /// Variance of the slope projected onto the supplied finite vector.
    /// Components are used as given. A unit vector gives the variance along
    /// that direction. The covariance interval endpoints are accumulated
    /// exactly before the final outward rounding.
    /// Independent covariance bounds can lose correlation and prevent a finite
    /// enclosure for very large projections even when the exact variance cancels.
    pub fn directional_variance(
        &self,
        direction: [f64; 2],
        budget: &mut Budget,
    ) -> Result<FootprintInterval, FootprintRefusal> {
        if !direction.into_iter().all(f64::is_finite) {
            return Err(FootprintRefusal::Direction);
        }
        charge(budget, FOOTPRINT_DIRECTION_WORK)?;
        let variance = projection::variance(self.moments.covariance, direction)?;
        charge(budget, 0)?;
        Ok(variance)
    }
}

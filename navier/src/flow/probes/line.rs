//! A fixed set of point stencils on a physical line segment.

mod spacing;

use std::{array::from_fn, collections::TryReserveError, num::NonZeroU64};

use super::{Cells, ExactSum, Flow, LayoutMismatch, PointProbe, ProbeError, ProbeSample};

/// Why a requested line cannot be sampled on this flow.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum LineProbeError {
    #[error("a line needs 2 to 65536 points including the endpoints, got {0}")]
    Count(usize),
    #[error(transparent)]
    Position(#[from] ProbeError),
    #[error("line points {first} and {second} coincide in binary64")]
    Coincident { first: usize, second: usize },
    #[error("not enough memory for line stencils")]
    Memory(#[from] TryReserveError),
}

/// Equally spaced physical locations, including both endpoints.
///
/// Each coordinate rounds once to binary64. Reversing the endpoints
/// reverses the samples. Construction rejects coincident locations.
/// A line through a periodic domain goes straight through the box
/// without wrapping to take a shorter path.
///
/// `sample_flow` and `cells` borrow their inputs and allocate nothing.
/// They have the same wall and layout conventions as [`PointProbe`].
///
/// ```
/// use navier::flow::{Case, TimeStep};
///
/// let mut flow = Case::LidDrivenCavity { reynolds: 100.0 }.build([16; 2])?;
/// let vertical = flow.probe_line([0.5, 0.0], [0.5, 1.0], 17)?;
/// flow.advance_to(1.0, TimeStep::Cfl(0.8))?;
/// for ([_, y], reading) in vertical.sample_flow(&flow)? {
///     println!("{y},{}", reading.velocity[0]);
/// }
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug)]
pub struct LineProbe<const D: usize> {
    // At least two stencils, all built from the same flow.
    points: Vec<PointProbe<D>>,
}

impl<const D: usize> LineProbe<D> {
    /// Limit the storage reserved for the full set of interpolation stencils.
    pub const MAX_POINTS: usize = spacing::MAX_POINTS;

    /// Use between 2 and [`Self::MAX_POINTS`] points, including `start` and `end`.
    pub fn for_flow(
        flow: &Flow<D>,
        start: [f64; D],
        end: [f64; D],
        count: usize,
    ) -> Result<Self, LineProbeError> {
        let intervals = spacing::intervals(count).ok_or(LineProbeError::Count(count))?;
        let lengths = flow.domain().lengths();
        super::check_position(start, lengths)?;
        super::check_position(end, lengths)?;
        if start == end {
            return Err(LineProbeError::Coincident {
                first: 0,
                second: 1,
            });
        }
        let mut points = Vec::new();
        points.try_reserve_exact(count)?;
        let mut previous = None;
        for i in 0..=intervals {
            let position = from_fn(|a| spacing::coordinate(start[a], end[a], i, intervals, mean));
            if previous == Some(position) {
                return Err(LineProbeError::Coincident {
                    first: points.len() - 1,
                    second: points.len(),
                });
            }
            points.push(flow.probe(position)?);
            previous = Some(position);
        }
        Ok(Self { points })
    }

    /// Physical positions in order from start to end.
    pub fn positions(&self) -> impl ExactSizeIterator<Item = [f64; D]> + DoubleEndedIterator + '_ {
        self.points.iter().map(PointProbe::position)
    }

    /// Each position paired with the live velocity, time and optional scalar.
    /// The original domain lengths and layout must still agree.
    pub fn sample_flow<'a>(
        &'a self,
        flow: &'a Flow<D>,
    ) -> Result<
        impl ExactSizeIterator<Item = ([f64; D], ProbeSample<D>)> + DoubleEndedIterator + 'a,
        LayoutMismatch,
    > {
        self.points[0].check_flow(flow)?;
        Ok(self
            .points
            .iter()
            .map(|p| (p.position(), p.sample_on_layout(flow))))
    }

    /// Each position paired with the interpolated cell value. At a wall,
    /// this uses the nearest layer of cells, even for a held scalar.
    pub fn cells<'a>(
        &'a self,
        field: &'a Cells<D>,
    ) -> Result<
        impl ExactSizeIterator<Item = ([f64; D], f64)> + DoubleEndedIterator + 'a,
        LayoutMismatch,
    > {
        if self.points[0].layout() != field.layout() {
            return Err(LayoutMismatch);
        }
        Ok(self
            .points
            .iter()
            .map(|p| (p.position(), p.cells_on_layout(field))))
    }
}

fn mean((left, start): (u32, f64), (right, end): (u32, f64), intervals: u32) -> f64 {
    let divisor = NonZeroU64::new(u64::from(intervals)).expect("a line has two endpoints");
    let mut sum = ExactSum::ZERO;
    sum.add_scaled_product(1.0, f64::from(left), start);
    sum.add_scaled_product(1.0, f64::from(right), end);
    sum.divided_total(&[divisor])
}

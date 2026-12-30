//! Whole-domain measurements on a uniform grid.

use std::num::NonZeroU64;

use navier_core::staggered::ExactSum;

use super::{
    kernel,
    moments::{centered, quotient},
};
use crate::flow::Flow;

/// Equal weight per physical cell. No ghosts or boundary values.
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub struct ScalarStatistics {
    /// Arithmetic mean over the grid.
    pub mean: f64,
    /// Population variance about the exact mean. May round to positive infinity.
    pub variance: f64,
    /// Smallest value in any cell.
    pub minimum: f64,
    /// Largest value in any cell.
    pub maximum: f64,
}

fn count(cells: usize) -> NonZeroU64 {
    NonZeroU64::new(cells as u64).expect("a layout has at least one cell")
}

impl<const D: usize> Flow<D> {
    /// Mean velocity over the domain, one component per axis.
    ///
    /// Each component averages its lower faces. Periodic ends wrap and
    /// both normal wall velocities are zero, so this is also the mean
    /// of the exact cell midpoints. Only the final quotients are rounded.
    /// In a straight channel, multiply the streamwise component by the
    /// cross-sectional area for the mean volume flow rate.
    pub fn bulk_velocity(&self) -> [f64; D] {
        let mut sums = [ExactSum::ZERO; D];
        for (axis, row) in self.velocity().faces().rows() {
            let sum = &mut sums[axis];
            kernel::visit_row(row, &mut |value| sum.add(value));
        }
        let n = count(self.cell_count());
        sums.map(|sum| quotient(&sum, &[n]))
    }

    /// Spatial statistics of the carried scalar, or `None` without one.
    ///
    /// One pass without heap allocation. Both moments round once, even
    /// when the raw sum of squares overflows binary64. The extrema can
    /// reveal overshoot of an under-resolved front.
    ///
    /// ```
    /// use navier::flow::{Domain, Flow, Side, Viscosity};
    /// let flow = Flow::new(Domain::periodic([1.0; 2])?, [8, 4],
    ///     Viscosity::new(0.0)?, |axis, _| [1.0, 0.0][axis])?
    ///     .with_scalar(0.01, |_, _| Side::Insulated,
    ///         |[x, _]| if x < 0.5 { 1.0 } else { 0.0 })?;
    /// assert_eq!(flow.bulk_velocity(), [1.0, 0.0]);
    /// let dye = flow.scalar_statistics().unwrap();
    /// assert_eq!((dye.mean, dye.variance), (0.5, 0.25));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn scalar_statistics(&self) -> Option<ScalarStatistics> {
        let values = self.scalar()?.values();
        let (&first, rest) = values
            .split_first()
            .expect("a layout has at least one cell");
        let mut sum = ExactSum::ZERO;
        let mut squares = ExactSum::ZERO;
        let (minimum, maximum) = kernel::scan_scalar(first, rest, &mut |x| {
            sum.add(x);
            squares.add_scaled_product(1.0, x, x);
        });
        let n = count(values.len());
        let numerator = centered(&squares, &sum, &sum, n);
        Some(ScalarStatistics {
            mean: quotient(&sum, &[n]),
            variance: quotient(&numerator, &[n, n]),
            minimum,
            maximum,
        })
    }
}

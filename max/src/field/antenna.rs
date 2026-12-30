use std::fmt;

use super::{
    Axis, FieldError,
    grid::{AXES, Grid},
};

/// In A/m². A quarter of it is still a normal number, as an edge where two openings
/// meet needs.
const LEAST_DENSITY: f64 = 1e-307;

/// Where a current flows through a box, to be driven step by step with an amplitude.
///
/// From [`Maxwell::antenna`](super::Maxwell::antenna). It works with every solver of
/// the same domain, cells and components.
pub struct Antenna<const D: usize> {
    grid: Grid,
    /// The components of the electric field that those solvers carry.
    electric: [bool; 3],
    /// By the axis of an edge, empty for a component that is not carried.
    currents: [Current; 3],
}

/// The current along the edges of one axis.
pub(super) struct Current {
    /// The first entries of the rows with a current, in ascending order.
    starts: Vec<usize>,
    /// The rows one after the other, in A/m² for an amplitude of one. Reduced to the
    /// part of the volume of an edge that is not outside an opening.
    densities: Vec<f64>,
    /// Of every row.
    len: usize,
    /// The largest magnitude of a density that is not reduced.
    peak: f64,
}

impl<const D: usize> Antenna<D> {
    pub(super) fn new(
        grid: &Grid,
        electric: [bool; 3],
        mut density: impl FnMut(Axis, [f64; D]) -> f64,
    ) -> Result<Self, FieldError> {
        Self::sample(grid, electric, |axis, index, _| {
            Ok(density(Axis::ALL[axis], grid.edge_centre(axis, index)))
        })
    }

    pub(super) fn winding(
        grid: &Grid,
        electric: [bool; 3],
        mut turns: impl FnMut(Axis, [usize; D]) -> i16,
    ) -> Result<(Self, Vec<i32>), FieldError> {
        let mut active = Vec::new();
        let mut net = Vec::new();
        net.try_reserve_exact(grid.len)
            .map_err(FieldError::Memory)?;
        net.resize(grid.len, 0_i32);
        let winding = Self::sample(grid, electric, |axis, index, quarters| {
            let count = turns(Axis::ALL[axis], std::array::from_fn(|b| index[b]));
            let from = grid.entry(index);
            let to = grid.entry(grid.next(axis, index));
            let flow = record_turn(&mut net, from, to, count, quarters);
            let density = f64::from(count) / grid.area(axis);
            // Dropping a small nonzero term could open the winding.
            if count != 0 {
                if !density.is_finite() || density.abs() < LEAST_DENSITY {
                    return Err(FieldError::Range);
                }
                // In the same order as the nonzero entries in the retained rows.
                active.try_reserve(1).map_err(FieldError::Memory)?;
                active.push(flow);
            }
            Ok(density)
        })?;
        for (vertex, entry) in grid.entries(grid.vertices()) {
            if let Some(quarters) = imbalance(&net, entry) {
                return Err(FieldError::OpenWinding { vertex, quarters });
            }
        }
        Ok((winding, active))
    }

    fn sample(
        grid: &Grid,
        electric: [bool; 3],
        mut density: impl FnMut(usize, [usize; 3], i32) -> Result<f64, FieldError>,
    ) -> Result<Self, FieldError> {
        let mut currents = [const { Current::EMPTY }; 3];
        for axis in AXES.into_iter().filter(|&a| electric[a]) {
            let current = &mut currents[axis];
            for (first, len) in grid.rows(grid.edges(axis)) {
                current.len = len;
                let from = current.densities.len();
                let reserved = current.densities.try_reserve(len);
                reserved.map_err(FieldError::Memory)?;
                let mut flows = false;
                for k in 0..len {
                    let mut index = first;
                    index[grid.inner()] += k;
                    let quarters = quarter_share(grid.openings(axis, index));
                    let density = density(axis, index, quarters)?;
                    if !density.is_finite() {
                        return Err(FieldError::Current {
                            axis: Axis::ALL[axis],
                        });
                    }
                    let counts = density.abs() >= LEAST_DENSITY;
                    let density = if counts { density } else { 0.0 };
                    flows |= counts;
                    current.peak = current.peak.max(density.abs());
                    current
                        .densities
                        .push(density * (0.25 * f64::from(quarters)));
                }
                if flows {
                    current.starts.try_reserve(1).map_err(FieldError::Memory)?;
                    current.starts.push(grid.entry(first));
                } else {
                    current.densities.truncate(from);
                }
            }
        }
        Ok(Self {
            grid: *grid,
            electric,
            currents,
        })
    }

    /// Whether a solver has the edges that this was made for.
    pub(super) fn fits(&self, grid: &Grid, electric: [bool; 3]) -> bool {
        self.grid == *grid && self.electric == electric
    }

    pub(super) fn currents(&self) -> &[Current; 3] {
        &self.currents
    }
}

fn quarter_share(openings: usize) -> i32 {
    [4, 2, 1][openings]
}

// At most one incoming and one outgoing term per axis, each at most
// four times an i16. A self-loop must read its own first write.
fn record_turn(net: &mut [i32], from: usize, to: usize, count: i16, quarters: i32) -> i32 {
    let flow = i32::from(count) * quarters;
    net[from] += flow;
    net[to] -= flow;
    flow
}

fn imbalance(net: &[i32], entry: usize) -> Option<i32> {
    let quarters = net[entry];
    if quarters == 0 { None } else { Some(quarters) }
}

impl Current {
    const EMPTY: Self = Self {
        starts: Vec::new(),
        densities: Vec::new(),
        len: 0,
        peak: 0.0,
    };

    pub(super) fn peak(&self) -> f64 {
        self.peak
    }

    /// The first entry of each row and its densities, in ascending order.
    pub(super) fn rows(&self) -> impl Iterator<Item = (usize, &[f64])> {
        // An empty current has no rows to divide.
        let rows = self.densities.chunks_exact(self.len.max(1));
        self.starts.iter().copied().zip(rows)
    }
}

impl<const D: usize> fmt::Debug for Antenna<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rows = self.currents.each_ref().map(|current| current.starts.len());
        f.debug_struct("Antenna")
            .field("rows", &rows)
            .finish_non_exhaustive()
    }
}

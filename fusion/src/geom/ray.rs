//! Ordered forward-ray intersections with the implicit Kuhn mesh.
//!
//! In one cube a straight ray can cross each of x=y, y=z and x=z
//! at most once. Split only at strictly interior crossings. Coincident
//! crossings change all incident axes together.

mod plane;

use super::{Axis, GeometryError, Lattice, cube, vector::length};
use affectio::Computation;
use alloc::vec::Vec;
use core::{cmp::Ordering, fmt};
use hce::{WorkMeter, WorkUsage};
use plane::{Equation, Limit, Time};

/// A forward ray in lattice coordinates. Its direction need not have unit norm.
#[derive(Clone, Copy, Debug)]
pub struct Ray {
    origin: [f64; 4],
    direction: [f64; 4],
}

/// A nonempty chord. Indices follow the monotone chain from the least
/// to the greatest vertex. Each endpoint has weights in that same order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Chord {
    /// Four x-fastest vertex indices.
    pub indices: [u32; 4],
    /// Barycentric coordinates at entry, individually rounded to nearest.
    pub entry: [f64; 4],
    /// Barycentric coordinates at exit, individually rounded to nearest.
    pub exit: [f64; 4],
    /// Euclidean length in lattice units, using the binary64 direction norm.
    pub length: f64,
}

/// Failure to construct or traverse a ray.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
#[non_exhaustive]
pub enum RayError {
    /// A coordinate was non-finite or the direction vanished.
    Invalid,
    /// The walk could not establish an ordered partition of the interval.
    Partition,
    /// Work admission or storage failed.
    Geometry(GeometryError),
}

impl fmt::Display for RayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid => f.write_str("invalid lattice ray"),
            Self::Partition => f.write_str("unresolved simplex crossing"),
            Self::Geometry(e) => e.fmt(f),
        }
    }
}

impl core::error::Error for RayError {}

impl Ray {
    /// Construct from the same binary32 ray as the renderer.
    ///
    /// # Errors
    ///
    /// Refuses non-finite inputs and the zero direction.
    pub fn new(origin: [f32; 3], direction: [f32; 3]) -> Result<Self, RayError> {
        if direction == [0.; 3] || origin.into_iter().chain(direction).any(|x| !x.is_finite()) {
            return Err(RayError::Invalid);
        }
        // Coordinate 3 is the zero function for axis-aligned planes.
        let extend = |[x, y, z]: [f32; 3]| [x.into(), y.into(), z.into(), 0.];
        Ok(Self {
            origin: extend(origin),
            direction: extend(direction),
        })
    }

    // offset is an integer cell coordinate or a difference of two of them.
    fn plane(&self, i: usize, j: usize, offset: i32) -> Equation {
        Equation::new(
            [f64::from(offset), -self.origin[i], self.origin[j]],
            [self.direction[i], -self.direction[j]],
        )
    }

    fn boundary(&self, axis: usize, index: u32) -> Equation {
        self.plane(axis, 3, index as i32)
    }

    fn clip(&self, extents: [u32; 3]) -> Option<(Time, Time)> {
        let mut near = Time::ZERO;
        let mut far: Option<Time> = None;
        for (k, n) in extents.into_iter().enumerate() {
            if self.direction[k] == 0. {
                if !(0.0..=f64::from(n)).contains(&self.origin[k]) {
                    return None;
                }
                continue;
            }
            let [a, b] = if self.direction[k] > 0. {
                [0, n]
            } else {
                [n, 0]
            };
            near = near.max(self.boundary(k, a).crossing()?);
            let stop = self.boundary(k, b).crossing()?;
            far = Some(far.map_or(stop, |t| t.min(stop)));
        }
        far.filter(|t| *t > near).map(|t| (near, t))
    }

    // Rebase the device ray at its exact slab entry. A short positive
    // span can disappear in a subtraction of rounded absolute times.
    pub(crate) fn clipped_span(&self, extents: [u32; 3]) -> Option<([f64; 3], f64)> {
        let (start, end) = self.clip(extents)?;
        let origin = core::array::from_fn(|k| self.boundary(k, 0).value(start));
        Some((origin, end.distance_from(start)))
    }

    fn cell_at(&self, time: Time, limit: Limit, extents: [u32; 3]) -> [u32; 3] {
        core::array::from_fn(|k| {
            // Take the limit from inside the clipped interval, even
            // when a rounded coordinate would give a different cell.
            let (mut lo, mut hi) = (0, extents[k]);
            while hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                if self.boundary(k, mid).side(time, limit) == Ordering::Less {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            lo
        })
    }

    fn walk(&self, grid: Lattice) -> Result<Vec<Chord>, RayError> {
        let size = grid.extents();
        let Some((mut start, far)) = self.clip(size) else {
            return Ok(Vec::new());
        };
        let mut cell = self.cell_at(start, Limit::After, size);
        let last = self.cell_at(far, Limit::Before, size);
        // Each step consumes at least one plane crossing. Simultaneous
        // crossings only shorten this bound on the clipped path.
        let crossings: u32 = cell.into_iter().zip(last).map(|(a, b)| a.abs_diff(b)).sum();
        let capacity = 1 + crossings as usize;
        let mut path = Vec::new();
        path.try_reserve_exact(4 * capacity)
            .map_err(|_| RayError::Geometry(GeometryError::Allocation))?;
        let speed = length([self.direction[0], self.direction[1], self.direction[2]]);
        let chains = cube().map(|tet| tet.axes().map(Axis::index));
        for _ in 0..capacity {
            let next: [Option<Time>; 3] = core::array::from_fn(|k| {
                self.boundary(k, cell[k] + u32::from(self.direction[k] > 0.))
                    .crossing()
            });
            let stop = next.into_iter().flatten().fold(far, Time::min);
            if stop <= start {
                return Err(RayError::Partition);
            }
            let step = Cell {
                ray: self,
                position: cell,
                grid,
                speed,
            };
            step.split(start, stop, &chains, &mut path)?;
            if stop == far {
                return Ok(path);
            }
            for k in 0..3 {
                if next[k] == Some(stop) {
                    cell[k] = if self.direction[k] > 0. {
                        cell[k].checked_add(1)
                    } else {
                        cell[k].checked_sub(1)
                    }
                    .filter(|&i| i < size[k])
                    .ok_or(RayError::Partition)?;
                }
            }
            start = stop;
        }
        Err(RayError::Partition)
    }
}

struct Cell<'a> {
    ray: &'a Ray,
    position: [u32; 3],
    grid: Lattice,
    speed: f64,
}

impl Cell<'_> {
    fn tie(&self, a: usize, b: usize) -> Equation {
        self.ray
            .plane(a, b, self.position[a] as i32 - self.position[b] as i32)
    }

    fn split(
        &self,
        mut start: Time,
        end: Time,
        chains: &[[usize; 3]; 6],
        path: &mut Vec<Chord>,
    ) -> Result<(), RayError> {
        let mut events = [end; 4];
        for (t, [a, b]) in events.iter_mut().zip([[0, 1], [1, 2], [0, 2]]) {
            if let Some(crossing) = self.tie(a, b).crossing()
                && crossing > start
                && crossing < end
            {
                *t = crossing;
            }
        }
        events.sort_unstable();
        for stop in events {
            if stop == start {
                continue;
            }
            let &[a, b, c] = chains
                .iter()
                .find(|&&[a, b, c]| {
                    self.tie(a, b).side(start, Limit::After) != Ordering::Less
                        && self.tie(b, c).side(start, Limit::After) != Ordering::Less
                })
                .ok_or(RayError::Partition)?;
            let planes = [
                self.ray.plane(3, a, -1 - self.position[a] as i32),
                self.tie(a, b),
                self.tie(b, c),
                self.ray.boundary(c, self.position[c]),
            ];
            let weights = |time| planes.map(|p| p.value(time));
            let entry = weights(start);
            let exit = weights(stop);
            let span = stop.distance_from(start) * self.speed;
            if !(span > 0. && span.is_finite())
                || entry
                    .into_iter()
                    .chain(exit)
                    .any(|w| !(0.0..=1.0).contains(&w))
            {
                return Err(RayError::Partition);
            }
            let mut vertex = self.position;
            let mut indices = [0; 4];
            for (slot, k) in indices.iter_mut().zip([Some(a), Some(b), Some(c), None]) {
                *slot = self.grid.vertex(vertex).ok_or(RayError::Partition)?;
                if let Some(axis) = k {
                    vertex[axis] += 1;
                }
            }
            path.push(Chord {
                indices,
                entry,
                exit,
                length: span,
            });
            start = stop;
        }
        Ok(())
    }
}

impl Lattice {
    /// Traverse the forward half-line in increasing distance order.
    /// A miss or a point contact produces an empty vector. The closed box
    /// owns its exterior faces. An interior plane parallel to the ray belongs
    /// to the higher cell. Within a shared face the first matching [`cube`]
    /// chain wins. No zero-length chord is emitted.
    ///
    /// Reserves three read words, one round per possible cell and four
    /// actions per round. A ray visits at most nx + ny + nz − 2 cells.
    /// This grid-wide work reservation also applies to misses. Storage
    /// is bounded by four chords per cell on the clipped axis ranges.
    pub fn chords(self) -> Computation<'static, Ray, WorkMeter, Result<Vec<Chord>, RayError>> {
        Computation::defer(move |ray: Ray, meter: &mut WorkMeter| {
            let cells = self.extents().into_iter().map(u64::from).sum::<u64>() - 2;
            meter
                .charge(WorkUsage {
                    read_words: 3,
                    rounds: cells,
                    actions: 4 * cells,
                })
                .map_err(|e| RayError::Geometry(e.into()))?;
            ray.walk(self)
        })
    }
}

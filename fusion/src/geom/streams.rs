//! Bounded midpoint integration for fieldline ribbons.

mod magnitude;
mod nulls;
mod travel;

use super::{CellTet, ClosedFaces, EdgeField, GeometryError, cube};
use affectio::Computation;
use alloc::vec::Vec;
use core::fmt;
use hce::{WorkBudget, WorkMeter, WorkUsage};
use travel::{Direction, Sample};

/// Maximum number of midpoint steps in a single direction from one seed.
pub const MAX_STEPS: u16 = 512;

/// Physical vector sources for a fieldline. Flux lines require a closure proof.
pub enum StreamField<'a> {
    /// Whitney 1-form from oriented edge integrals.
    Circulation(EdgeField<'a>),
    /// Whitney 2-form from exactly closed oriented fluxes.
    Flux(ClosedFaces<'a>),
    /// Parent RT0 flux field, preserving the affine field inside each cell.
    Rt0(ClosedFaces<'a>),
}

/// A tracing refusal. No partial path is returned on error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum TraceError {
    /// The mask must give one binary flag per cell.
    Mask,
    /// A seed must lie in a visible cell.
    Seed,
    /// The signed step or number of steps is outside its bounds.
    Step,
    /// The work budget, allocation or field evaluation failed.
    Geometry(GeometryError),
}

impl fmt::Display for TraceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mask => f.write_str("invalid fieldline mask"),
            Self::Seed => f.write_str("fieldline seed outside visible grid"),
            Self::Step => f.write_str("invalid fieldline step"),
            Self::Geometry(error) => error.fmt(f),
        }
    }
}

impl core::error::Error for TraceError {}

impl From<GeometryError> for TraceError {
    fn from(value: GeometryError) -> Self {
        Self::Geometry(value)
    }
}

/// A fixed cochain and optional visibility mask, shared by a bounded set of seeds.
pub struct Tracer<'a> {
    field: StreamField<'a>,
    extents: [u32; 3],
    spacing: [f64; 3],
    mask: Option<&'a [u8]>,
    simplices: [CellTet; 6],
}

impl<'a> Tracer<'a> {
    /// Checks the mask once, before any seed can be sampled.
    /// Flags are x-fastest, with zero hidden and one visible. Internal
    /// plane seeds belong to the higher cell. A traced segment must also
    /// clear every cell incident on its closed bounding box.
    ///
    /// # Errors
    ///
    /// Rejects an invalid mask or insufficient validation budget.
    pub fn new(
        field: StreamField<'a>,
        mask: Option<&'a [u8]>,
        meter: &mut WorkMeter,
    ) -> Result<Self, TraceError> {
        let (grid, spacing) = match &field {
            StreamField::Flux(f) | StreamField::Rt0(f) => f.field().domain(),
            StreamField::Circulation(e) => e.domain(),
        };
        if let Some(flags) = mask {
            if flags.len() != grid.cells() as usize {
                return Err(TraceError::Mask);
            }
            meter
                .charge(WorkUsage {
                    read_words: (flags.len() as u64).div_ceil(8),
                    rounds: 1,
                    actions: 0,
                })
                .map_err(GeometryError::from)?;
            if flags.iter().any(|v| *v > 1) {
                return Err(TraceError::Mask);
            }
        }
        Ok(Self {
            field,
            extents: grid.extents(),
            spacing,
            mask,
            simplices: cube(),
        })
    }

    /// Integrate from a seed in lattice coordinates. Step length is a signed
    /// fraction of the shortest physical edge, at most one half in magnitude.
    /// The plan reserves the entire path, even if a boundary or null ends it.
    /// Each step reserves two rounds of 6 reads and 3 actions for flux
    /// or 12 reads and 6 actions for circulation. RT0 reserves another
    /// 16 flux rounds for the two segment boxes. A mask adds a seed read
    /// and 16 reads per step for conservative corner crossings.
    ///
    /// RT0 stops before an intervening null on either the trial or final
    /// segment. Both local and emitted coordinates must clear the null set.
    /// Sampling uses cell-local binary64 coordinates, with the first
    /// matching chain in [`cube`] on shared facets. The global path
    /// coordinates are rounded separately.
    /// The midpoint velocity and the stored, signed displacement must
    /// both advance along the initial physical direction.
    pub fn trace(
        &self,
        step: f64,
        steps: u16,
    ) -> Computation<'_, [f64; 3], WorkMeter, Result<Vec<[f64; 3]>, TraceError>> {
        Computation::defer(move |seed, meter| self.integrate(seed, step, steps, meter))
    }

    pub(crate) const fn spacing(&self) -> [f64; 3] {
        self.spacing
    }

    pub(crate) fn reservation(&self, step: f64, steps: u16) -> Option<WorkUsage> {
        if !(1..=MAX_STEPS).contains(&steps) || !(step.abs() > 0. && step.abs() <= 0.5) {
            return None;
        }
        let samples = 2 * u64::from(steps);
        let (rounds, reads, actions) = match self.field {
            StreamField::Flux(_) => (samples, 6, 3),
            StreamField::Rt0(_) => (9 * samples, 6, 3),
            StreamField::Circulation(_) => (samples, 12, 6),
        };
        // Mask flags at a corner can be eight scattered reads. Admit the
        // seed and both bounding boxes before querying any visibility.
        let mask_reads = if self.mask.is_some() {
            1 + 8 * samples
        } else {
            0
        };
        Some(WorkUsage {
            read_words: rounds * reads + mask_reads,
            rounds,
            actions: rounds * actions,
        })
    }

    fn integrate(
        &self,
        seed: [f64; 3],
        step: f64,
        steps: u16,
        meter: &mut WorkMeter,
    ) -> Result<Vec<[f64; 3]>, TraceError> {
        let usage = self.reservation(step, steps).ok_or(TraceError::Step)?;
        let Some(cell) = self.locate(seed) else {
            return Err(TraceError::Seed);
        };
        meter.charge(usage).map_err(GeometryError::from)?;
        if !self.visible(cell) {
            return Err(TraceError::Seed);
        }
        let mut local = WorkMeter::new(WorkBudget::new(
            usage.read_words,
            usage.rounds,
            usage.actions,
        ));
        let mut path = Vec::new();
        path.try_reserve_exact(usize::from(steps) + 1)
            .map_err(|_| GeometryError::Allocation)?;
        path.push(seed);
        let mut p = Sample {
            cell,
            local: core::array::from_fn(|k| seed[k] - f64::from(cell[k])),
            position: seed,
        };
        for _ in 0..steps {
            let Some(start) = self.direction(p, &mut local)? else {
                break;
            };
            let Some(mid) = start.advance(p, step, true, self.extents) else {
                break;
            };
            if !self.clear_segment(p, mid, &mut local)? {
                break;
            }
            let Some(direction) = self.direction(mid, &mut local)? else {
                break;
            };
            if !start.advances(&direction) {
                break;
            }
            let Some(next) = direction.advance(p, step, false, self.extents) else {
                break;
            };
            if !self.clear_segment(p, next, &mut local)? {
                break;
            }
            // Rounding can erase the only forward component.
            if !start.advances_to(p.position, next.position, step)
                || path.len() >= 2 && path[path.len() - 2] == next.position
            {
                break;
            }
            path.push(next.position);
            p = next;
        }
        Ok(path)
    }

    fn direction(
        &self,
        p: Sample,
        meter: &mut WorkMeter,
    ) -> Result<Option<Direction>, GeometryError> {
        let Sample { cell, local, .. } = p;
        let simplex = || {
            self.simplices
                .iter()
                .find(|t| t.contains(local))
                .copied()
                .ok_or(GeometryError::Outside)
        };
        let (raw, covector) = match &self.field {
            StreamField::Flux(b) => (b.reference(cell, simplex()?, meter)?, false),
            StreamField::Rt0(b) => (b.rt0(cell, meter)?.reference(local)?, false),
            StreamField::Circulation(e) => {
                (e.lift(cell, simplex()?, meter)?.numerator(local)?, true)
            }
        };
        Direction::new(raw, self.spacing, covector)
    }

    fn locate(&self, p: [f64; 3]) -> Option<[u32; 3]> {
        p.iter()
            .zip(self.extents)
            .all(|(x, n)| (0.0..=f64::from(n)).contains(x))
            .then(|| core::array::from_fn(|k| (p[k] as u32).min(self.extents[k] - 1)))
    }

    fn visible(&self, [x, y, z]: [u32; 3]) -> bool {
        let [nx, ny, _] = self.extents;
        self.mask
            .is_none_or(|m| m[(x + nx * (y + ny * z)) as usize] != 0)
    }

    fn clear_segment(
        &self,
        from: Sample,
        to: Sample,
        meter: &mut WorkMeter,
    ) -> Result<bool, GeometryError> {
        // A half-edge bound makes this box at most eight cells. Reject
        // diagonal shortcuts past a hidden cell, including on ties.
        if self.mask.is_some() || matches!(self.field, StreamField::Rt0(_)) {
            let incident = |axis: usize| {
                let low = from.position[axis].min(to.position[axis]);
                let high = from.position[axis].max(to.position[axis]);
                let first = (low as u32).saturating_sub(u32::from(low == f64::from(low as u32)));
                let last = (high as u32).min(self.extents[axis] - 1);
                debug_assert!(last - first <= 1);
                first..=last
            };
            for x in incident(0) {
                for y in incident(1) {
                    for z in incident(2) {
                        let cell = [x, y, z];
                        if !self.visible(cell) {
                            return Ok(false);
                        }
                        if let StreamField::Rt0(field) = &self.field {
                            let faces = field.sample(cell, meter)?;
                            if nulls::intersects(faces, cell, from, to)? {
                                return Ok(false);
                            }
                            let stored = |p: Sample| {
                                let cell = self.locate(p.position).expect("admitted endpoint");
                                let local =
                                    core::array::from_fn(|k| p.position[k] - f64::from(cell[k]));
                                Sample { cell, local, ..p }
                            };
                            if nulls::intersects(faces, cell, stored(from), stored(to))? {
                                return Ok(false);
                            }
                        }
                    }
                }
            }
        }
        Ok(true)
    }
}

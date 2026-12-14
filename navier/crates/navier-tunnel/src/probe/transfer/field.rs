use std::collections::{BTreeMap, BTreeSet};

use super::super::first_gate::length_word;
use super::interval::Interval;
use super::{FirstGateField, TransferFailure, TransferWork};
use crate::{
    Domain, FIRST_GATE_LENGTH_DENOMINATOR, Grid, LOCAL_VELOCITY_SCALE, LocalVelocityTrace,
    VelocityComponent,
};

pub(super) type Cell = [usize; 3];
pub(super) type FaceRates = [[Interval; 2]; 3];

pub(super) fn commanded_rates(
    mut rates: FaceRates,
    command: f64,
) -> Result<FaceRates, TransferFailure> {
    for y in &mut rates[1] {
        *y = y
            .add(Interval::point(command))
            .ok_or(TransferFailure::ArithmeticRange)?;
    }
    Ok(rates)
}

pub(super) fn word(value: f64) -> Result<i64, TransferFailure> {
    let value = length_word(value).map_err(|_| TransferFailure::UnrepresentableGeometry)?;
    // Every face of the supported grid is converted back to binary64 exactly.
    if value.unsigned_abs() > 1 << f64::MANTISSA_DIGITS {
        return Err(TransferFailure::UnrepresentableGeometry);
    }
    Ok(value)
}

fn metres(value: i64) -> f64 {
    value as f64 / FIRST_GATE_LENGTH_DENOMINATOR as f64
}

#[derive(Clone, Copy)]
pub(super) struct Geometry {
    pub(super) grid: Grid,
    pub(super) origin: [i64; 3],
    pub(super) upper: [i64; 3],
    step: i64,
}

impl Geometry {
    pub(super) fn new(grid: Grid) -> Result<Self, TransferFailure> {
        let o = grid.origin_m();
        let origin = [word(o[0])?, word(o[1])?, word(o[2])?];
        let step = word(grid.cell_size_m())?;
        let mut upper = origin;
        for (axis, count) in grid.dimensions().into_iter().enumerate() {
            let plane = i128::from(origin[axis]) + i128::from(step) * count as i128;
            upper[axis] =
                i64::try_from(plane).map_err(|_| TransferFailure::UnrepresentableGeometry)?;
            if upper[axis].unsigned_abs() > 1 << f64::MANTISSA_DIGITS {
                return Err(TransferFailure::UnrepresentableGeometry);
            }
        }
        Ok(Self {
            grid,
            origin,
            upper,
            step,
        })
    }

    pub(super) fn start_cell(self, start: [i64; 3]) -> Result<Cell, TransferFailure> {
        let mut cell = [0; 3];
        for axis in 0..3 {
            let offset = start[axis] - self.origin[axis];
            if offset <= 0 || start[axis] >= self.upper[axis] || offset % self.step == 0 {
                return Err(TransferFailure::InvalidStart);
            }
            cell[axis] = (offset / self.step) as usize;
        }
        Ok(cell)
    }

    pub(super) fn cell_bounds(self, cell: Cell) -> [[f64; 2]; 3] {
        core::array::from_fn(|axis| {
            let lower = self.origin[axis] + self.step * cell[axis] as i64;
            [metres(lower), metres(lower + self.step)]
        })
    }

    pub(super) fn check_corridor(
        self,
        domain: &Domain,
        corridor: [[i64; 2]; 3],
        work: &mut TransferWork,
    ) -> Result<(), TransferFailure> {
        let mut first = [0; 3];
        let mut last = [0; 3];
        for axis in 0..3 {
            let [lower, upper] = corridor[axis];
            if lower <= self.origin[axis] || upper >= self.upper[axis] {
                return Err(TransferFailure::CorridorOutsideTunnel);
            }
            let offset = lower - self.origin[axis];
            // Closed intersection counts the voxel ending exactly at lower.
            first[axis] = ((offset - 1) / self.step) as usize;
            last[axis] = ((upper - self.origin[axis]) / self.step) as usize;
        }
        for z in first[2]..=last[2] {
            for y in first[1]..=last[1] {
                for x in first[0]..=last[0] {
                    work.corridor_cells += 1;
                    let cell = [x, y, z];
                    if !domain.is_fluid(cell) {
                        return Err(TransferFailure::CorridorInactive { cell });
                    }
                }
            }
        }
        Ok(())
    }
}

pub(super) struct TraceField<'a> {
    input: FirstGateField<'a>,
    inlet: Interval,
    checked_cells: BTreeMap<Cell, FaceRates>,
    checked_rows: BTreeSet<(usize, Cell)>,
}

impl<'a> TraceField<'a> {
    pub(super) fn new(input: FirstGateField<'a>, inlet: f64) -> Result<Self, TransferFailure> {
        if !input.primal.matches_domain(input.domain) {
            return Err(TransferFailure::PrimalDomainMismatch);
        }
        if input
            .cells
            .windows(2)
            .any(|pair| pair[0].cell >= pair[1].cell)
        {
            return Err(TransferFailure::InvalidTraceInventory);
        }
        Ok(Self {
            input,
            inlet: Interval::point(inlet),
            checked_cells: BTreeMap::new(),
            checked_rows: BTreeSet::new(),
        })
    }

    pub(super) fn rates(
        &mut self,
        cell: Cell,
        work: &mut TransferWork,
    ) -> Result<FaceRates, TransferFailure> {
        if let Some(&rates) = self.checked_cells.get(&cell) {
            return Ok(rates);
        }
        let index = self
            .input
            .cells
            .binary_search_by_key(&cell, |entry| entry.cell)
            .map_err(|_| TransferFailure::MissingTrace { cell })?;
        let witness = self.input.cells[index].witness;
        let mut rates = [[Interval::point(0.0); 2]; 3];
        let components = [
            VelocityComponent::X,
            VelocityComponent::Y,
            VelocityComponent::Z,
        ];
        for (axis, component) in components.into_iter().enumerate() {
            for (side, rate) in rates[axis].iter_mut().enumerate() {
                work.trace_attempts += 1;
                let mut fractions = [LOCAL_VELOCITY_SCALE / 2; 3];
                fractions[axis] = side as u32 * LOCAL_VELOCITY_SCALE;
                let trace = LocalVelocityTrace { cell, fractions };
                let primal = self.input.primal;
                let result = match witness.impedances[axis] {
                    Some(impedance) => primal.certify_with_impedance(
                        trace,
                        component,
                        witness.radii[axis],
                        impedance,
                    ),
                    None => primal
                        .certify(trace, component, witness.radii[axis])
                        .map_err(Into::into),
                };
                let [lower, upper] = result
                    .map_err(|error| TransferFailure::LocalVelocity {
                        cell,
                        component,
                        error,
                    })?
                    .numerators();
                let lower = Interval::from_velocity_numerator(lower)
                    .ok_or(TransferFailure::ArithmeticRange)?
                    .lower;
                let upper = Interval::from_velocity_numerator(upper)
                    .ok_or(TransferFailure::ArithmeticRange)?
                    .upper;
                *rate = Interval::new(lower, upper)
                    .and_then(|velocity| velocity.mul(self.inlet))
                    .ok_or(TransferFailure::ArithmeticRange)?;
                let mut face = cell;
                face[axis] += side;
                self.checked_rows.insert((axis, face));
                work.canonical_face_rows = self.checked_rows.len();
            }
        }
        self.checked_cells.insert(cell, rates);
        work.trace_cells = self.checked_cells.len();
        Ok(rates)
    }
}

//! Located strict-band traction of returned staggered stress words.
//!
//! The finite target uses decoded original lengths and a symbolic decoded
//! pressure mean. Its interval is a runtime arithmetic enclosure, not a
//! source-qualified or continuum-tail certificate.
use super::{Axis3, StaggeredStress3, Stokes3Budget, StokesFrame3, Stress3Error};
use crate::reference::Register;
use std::mem::size_of;

mod arithmetic;
mod geometry;
mod initial_pressure;
mod kernel;
#[cfg(test)]
mod normal_sample;
#[cfg(test)]
pub(super) mod normal_sample_bound;
mod reduction;
mod weights;
use arithmetic::{Integer, Interval};
pub use initial_pressure::{
    ExactRational3, InitialPressure3, InitialPressure3Error, InitialPressureCosine3,
    InitialPressureInterval3, InitialPressureTraction3, InitialSineMode3, initial_pressure3,
};
pub use weights::PatchWeight3;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PatchOrientation3 {
    Positive,
    Negative,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalTurn3 {
    numerator: u32,
    denominator: u32,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TurnSpan3 {
    numerator: u32,
    denominator: u32,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PeriodicPatch3 {
    axis: Axis3,
    orientation: PatchOrientation3,
    plane: RationalTurn3,
    starts: [RationalTurn3; 2],
    spans: [TurnSpan3; 2],
}

#[derive(Debug, Clone, Copy)]
pub struct PatchTraction3Limits {
    /// Retained samples/tables plus the declared fixed integer scratch operands.
    /// Excludes allocator overhead, the borrowed frame and compiler stack layout.
    pub workspace_bytes: usize,
    pub mode_terms: u64,
    pub phase_evaluations: u64,
}
#[derive(Debug, Clone, Copy)]
pub struct PatchTraction3Cost {
    pub workspace_bytes: usize,
    pub weight_rows: u64,
    pub mode_terms: u64,
    pub phase_evaluations: u64,
    pub sample_rows: u64,
    pub pressure_rows: u64,
    pub reduction_rows: u64,
    pub integer_divisions: u64,
    pub operations: u64,
}
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum PatchTraction3Error {
    #[error("patch geometry needs reduced u32 rational turns and positive spans at most one")]
    Geometry,
    #[error("patch resource count overflow")]
    ResourceOverflow,
    #[error("patch workspace requires {requested} bytes, limit {limit}")]
    Workspace { requested: usize, limit: usize },
    #[error("patch mode traversal requires at most {requested} terms, limit {limit}")]
    ModeTerms { requested: u64, limit: u64 },
    #[error("patch phase traversal requires at most {requested} calls, limit {limit}")]
    PhaseEvaluations { requested: u64, limit: u64 },
    #[error("patch workspace allocation failed")]
    Allocation,
    #[error("patch exact arithmetic exceeded its fixed capacity")]
    Capacity,
    #[error("patch exact arithmetic received a nonfinite word")]
    Nonfinite,
    #[error("patch centre or enclosing radius is not finite binary64")]
    OutputOverflow,
    #[error(transparent)]
    Stress(#[from] Stress3Error),
    #[error(transparent)]
    Stokes(#[from] super::super::Stokes3Error),
}

/// Coordinate enclosure around the actual returned word, in m^4/s^2.
#[derive(Debug)]
pub struct PatchTraction3Component {
    center: u64,
    radius: u64,
    interval: Interval,
}
impl PatchTraction3Component {
    pub fn center(&self) -> f64 {
        f64::from_bits(self.center)
    }
    pub fn radius(&self) -> f64 {
        f64::from_bits(self.radius)
    }
    pub fn center_word(&self) -> u64 {
        self.center
    }
    pub fn radius_word(&self) -> u64 {
        self.radius
    }
    /// Exact lower endpoint is sign * numerator * 2^-3366.
    pub fn lower_negative(&self) -> bool {
        self.interval.lower.negative
    }
    pub fn lower_numerator(&self) -> &Register<104> {
        &self.interval.lower.magnitude
    }
    pub fn upper_negative(&self) -> bool {
        self.interval.upper.negative
    }
    pub fn upper_numerator(&self) -> &Register<104> {
        &self.interval.upper.magnitude
    }
}

/// Immutable frame ancestry plus the three captured stress-column words per cell.
/// No field is installed, changed, or re-gauged by this observation.
///
/// ```compile_fail,E0506
/// use navier::cartesian::{StokesState3, Stokes3Budget, PeriodicPatch3, PatchTraction3Limits};
/// fn replace<'a>(state: &mut StokesState3<'a>, replacement: StokesState3<'a>,
///     patch: PeriodicPatch3, limits: PatchTraction3Limits, budget: &mut Stokes3Budget) {
///     let observation = state.current().stress_flux().patch_traction(patch, limits, budget).unwrap();
///     *state = replacement;
///     let _ = observation.centers();
/// }
/// ```
#[derive(Debug)]
pub struct PatchTraction3<'f, 'a> {
    frame: &'f StokesFrame3<'a>,
    patch: PeriodicPatch3,
    samples: Vec<[u64; 3]>,
    tables: [Vec<[PatchWeight3; 2]>; 3],
    components: [PatchTraction3Component; 3],
    cost: PatchTraction3Cost,
}
impl<'f, 'a> PatchTraction3<'f, 'a> {
    pub fn frame(&self) -> &'f StokesFrame3<'a> {
        self.frame
    }
    pub fn patch(&self) -> PeriodicPatch3 {
        self.patch
    }
    pub fn components(&self) -> &[PatchTraction3Component; 3] {
        &self.components
    }
    pub fn centers(&self) -> [f64; 3] {
        self.components.each_ref().map(|v| v.center())
    }
    pub fn radii(&self) -> [f64; 3] {
        self.components.each_ref().map(|v| v.radius())
    }
    pub fn stress_column_words(&self) -> &[[u64; 3]] {
        &self.samples
    }
    /// Per-axis half-cell and positive whole-cell weights, in that order.
    pub fn axis_weights(&self, axis: Axis3) -> &[[PatchWeight3; 2]] {
        &self.tables[axis.index()]
    }
    pub fn cost(&self) -> PatchTraction3Cost {
        self.cost
    }
}

fn allocate<T>(count: usize) -> Result<Vec<T>, PatchTraction3Error> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| PatchTraction3Error::Allocation)?;
    Ok(result)
}

fn plan(
    shape: [usize; 3],
    cells: usize,
    patch: PeriodicPatch3,
    limits: PatchTraction3Limits,
) -> Result<(usize, u64, u64, u64), PatchTraction3Error> {
    let sum = shape[0]
        .checked_add(shape[1])
        .and_then(|n| n.checked_add(shape[2]))
        .ok_or(PatchTraction3Error::ResourceOverflow)?;
    let workspace = cells
        .checked_mul(size_of::<[u64; 3]>())
        .and_then(|n| {
            sum.checked_mul(size_of::<[PatchWeight3; 2]>())
                .and_then(|t| n.checked_add(t))
        })
        .and_then(|n| n.checked_add(64 * size_of::<Register<104>>()))
        .ok_or(PatchTraction3Error::ResourceOverflow)?;
    if workspace > limits.workspace_bytes {
        return Err(PatchTraction3Error::Workspace {
            requested: workspace,
            limit: limits.workspace_bytes,
        });
    }
    let mut mode_terms = 0_u64;
    let mut phases = 0_u64;
    let tangents = patch.tangents();
    for (axis, count) in shape.into_iter().enumerate() {
        let full =
            axis != patch.axis.index() && patch.spans[usize::from(axis == tangents[1])].is_full();
        let terms = if full {
            0
        } else {
            (count as u64)
                .checked_mul(2)
                .and_then(|n| n.checked_mul(((count - 1) / 2) as u64))
                .ok_or(PatchTraction3Error::ResourceOverflow)?
        };
        mode_terms = mode_terms
            .checked_add(terms)
            .ok_or(PatchTraction3Error::ResourceOverflow)?;
        phases = phases
            .checked_add(
                terms
                    .checked_mul(if axis == patch.axis.index() { 1 } else { 2 })
                    .ok_or(PatchTraction3Error::ResourceOverflow)?,
            )
            .ok_or(PatchTraction3Error::ResourceOverflow)?;
    }
    if mode_terms > limits.mode_terms {
        return Err(PatchTraction3Error::ModeTerms {
            requested: mode_terms,
            limit: limits.mode_terms,
        });
    }
    if phases > limits.phase_evaluations {
        return Err(PatchTraction3Error::PhaseEvaluations {
            requested: phases,
            limit: limits.phase_evaluations,
        });
    }
    Ok((
        workspace,
        (sum as u64)
            .checked_mul(2)
            .ok_or(PatchTraction3Error::ResourceOverflow)?,
        mode_terms,
        phases,
    ))
}

impl<'f, 'a> StaggeredStress3<'f, 'a> {
    /// Enclose the strict-band sharp-patch load of this actual borrowed stress.
    /// Budget credits cover sample calls, weights, modes, phases and reduction
    /// rows. Fixed 104-limb calls are bounded chunks without internal polling.
    /// Refusal leaves the frame untouched and refunds no spent work.
    pub fn patch_traction(
        &self,
        patch: PeriodicPatch3,
        limits: PatchTraction3Limits,
        budget: &mut Stokes3Budget,
    ) -> Result<PatchTraction3<'f, 'a>, PatchTraction3Error> {
        budget.charge(0)?;
        let before = budget.remaining();
        let grid = self.frame().velocity().operator().grid();
        let shape = grid.shape();
        let n = grid.cells();
        let (workspace_bytes, weight_rows, _, _) = plan(shape, n, patch, limits)?;
        let a = patch.axis.index();
        let tangents = patch.tangents();
        let lengths = [
            grid.lengths()[tangents[0]].to_bits(),
            grid.lengths()[tangents[1]].to_bits(),
        ];
        let mut tables: [Vec<[PatchWeight3; 2]>; 3] = [
            allocate(shape[0])?,
            allocate(shape[1])?,
            allocate(shape[2])?,
        ];
        let (modes, calls) = prepare_tables(shape, a, tangents, patch, &mut tables, budget)?;
        let mut samples = allocate(n)?;
        let pressure = prepare_cells(self, a, n, &mut samples, budget)?;
        let components = reduction::PreparedPatch {
            grid,
            patch,
            lengths,
            pressure: &pressure,
            samples: &samples,
            tables: [&tables[0], &tables[1], &tables[2]],
        }
        .evaluate(budget)?;
        Ok(PatchTraction3 {
            frame: self.frame(),
            patch,
            samples,
            tables,
            components,
            cost: PatchTraction3Cost {
                workspace_bytes,
                weight_rows,
                mode_terms: modes,
                phase_evaluations: calls,
                sample_rows: 2 * n as u64,
                pressure_rows: n as u64,
                reduction_rows: 3 * n as u64,
                integer_divisions: 8,
                operations: before - budget.remaining(),
            },
        })
    }
}

fn prepare_cell(
    stress: &StaggeredStress3<'_, '_>,
    a: usize,
    cell: usize,
    samples: &mut Vec<[u64; 3]>,
    pressure: &Integer,
    budget: &mut Stokes3Budget,
) -> Result<Integer, PatchTraction3Error> {
    let normal = stress.normal(cell, budget)?;
    let shear = stress.shear(cell, budget)?;
    let column = match a {
        0 => [normal[0], shear[0], shear[1]],
        1 => [shear[0], normal[1], shear[2]],
        _ => [shear[1], shear[2], normal[2]],
    };
    samples.push(column.map(f64::to_bits));
    budget.charge(1)?;
    pressure.add(&Integer::word(
        stress.frame().pressure().as_slice()[cell].to_bits(),
    )?)
}

fn prepare_cells(
    stress: &StaggeredStress3<'_, '_>,
    a: usize,
    n: usize,
    samples: &mut Vec<[u64; 3]>,
    budget: &mut Stokes3Budget,
) -> Result<Integer, PatchTraction3Error> {
    let mut pressure = Integer::zero();
    for cell in 0..n {
        pressure = prepare_cell(stress, a, cell, samples, &pressure, budget)?;
    }
    Ok(pressure)
}

fn prepare_tables(
    shape: [usize; 3],
    normal: usize,
    tangents: [usize; 2],
    patch: PeriodicPatch3,
    tables: &mut [Vec<[PatchWeight3; 2]>; 3],
    budget: &mut Stokes3Budget,
) -> Result<(u64, u64), PatchTraction3Error> {
    let mut work = weights::WeightWork {
        budget,
        modes: 0,
        calls: 0,
    };
    for axis in 0..3 {
        prepare_table(
            shape[axis],
            axis == normal,
            usize::from(axis == tangents[1]),
            patch,
            &mut tables[axis],
            &mut work,
        )?;
    }
    Ok((work.modes, work.calls))
}

fn prepare_table(
    count: usize,
    normal: bool,
    tangent: usize,
    patch: PeriodicPatch3,
    table: &mut Vec<[PatchWeight3; 2]>,
    work: &mut weights::WeightWork<'_>,
) -> Result<(), PatchTraction3Error> {
    for index in 0..count {
        let half = prepare_weight(count, index, 1, normal, tangent, patch, work)?;
        let whole = prepare_weight(count, index, 2, normal, tangent, patch, work)?;
        table.push([half, whole]);
    }
    Ok(())
}

fn prepare_weight(
    count: usize,
    index: usize,
    offset: u8,
    normal: bool,
    tangent: usize,
    patch: PeriodicPatch3,
    work: &mut weights::WeightWork<'_>,
) -> Result<PatchWeight3, PatchTraction3Error> {
    work.budget.charge(1)?;
    if normal {
        weights::point(count, index, offset, patch.plane, work)
    } else {
        weights::integral(
            count,
            index,
            offset,
            patch.starts[tangent],
            patch.spans[tangent],
            work,
        )
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn patch_allocation_failure_is_typed_before_storage_is_obtained() {
        assert!(matches!(
            super::allocate::<u64>(usize::MAX),
            Err(super::PatchTraction3Error::Allocation)
        ));
    }
}

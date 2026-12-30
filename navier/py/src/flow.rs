//! `navier.flow`: bindings for the fast incompressible solver.
//!
//! A flow has two or three axes, a type parameter in Rust and a run-time choice here.

mod field;
mod files;
mod probes;
mod report;
mod sampling;
mod setup;

use std::{num::NonZeroUsize, path::PathBuf};

use navier::flow::{
    Case, CaseError, CellVelocityError, Flow as RustFlow, FlowError, Side, StepError, TimeStep,
    Viscosity, Wall,
    diagnostics::{SpectrumError, enstrophy, q_criterion, shells, spectrum, vorticity, vorticity3},
    io::Limits,
};
use pyo3::{
    exceptions::{PyIndexError, PyMemoryError, PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyList, PyString, PyTuple},
};

use crate::convert::{extract_bounded_any_vec, extract_usize};
use field::Field;
use report::StepReport;
use setup::{Body, Domain, Drag, Fringe, Sampler, Scalar, array, attach, finite};

/// Twice 128 cells cubed, and about 400 MB for each hundred bytes that a cell takes.
const DEFAULT_MAX_CELLS: Whole = Whole(1 << 22);
/// Each face becomes a Python tuple with a second tuple for its index.
const DEFAULT_MAX_DRAG_FACES: Whole = Whole(1 << 16);
const DEFAULT_MAX_SHELLS: Whole = Whole(1 << 20);

/// An index or a number of things: a plain `int`, so no `bool`.
#[derive(Clone, Copy)]
struct Whole(usize);

impl<'py> FromPyObject<'_, 'py> for Whole {
    type Error = PyErr;

    fn extract(value: Borrowed<'_, 'py, PyAny>) -> PyResult<Self> {
        extract_usize(&value, "an index or a limit").map(Self)
    }
}

/// The same thing for a flow of two axes or of three.
#[derive(Clone, Copy)]
enum Dim<A, B> {
    Two(A),
    Three(B),
}

/// Does the same in either dimension.
macro_rules! each {
    ($of:expr, $inner:pat => $do:expr) => {
        match $of {
            Dim::Two($inner) => $do,
            Dim::Three($inner) => $do,
        }
    };
}
use each;

type AnyFlow = Dim<RustFlow<2>, RustFlow<3>>;

pub fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<Domain>()?;
    module.add_class::<Scalar>()?;
    module.add_class::<Body>()?;
    module.add_class::<Drag>()?;
    module.add_class::<Fringe>()?;
    module.add_class::<Field>()?;
    probes::register(module)?;
    module.add_class::<sampling::SampleTimes>()?;
    module.add_class::<Flow>()?;
    module.add_class::<files::Series>()?;
    module.add_class::<report::Oscillation>()?;
    module.add_class::<report::Trace>()?;
    module.add_class::<StepReport>()?;
    module.add_class::<report::EnergyLedger>()?;
    module.add_class::<report::ScalarLedger>()?;
    module.add_class::<report::ScalarStatistics>()?;
    Ok(())
}

fn refused(error: FlowError) -> PyErr {
    match error {
        FlowError::Memory(_) => PyMemoryError::new_err(error.to_string()),
        _ => PyValueError::new_err(error.to_string()),
    }
}

fn no_memory(error: std::collections::TryReserveError) -> PyErr {
    PyMemoryError::new_err(error.to_string())
}

fn not_stepped(error: StepError) -> PyErr {
    match error {
        StepError::Fixed(_)
        | StepError::Cfl(_)
        | StepError::Unstable { .. }
        | StepError::Abrupt { .. }
        | StepError::Unlimited
        | StepError::Unresolved { .. }
        | StepError::End { .. } => PyValueError::new_err(error.to_string()),
        _ => PyRuntimeError::new_err(error.to_string()),
    }
}

/// `cfl` and `dt` are two ways to say one thing.
fn time_step(cfl: Option<f64>, dt: Option<f64>) -> PyResult<TimeStep> {
    match (cfl, dt) {
        (Some(share), None) => Ok(TimeStep::Cfl(share)),
        (None, Some(dt)) => Ok(TimeStep::Fixed(dt)),
        _ => Err(PyTypeError::new_err("give either cfl or dt")),
    }
}

fn wall(name: &str) -> PyResult<Wall> {
    match name {
        "lower" => Ok(Wall::Lower),
        "upper" => Ok(Wall::Upper),
        _ => Err(PyValueError::new_err("a wall is either 'lower' or 'upper'")),
    }
}

fn cell_counts(cells: &Bound<'_, PyAny>, Whole(max_cells): Whole) -> PyResult<Vec<usize>> {
    let counts = extract_bounded_any_vec(cells, "cells", 3)?;
    let counts = counts
        .iter()
        .map(|count| extract_usize(count, "cells"))
        .collect::<PyResult<Vec<_>>>()?;
    let total = counts
        .iter()
        .try_fold(1_usize, |total, &n| total.checked_mul(n));
    if total.is_none_or(|total| total > max_cells) {
        return Err(PyValueError::new_err(format!(
            "cells {counts:?} exceed max_cells cap {max_cells}"
        )));
    }
    Ok(counts)
}

fn grid<const D: usize>(counts: &[usize]) -> PyResult<[usize; D]> {
    counts.try_into().map_err(|_| {
        let given = counts.len();
        PyValueError::new_err(format!("{given} cell counts for {D} axes"))
    })
}

/// An incompressible flow that steps in time. Uncertified.
#[pyclass(module = "navier.flow")]
pub struct Flow(AnyFlow);

impl Flow {
    fn from_case(
        py: Python<'_>,
        cells: &Bound<'_, PyAny>,
        max_cells: Whole,
        case: Case,
    ) -> PyResult<Self> {
        let cells = grid(&cell_counts(cells, max_cells)?)?;
        let flow = py
            .detach(|| case.build(cells))
            .map_err(|error| match error {
                CaseError::Flow(source) => refused(source),
                _ => PyValueError::new_err(error.to_string()),
            })?;
        Ok(Self(Dim::Two(flow.with_held_limit(DEFAULT_MAX_CELLS.0))))
    }

    fn advance(&mut self, py: Python<'_>, end: f64, size: TimeStep) -> PyResult<()> {
        each!(&mut self.0, flow => {
            while py.detach(|| flow.step_until(end, size)).map_err(not_stepped)?.is_some() {
                py.check_signals()?;
            }
        });
        Ok(())
    }

    fn missing_drag(&self, number: usize) -> PyErr {
        let count = self.drag_count();
        PyIndexError::new_err(format!("no drag {number}: the flow has {count}"))
    }

    fn axis(&self, Whole(axis): Whole) -> PyResult<usize> {
        let axes = each!(&self.0, flow => flow.velocity().layout().cells().len());
        if axis >= axes {
            return Err(PyValueError::new_err(format!(
                "no axis {axis}: the flow has {axes}"
            )));
        }
        Ok(axis)
    }
}

#[pymethods]
impl Flow {
    /// A flow at time zero, at rest or from `velocity(axis, *position)`.
    /// `body_force(axis, *position)` adds a spatial acceleration to `force`.
    /// `velocity` and `body_force` sample moving faces. The limits cover cells
    /// and faces in all drags combined. At most 1024 drags are accepted.
    #[new]
    #[pyo3(signature = (
        domain, cells, viscosity, *,
        velocity=None, force=None, body_force=None, drags=None, scalar=None,
        max_cells=DEFAULT_MAX_CELLS, max_held=DEFAULT_MAX_CELLS
    ))]
    #[expect(clippy::too_many_arguments, reason = "all but three are keywords")]
    fn new(
        py: Python<'_>,
        domain: &Domain,
        cells: &Bound<'_, PyAny>,
        viscosity: f64,
        velocity: Option<Bound<'_, PyAny>>,
        force: Option<&Bound<'_, PyAny>>,
        body_force: Option<Bound<'_, PyAny>>,
        drags: Option<&Bound<'_, PyAny>>,
        scalar: Option<&Scalar>,
        max_cells: Whole,
        max_held: Whole,
    ) -> PyResult<Self> {
        let viscosity = Viscosity::new(viscosity).map_err(refused)?;
        let counts = cell_counts(cells, max_cells)?;
        let drags = match drags {
            Some(drags) => extract_bounded_any_vec(drags, "drags", MOST_DRAGS)?,
            None => Vec::new(),
        };
        let body_force = body_force
            .map(|f| Sampler::checked(f, "body_force"))
            .transpose()?;
        // One body for both dimensions, which a closure cannot have.
        macro_rules! build {
            ($domain:expr) => {{
                let domain = $domain;
                let cells = grid(&counts)?;
                let force = force.map(|force| array(force, "force")).transpose()?;
                finite(force.as_ref().map_or(&[], |force| &force[..]), "force")?;
                let scalar = match scalar {
                    Some(scalar) => Some((scalar, scalar.check(&domain)?)),
                    None => None,
                };
                let mut flow = match velocity {
                    Some(velocity) => {
                        let start = Sampler::new(velocity);
                        let flow = RustFlow::new(domain, cells, viscosity, |axis, position| {
                            start.component(axis, position)
                        });
                        start.finish(flow)?
                    }
                    None => (py.detach(|| RustFlow::at_rest(domain, cells, viscosity)))
                        .map_err(refused)?,
                };
                if let Some(force) = force {
                    flow = flow.with_force(force).map_err(refused)?;
                }
                flow = flow.with_held_limit(max_held.0);
                for drag in &drags {
                    flow = attach(flow, drag)?;
                }
                if let Some(force) = body_force {
                    force.body_force(&mut flow)?;
                }
                match scalar {
                    Some((scalar, buoyancy)) => scalar.carried_by(py, flow, buoyancy)?,
                    None => flow,
                }
            }};
        }
        Ok(Self(match domain.0 {
            Dim::Two(domain) => Dim::Two(build!(domain)),
            Dim::Three(domain) => Dim::Three(build!(domain)),
        }))
    }

    /// A unit square initially at rest. Re uses unit lid speed and height.
    #[staticmethod]
    #[pyo3(signature = (cells, *, reynolds, max_cells=DEFAULT_MAX_CELLS))]
    fn lid_driven_cavity(
        py: Python<'_>,
        cells: &Bound<'_, PyAny>,
        reynolds: f64,
        max_cells: Whole,
    ) -> PyResult<Self> {
        Self::from_case(py, cells, max_cells, Case::LidDrivenCavity { reynolds })
    }

    /// Periodic channel initially at rest, driven by acceleration 8 * viscosity.
    /// Re uses the unit full gap and unit steady continuum centreline speed.
    /// Aspect is periodic width divided by height.
    #[staticmethod]
    #[pyo3(signature = (cells, *, reynolds, aspect, max_cells=DEFAULT_MAX_CELLS))]
    fn plane_poiseuille(
        py: Python<'_>,
        cells: &Bound<'_, PyAny>,
        reynolds: f64,
        aspect: f64,
        max_cells: Whole,
    ) -> PyResult<Self> {
        Self::from_case(
            py,
            cells,
            max_cells,
            Case::PlanePoiseuille { reynolds, aspect },
        )
    }

    /// Convection in free-fall units, initially at rest between no-slip plates
    /// at +0.5 and -0.5. The initial temperature is 0.5 - y plus a ripple
    /// perturbation * cos(2 pi x / aspect) * sin(pi y). The unit-height
    /// layer is periodic in x with width aspect.
    #[staticmethod]
    #[pyo3(signature = (cells, *, rayleigh, prandtl, aspect, perturbation, max_cells=DEFAULT_MAX_CELLS))]
    fn rayleigh_benard(
        py: Python<'_>,
        cells: &Bound<'_, PyAny>,
        rayleigh: f64,
        prandtl: f64,
        aspect: f64,
        perturbation: f64,
        max_cells: Whole,
    ) -> PyResult<Self> {
        Self::from_case(
            py,
            cells,
            max_cells,
            Case::RayleighBenard {
                rayleigh,
                prandtl,
                aspect,
                perturbation,
            },
        )
    }

    /// The box and what bounds it.
    #[getter]
    fn domain(&self) -> Domain {
        Domain(match &self.0 {
            Dim::Two(flow) => Dim::Two(*flow.domain()),
            Dim::Three(flow) => Dim::Three(*flow.domain()),
        })
    }

    /// Cells along each axis.
    #[getter]
    fn cells<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        each!(&self.0, flow => PyTuple::new(py, flow.layout().cells()))
    }

    /// Total physical cells, excluding ghosts.
    #[getter]
    fn cell_count(&self) -> usize {
        each!(&self.0, flow => flow.cell_count())
    }

    /// Faces held by all drags, counting overlaps once per drag.
    #[getter]
    fn held_face_count(&self) -> usize {
        each!(&self.0, flow => flow.held_face_count())
    }

    /// Kinematic viscosity in m²/s.
    #[getter]
    fn viscosity(&self) -> f64 {
        each!(&self.0, flow => flow.viscosity().get())
    }

    /// The uniform acceleration in m/s².
    #[getter]
    fn force(&self) -> Vec<f64> {
        each!(&self.0, flow => flow.force().to_vec())
    }

    /// That of the scalar in m²/s, or `None` if the flow carries none.
    #[getter]
    fn diffusivity(&self) -> Option<f64> {
        each!(&self.0, flow => flow.diffusivity())
    }

    /// The acceleration per unit of the scalar, or `None` if the flow carries none.
    #[getter]
    fn buoyancy(&self) -> Option<Vec<f64>> {
        each!(&self.0, flow => flow.buoyancy().map(|per_unit| per_unit.to_vec()))
    }

    /// In seconds.
    #[getter]
    fn time(&self) -> f64 {
        each!(&self.0, flow => flow.time())
    }

    /// Steps taken since time zero.
    #[getter]
    fn steps(&self) -> u64 {
        each!(&self.0, flow => flow.steps())
    }

    /// Per unit density.
    #[getter]
    fn kinetic_energy(&self) -> f64 {
        each!(&self.0, flow => flow.kinetic_energy())
    }

    /// The velocity component along `axis` on the faces across it. Entry `i` along that
    /// axis is the lower face of cell `i`.
    fn velocity(&self, py: Python<'_>, axis: Whole) -> PyResult<Field> {
        let axis = self.axis(axis)?;
        each!(&self.0, flow => py.detach(|| Field::component(flow.velocity().faces(), axis)))
            .map_err(|_| PyMemoryError::new_err("not enough memory for the field"))
    }

    /// Average opposite faces at each cell centre, on the pressure grid.
    /// Use `kinetic_energy` for the original energy. Averaging can hide motion.
    fn cell_velocity(&self, py: Python<'_>, axis: Whole) -> PyResult<Field> {
        let axis = axis.0;
        each!(&self.0, flow => py.detach(|| flow.cell_velocity(axis)).map(Field::from)).map_err(
            |error| match error {
                CellVelocityError::Memory(_) => PyMemoryError::new_err(error.to_string()),
                _ => PyValueError::new_err(error.to_string()),
            },
        )
    }

    /// The pressure of zero mean over the density, in each cell.
    fn pressure(&self, py: Python<'_>) -> PyResult<Field> {
        match &self.0 {
            Dim::Two(flow) => py.detach(|| flow.pressure()).map(Field::from),
            Dim::Three(flow) => py.detach(|| flow.pressure()).map(Field::from),
        }
        .map_err(no_memory)
    }

    /// Volume-mean velocity from the original staggered faces.
    fn bulk_velocity(&self, py: Python<'_>) -> Vec<f64> {
        each!(&self.0, flow => py.detach(|| flow.bulk_velocity()).to_vec())
    }

    /// Instantaneous spatial mean, population variance and extrema, or None.
    /// The variance can round to infinity even when the samples are finite.
    fn scalar_statistics(&self, py: Python<'_>) -> Option<report::ScalarStatistics> {
        each!(&self.0, flow => py.detach(|| flow.scalar_statistics())).map(Into::into)
    }

    /// The scalar in each cell, or `None` if the flow carries none.
    fn scalar(&self, py: Python<'_>) -> PyResult<Option<Field>> {
        each!(&self.0, flow => py.detach(|| flow.scalar().map(Field::copy).transpose()))
            .map_err(|_| PyMemoryError::new_err("not enough memory for the field"))
    }

    /// Samples of the spatial acceleration on the same faces as `velocity(axis)`.
    /// Returns None when no field is attached.
    fn body_force(&self, py: Python<'_>, axis: Whole) -> PyResult<Option<Field>> {
        let axis = self.axis(axis)?;
        each!(&self.0, flow => py.detach(|| {
            flow.body_force().map(|faces| Field::component(faces, axis)).transpose()
        }))
        .map_err(no_memory)
    }

    /// The prescribed scalar rate per second in each cell, or None.
    fn scalar_source(&self, py: Python<'_>) -> PyResult<Option<Field>> {
        each!(&self.0, flow => py.detach(|| flow.scalar_source().map(Field::copy).transpose()))
            .map_err(no_memory)
    }

    /// The prescribed condition, or None without a scalar or that wall.
    fn scalar_side<'py>(
        &self,
        py: Python<'py>,
        axis: Whole,
        side: &str,
    ) -> PyResult<Option<Bound<'py, PyAny>>> {
        let side = wall(side)?;
        let condition = each!(&self.0, flow => flow.scalar_side(axis.0, side));
        Ok(Some(match condition {
            None => return Ok(None),
            Some(Side::Insulated) => PyString::new(py, "insulated").into_any(),
            Some(Side::Held(value)) => ("held", value).into_pyobject(py)?.into_any(),
            Some(Side::Flux(value)) => ("flux", value).into_pyobject(py)?.into_any(),
        }))
    }

    /// Prescribes "insulated", ("held", value) or ("flux", inward_rate).
    fn set_scalar_side(
        &mut self,
        py: Python<'_>,
        axis: Whole,
        side: &str,
        condition: &Bound<'_, PyAny>,
    ) -> PyResult<()> {
        let axis = self.axis(axis)?;
        let side = wall(side)?;
        let condition = setup::scalar_side(condition)?;
        each!(&mut self.0, flow => py.detach(|| flow.set_scalar_side(axis, side, condition)))
            .map_err(refused)
    }

    /// Replaces the acceleration per unit of scalar between steps.
    fn set_buoyancy(&mut self, per_unit: &Bound<'_, PyAny>) -> PyResult<()> {
        each!(&mut self.0, flow => flow.set_buoyancy(setup::strict_array(per_unit, "buoyancy")?))
            .map_err(refused)
    }

    /// Replaces only the uniform acceleration in m/s².
    fn set_force(&mut self, force: &Bound<'_, PyAny>) -> PyResult<()> {
        each!(&mut self.0, flow => flow.set_force(setup::strict_array(force, "force")?))
            .map_err(refused)
    }

    /// Updates one no-slip wall's tangential velocity in m/s between steps.
    fn set_wall_velocity(
        &mut self,
        py: Python<'_>,
        axis: Whole,
        side: &str,
        velocity: &Bound<'_, PyAny>,
    ) -> PyResult<()> {
        let axis = self.axis(axis)?;
        let side = wall(side)?;
        each!(&mut self.0, flow => {
            let speed = setup::strict_array(velocity, "wall velocity")?;
            py.detach(|| flow.set_wall_velocity(axis, side, speed))
        })
        .map_err(refused)
    }

    /// Samples `force(axis, *position)` on moving faces once. On failure
    /// the previous spatial field remains in effect.
    fn set_body_force(&mut self, force: Bound<'_, PyAny>) -> PyResult<()> {
        let force = Sampler::checked(force, "body_force")?;
        each!(&mut self.0, flow => force.body_force(flow))
    }

    /// Removes the spatial field, preserving uniform acceleration and drag.
    fn clear_body_force(&mut self, py: Python<'_>) {
        each!(&mut self.0, flow => py.detach(|| flow.clear_body_force()));
    }

    /// Samples `source(*position)` once in each cell. Requires a scalar.
    /// On failure the previous source remains in effect.
    fn set_scalar_source(&mut self, source: Bound<'_, PyAny>) -> PyResult<()> {
        let source = Sampler::checked(source, "source")?;
        each!(&mut self.0, flow => source.source(flow))
    }

    /// Removes the source, preserving the transported scalar.
    fn clear_scalar_source(&mut self, py: Python<'_>) {
        each!(&mut self.0, flow => py.detach(|| flow.clear_scalar_source()));
    }

    /// Maximum absolute divergence in 1/s, or infinity for any nonfinite cell.
    fn max_divergence(&self, py: Python<'_>) -> PyResult<f64> {
        each!(&self.0, flow => py.detach(|| flow.max_divergence()).map_err(no_memory))
    }

    /// Conservative step limit in seconds. It can be infinite, or zero even for an
    /// exact bound just above the smallest subnormal. A shorter step can still be
    /// refused if the velocity changes too much within it.
    fn step_limit(&self, py: Python<'_>) -> f64 {
        each!(&self.0, flow => py.detach(|| flow.step_limit()))
    }

    /// Takes one step: `dt` seconds, or the fraction `cfl` of the step limit. If the velocity
    /// changes too much within it, `dt` is refused and `cfl` halved until it does not.
    #[pyo3(signature = (*, cfl=None, dt=None))]
    fn step(&mut self, py: Python<'_>, cfl: Option<f64>, dt: Option<f64>) -> PyResult<StepReport> {
        let size = time_step(cfl, dt)?;
        each!(&mut self.0, flow => py.detach(|| flow.step(size)))
            .map(StepReport::from)
            .map_err(not_stepped)
    }

    /// Takes the next step of a run to `end`, or returns `None` at the end. The last step
    /// is cut, or stretched by up to a part in a million, to land there exactly.
    #[pyo3(signature = (end, *, cfl=None, dt=None))]
    fn step_until(
        &mut self,
        py: Python<'_>,
        end: f64,
        cfl: Option<f64>,
        dt: Option<f64>,
    ) -> PyResult<Option<StepReport>> {
        let size = time_step(cfl, dt)?;
        each!(&mut self.0, flow => py.detach(|| flow.step_until(end, size)))
            .map(|report| report.map(StepReport::from))
            .map_err(not_stepped)
    }

    /// Steps until the time is exactly `end`. On the main thread, which is where Python
    /// handles signals, an interrupt stops it between two steps.
    #[pyo3(signature = (end, *, cfl=None, dt=None))]
    fn run_until(
        &mut self,
        py: Python<'_>,
        end: f64,
        cfl: Option<f64>,
        dt: Option<f64>,
    ) -> PyResult<()> {
        let size = time_step(cfl, dt)?;
        self.advance(py, end, size)
    }

    /// Yield each time after advancing one more interval from the initial clock.
    /// Use SampleTimes.run to keep the original grid after a restart.
    #[pyo3(signature = (interval, count, *, cfl=None, dt=None))]
    fn sample_every(
        slf: PyRef<'_, Self>,
        interval: f64,
        count: Whole,
        cfl: Option<f64>,
        dt: Option<f64>,
    ) -> PyResult<sampling::Samples> {
        let time = slf.time();
        sampling::SampleTimes::new(time, interval, count)?.start(
            slf.into(),
            time,
            time_step(cfl, dt)?,
        )
    }

    /// The number of bodies and other drags in attachment order.
    #[getter]
    fn drag_count(&self) -> usize {
        each!(&self.0, flow => flow.drags().len())
    }

    /// The number of faces held by one drag, including any shared with other drags.
    fn drag_face_count(&self, number: Whole) -> PyResult<usize> {
        each!(&self.0, flow => flow.drags().get(number.0).map(|drag| drag.face_count()))
            .ok_or_else(|| self.missing_drag(number.0))
    }

    /// Snapshot of (axis, index, rate, target velocity) in component and row order.
    /// Check the count against max_faces before creating any Python rows.
    #[pyo3(signature = (number, *, max_faces=DEFAULT_MAX_DRAG_FACES))]
    fn drag_faces<'py>(
        &self,
        py: Python<'py>,
        number: Whole,
        max_faces: Whole,
    ) -> PyResult<Bound<'py, PyList>> {
        let count = self.drag_face_count(number)?;
        if count > max_faces.0 {
            return Err(PyValueError::new_err(format!(
                "drag {} holds {count} faces, exceeding max_faces {}",
                number.0, max_faces.0
            )));
        }
        let rows = PyList::empty(py);
        each!(&self.0, flow => {
            for face in flow.drags()[number.0].faces() {
                let index = PyTuple::new(py, face.index)?;
                rows.append((face.axis, index, face.rate, face.velocity))?;
            }
        });
        Ok(rows)
    }

    /// The force of the fluid on the drag with this place in `drags`, per unit density.
    fn drag_force(&self, number: Whole) -> PyResult<Vec<f64>> {
        each!(&self.0, flow => flow.drag_force(number.0).map(|force| force.to_vec()))
            .ok_or_else(|| self.missing_drag(number.0))
    }

    /// The vorticity in each cell: about the third axis for a flow of two, along each axis
    /// for a flow of three.
    fn vorticity(&self, py: Python<'_>) -> PyResult<Vec<Field>> {
        match &self.0 {
            Dim::Two(flow) => {
                (py.detach(|| vorticity(flow.velocity()))).map(|field| vec![field.into()])
            }
            Dim::Three(flow) => (py.detach(|| vorticity3(flow.velocity())))
                .map(|fields| fields.into_iter().map(Field::from).collect()),
        }
        .map_err(no_memory)
    }

    /// The Q-criterion in each cell. For three axes only.
    fn q_criterion(&self, py: Python<'_>) -> PyResult<Field> {
        let Dim::Three(flow) = &self.0 else {
            return Err(PyValueError::new_err("the Q-criterion needs three axes"));
        };
        (py.detach(|| q_criterion(flow.velocity())))
            .map(Field::from)
            .map_err(no_memory)
    }

    /// Half the integral of the squared vorticity.
    fn enstrophy(&self, py: Python<'_>) -> f64 {
        each!(&self.0, flow => py.detach(|| enstrophy(flow.velocity())))
    }

    /// The kinetic energy that viscosity takes per second.
    fn dissipation(&self, py: Python<'_>) -> f64 {
        each!(&self.0, flow => py.detach(|| flow.dissipation()))
    }

    /// The work of the moving walls on the fluid per second.
    fn wall_power(&self, py: Python<'_>) -> f64 {
        each!(&self.0, flow => py.detach(|| flow.wall_power()))
    }

    /// The mean force per area of a wall on the fluid, over the density. `None` if there is
    /// no such wall.
    #[pyo3(signature = (axis, side))]
    fn wall_shear(&self, axis: Whole, side: &str) -> PyResult<Option<Vec<f64>>> {
        let side = wall(side)?;
        Ok(each!(&self.0, flow => flow.wall_shear(axis.0, side).map(|shear| shear.to_vec())))
    }

    /// The friction Reynolds number of a wall. `None` without that wall or viscosity.
    fn friction_reynolds(&self, axis: Whole, side: &str) -> PyResult<Option<f64>> {
        let side = wall(side)?;
        Ok(each!(&self.0, flow => flow.friction_reynolds(axis.0, side)))
    }

    /// What passes from a wall into the fluid, per area and time. `None` without a scalar or
    /// that wall.
    fn scalar_flux(&self, axis: Whole, side: &str) -> PyResult<Option<f64>> {
        let side = wall(side)?;
        Ok(each!(&self.0, flow => flow.scalar_flux(axis.0, side)))
    }

    /// The signed mean heat transfer across `axis` relative to conduction
    /// without sources. `None` unless both walls hold different scalar
    /// values and it diffuses. Use `scalar_flux` for each wall separately.
    fn nusselt(&self, axis: Whole) -> Option<f64> {
        each!(&self.0, flow => flow.nusselt(axis.0))
    }

    /// The kinetic energy by wave number: the width of a shell in rad/m, and the energy of
    /// each shell. For a box that is periodic along every axis.
    ///
    /// There are about `L * sqrt(sum(1 / h**2)) / 2` shells, with `L` the longest side and `h`
    /// the spacings. On an elongated grid that can be 1.1e8, however few its cells, so more
    /// than `max_shells` are refused.
    #[pyo3(signature = (*, max_shells=DEFAULT_MAX_SHELLS))]
    fn spectrum(&self, py: Python<'_>, max_shells: Whole) -> PyResult<(f64, Vec<f64>)> {
        let Whole(max_shells) = max_shells;
        let shells = each!(&self.0, flow => shells(flow.velocity().layout()));
        if shells > max_shells {
            return Err(PyValueError::new_err(format!(
                "the spectrum has {shells} shells, more than the max_shells cap {max_shells}"
            )));
        }
        (each!(&self.0, flow => py.detach(|| spectrum(flow.velocity()))))
            .map(|spectrum| (spectrum.spacing, spectrum.energy))
            .map_err(|error| match error {
                SpectrumError::Memory(_) => PyMemoryError::new_err(error.to_string()),
                _ => PyValueError::new_err(error.to_string()),
            })
    }

    /// Branch at this step with independent fields, forcing and walls.
    /// Preserves the clock and sampled values without replaying callbacks or
    /// projecting the velocity again. Starts on one thread. Set `threads`
    /// on the new flow to use a pool. Raises MemoryError if storage is short.
    fn fork(&self, py: Python<'_>) -> PyResult<Self> {
        py.detach(|| match &self.0 {
            Dim::Two(flow) => flow.try_fork().map(Dim::Two),
            Dim::Three(flow) => flow.try_fork().map(Dim::Three),
        })
        .map(Self)
        .map_err(refused)
    }

    /// Writes the parameters and the state to a file that `Flow.load` reads.
    /// Includes the sampled body force and scalar source, even if all zero.
    /// A failed save leaves an existing file intact.
    fn save(&self, py: Python<'_>, path: PathBuf) -> PyResult<()> {
        each!(&self.0, flow => py.detach(|| flow.save(&path)))
            .map_err(|error| files::file_error(&error, &path))
    }

    /// Restores a flow that `save` wrote, to the bit. Refuses a file with more cells, more
    /// faces in its drags or more divergence, in 1/s, than given here.
    #[staticmethod]
    #[pyo3(signature = (
        path, *, max_divergence, max_cells=DEFAULT_MAX_CELLS, max_held=DEFAULT_MAX_CELLS
    ))]
    fn load(
        py: Python<'_>,
        path: PathBuf,
        max_divergence: f64,
        max_cells: Whole,
        max_held: Whole,
    ) -> PyResult<Self> {
        let limits = Limits {
            cells: max_cells.0,
            held: max_held.0,
            divergence: max_divergence,
        };
        files::load(py, &path, limits).map(Self)
    }

    /// How many threads take each step. No number of them changes a bit of the result.
    /// At most 256, and one for every two layers of the grid across its first axis.
    #[getter]
    fn threads(&self) -> usize {
        each!(&self.0, flow => flow.threads().get())
    }

    #[setter]
    fn set_threads(&mut self, py: Python<'_>, threads: &Bound<'_, PyAny>) -> PyResult<()> {
        let threads = NonZeroUsize::new(extract_usize(threads, "threads")?)
            .ok_or_else(|| PyValueError::new_err("threads must be at least 1"))?;
        each!(&mut self.0, flow => py.detach(|| flow.set_threads(threads))).map_err(no_memory)
    }

    fn __repr__(&self) -> String {
        let cells = each!(&self.0, flow => format!("{:?}", flow.velocity().layout().cells()));
        format!(
            "Flow(cells={cells}, time={:?}, steps={})",
            self.time(),
            self.steps()
        )
    }
}

const MOST_DRAGS: usize = 1024;

//! Point and line samples, planar statistics and streaming averages.

use navier::flow::{
    Cells, FieldAverager as RustFieldAverager, LayoutMismatch, LineProbe as RustLine,
    LineProbeError, PlanarProfile as RustProfile, PointProbe as RustProbe,
    ProbeSample as RustSample, ProfileAverager as RustProfileAverager, ProfileError,
};
use pyo3::{
    exceptions::{PyMemoryError, PyValueError},
    prelude::*,
    types::{PyList, PyTuple},
};

use super::{Dim, Field, Flow, Whole, each, no_memory, setup::strict_array};
use crate::convert::try_clone_slice;

// A profile stores several fixed-point sums per layer. An elongated
// grid can reach the cell limit with almost all cells along one axis.
const DEFAULT_MAX_LAYERS: Whole = Whole(1 << 15);

pub(super) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<PointProbe>()?;
    module.add_class::<LineProbe>()?;
    module.add_class::<ProbeSample>()?;
    module.add_class::<PlanarProfile>()?;
    module.add_class::<ProfileAverager>()?;
    module.add_class::<FieldAverager>()?;
    Ok(())
}

fn mismatch(error: LayoutMismatch) -> PyErr {
    PyValueError::new_err(error.to_string())
}

fn refused(error: ProfileError) -> PyErr {
    match error {
        ProfileError::Memory(_) => PyMemoryError::new_err(error.to_string()),
        _ => PyValueError::new_err(error.to_string()),
    }
}

// Once dimensions agree, the Rust kernels check the complete layouts.
macro_rules! paired {
    ($lhs:expr, $rhs:expr, $a:ident, $b:ident => $op:expr) => {
        match ($lhs, $rhs) {
            (Dim::Two($a), Dim::Two($b)) => $op,
            (Dim::Three($a), Dim::Three($b)) => $op,
            _ => Err(LayoutMismatch.into()),
        }
    };
}

fn centered(field: &Field) -> PyResult<&Dim<Cells<2>, Cells<3>>> {
    field
        .cells()
        .ok_or_else(|| PyValueError::new_err("expected a cell-centred field"))
}

/// The time, velocity components and optional scalar at a probe.
#[pyclass(frozen, get_all, module = "navier.flow")]
pub struct ProbeSample {
    time: f64,
    velocity: Vec<f64>,
    scalar: Option<f64>,
}

impl<const D: usize> From<RustSample<D>> for ProbeSample {
    fn from(sample: RustSample<D>) -> Self {
        let RustSample {
            time,
            velocity,
            scalar,
            ..
        } = sample;
        Self {
            time,
            velocity: velocity.to_vec(),
            scalar,
        }
    }
}

/// Interpolation at one fixed position in metres, including domain endpoints.
/// A probe holds its geometry independently of the flow that defined it.
#[pyclass(frozen, module = "navier.flow")]
pub struct PointProbe(Dim<RustProbe<2>, RustProbe<3>>);

#[pymethods]
impl PointProbe {
    #[new]
    fn new(flow: &Flow, position: &Bound<'_, PyAny>) -> PyResult<Self> {
        let result = match &flow.0 {
            Dim::Two(f) => {
                RustProbe::for_flow(f, strict_array(position, "position")?).map(Dim::Two)
            }
            Dim::Three(f) => {
                RustProbe::for_flow(f, strict_array(position, "position")?).map(Dim::Three)
            }
        };
        result
            .map(Self)
            .map_err(|error| PyValueError::new_err(error.to_string()))
    }

    #[getter]
    fn position(&self) -> Vec<f64> {
        each!(&self.0, probe => probe.position().to_vec())
    }

    /// Samples a flow with the same layout and physical lengths.
    fn sample_flow(&self, flow: &Flow) -> PyResult<ProbeSample> {
        paired!(&self.0, &flow.0, p, f => p.sample_flow(f).map(ProbeSample::from)).map_err(mismatch)
    }

    /// Interpolates a cell snapshot. Within half a cell of a wall,
    /// the nearest layer supplies the boundary value.
    fn cells(&self, field: &Field) -> PyResult<f64> {
        paired!(&self.0, centered(field)?, p, c => p.cells(c)).map_err(mismatch)
    }
}

/// A straight segment of 2 to 65536 equally spaced points, endpoints included.
/// Positions are in physical coordinates. Reuse the stencils for any flow
/// with the same geometry and wall velocities. Results are independent lists.
#[pyclass(frozen, module = "navier.flow")]
pub struct LineProbe(Dim<RustLine<2>, RustLine<3>>);

fn positioned<'py, const D: usize, V: IntoPyObject<'py>>(
    py: Python<'py>,
    rows: impl Iterator<Item = ([f64; D], V)>,
) -> PyResult<Bound<'py, PyList>> {
    let result = PyList::empty(py);
    for (position, value) in rows {
        result.append((PyTuple::new(py, position)?, value))?;
    }
    Ok(result)
}

#[pymethods]
impl LineProbe {
    #[new]
    fn new(
        py: Python<'_>,
        flow: &Flow,
        start: &Bound<'_, PyAny>,
        end: &Bound<'_, PyAny>,
        count: Whole,
    ) -> PyResult<Self> {
        let line = match &flow.0 {
            Dim::Two(f) => {
                let a = strict_array(start, "start")?;
                let b = strict_array(end, "end")?;
                py.detach(|| f.probe_line(a, b, count.0)).map(Dim::Two)
            }
            Dim::Three(f) => {
                let a = strict_array(start, "start")?;
                let b = strict_array(end, "end")?;
                py.detach(|| f.probe_line(a, b, count.0)).map(Dim::Three)
            }
        };
        line.map(Self).map_err(|error| match error {
            LineProbeError::Memory(_) => PyMemoryError::new_err(error.to_string()),
            _ => PyValueError::new_err(error.to_string()),
        })
    }

    fn __len__(&self) -> usize {
        each!(&self.0, line => line.positions().len())
    }

    /// Physical positions in order from start to end.
    fn positions<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        let result = PyList::empty(py);
        each!(&self.0, line => {
            for position in line.positions() {
                result.append(PyTuple::new(py, position)?)?;
            }
        });
        Ok(result)
    }

    /// Pairs of (position, ProbeSample) from a single instant.
    fn sample_flow<'py>(&self, py: Python<'py>, flow: &Flow) -> PyResult<Bound<'py, PyList>> {
        paired!(&self.0, &flow.0, line, f =>
            line.sample_flow(f).map(|rows| {
                positioned(py, rows.map(|(p, s)| (p, ProbeSample::from(s))))
            })
        )
        .map_err(mismatch)?
    }

    /// Pairs of (position, value) for a cell-centred field such as pressure.
    /// Within half a cell of a wall the closest layer supplies the value.
    fn cells<'py>(&self, py: Python<'py>, field: &Field) -> PyResult<Bound<'py, PyList>> {
        paired!(&self.0, centered(field)?, line, c =>
            line.cells(c).map(|rows| positioned(py, rows))
        )
        .map_err(mismatch)?
    }
}

fn profile_axis(flow: &Flow, axis: Whole, max_layers: Whole) -> PyResult<usize> {
    let axis = flow.axis(axis)?;
    let layers = each!(&flow.0, f => f.velocity().layout().cells()[axis]);
    if layers > max_layers.0 {
        return Err(PyValueError::new_err(format!(
            "profile length {layers} exceeds max_layers cap {}",
            max_layers.0
        )));
    }
    Ok(axis)
}

fn vectors<'py, const D: usize>(
    py: Python<'py>,
    rows: &[[f64; D]],
) -> PyResult<Bound<'py, PyList>> {
    let result = PyList::empty(py);
    for row in rows {
        result.append(pyo3::types::PyTuple::new(py, row)?)?;
    }
    Ok(result)
}

fn profile(values: Option<&[f64]>) -> PyResult<Option<Vec<f64>>> {
    values
        .map(|v| try_clone_slice(v, "scalar profile"))
        .transpose()
}

/// One spatial average per layer normal to `axis`. Component tuples
/// use axis order. All returned lists are independent snapshots.
#[pyclass(module = "navier.flow")]
pub struct PlanarProfile(Dim<RustProfile<2>, RustProfile<3>>);

#[pymethods]
impl PlanarProfile {
    /// Allocate and sample immediately. Reuse buffers with `sample_into`.
    #[new]
    #[pyo3(signature = (flow, axis, *, max_layers=DEFAULT_MAX_LAYERS))]
    fn new(py: Python<'_>, flow: &Flow, axis: Whole, max_layers: Whole) -> PyResult<Self> {
        let axis = profile_axis(flow, axis, max_layers)?;
        py.detach(|| match &flow.0 {
            Dim::Two(f) => RustProfile::from_flow(f, axis).map(Dim::Two),
            Dim::Three(f) => RustProfile::from_flow(f, axis).map(Dim::Three),
        })
        .map(Self)
        .map_err(refused)
    }

    fn sample_into(&mut self, py: Python<'_>, flow: &Flow) -> PyResult<()> {
        py.detach(|| paired!(&mut self.0, &flow.0, p, f => p.sample_into(f)))
            .map_err(mismatch)
    }

    #[getter]
    fn axis(&self) -> usize {
        each!(&self.0, p => p.axis())
    }

    fn positions(&self) -> PyResult<Vec<f64>> {
        each!(&self.0, p => try_clone_slice(p.positions(), "layer positions"))
    }

    fn mean_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, p => vectors(py, p.mean_velocity()))
    }

    fn mean_square_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, p => vectors(py, p.mean_square_velocity()))
    }

    fn variance_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, p => vectors(py, p.variance_velocity()))
    }

    /// Covariance of each component with the normal component.
    fn reynolds_stress<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, p => vectors(py, p.reynolds_stress()))
    }

    fn mean_scalar(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, p => profile(p.mean_scalar()))
    }

    fn variance_scalar(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, p => profile(p.variance_scalar()))
    }

    /// Covariance of normal velocity and scalar within each plane.
    fn scalar_flux(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, p => profile(p.scalar_flux()))
    }
}

/// Time averages of equally weighted profiles. Scalar statistics count
/// only samples that have a scalar.
#[pyclass(module = "navier.flow")]
pub struct ProfileAverager(Dim<RustProfileAverager<2>, RustProfileAverager<3>>);

#[pymethods]
impl ProfileAverager {
    /// Allocate for the flow's layout, with no samples yet.
    #[new]
    #[pyo3(signature = (flow, axis, *, max_layers=DEFAULT_MAX_LAYERS))]
    fn new(py: Python<'_>, flow: &Flow, axis: Whole, max_layers: Whole) -> PyResult<Self> {
        let axis = profile_axis(flow, axis, max_layers)?;
        py.detach(|| match &flow.0 {
            Dim::Two(f) => RustProfileAverager::new(f.velocity().layout(), axis).map(Dim::Two),
            Dim::Three(f) => RustProfileAverager::new(f.velocity().layout(), axis).map(Dim::Three),
        })
        .map(Self)
        .map_err(refused)
    }

    #[getter]
    fn samples(&self) -> u64 {
        each!(&self.0, a => a.samples())
    }

    #[getter]
    fn axis(&self) -> usize {
        each!(&self.0, a => a.axis())
    }

    fn positions(&self) -> PyResult<Vec<f64>> {
        each!(&self.0, a => try_clone_slice(a.positions(), "layer positions"))
    }

    fn reset(&mut self, py: Python<'_>) {
        py.detach(|| each!(&mut self.0, a => a.reset()));
    }

    /// Sample directly into the averager's scratch space.
    fn record_flow(&mut self, py: Python<'_>, flow: &Flow) -> PyResult<()> {
        py.detach(|| paired!(&mut self.0, &flow.0, a, f => a.record_flow(f)))
            .map_err(refused)
    }

    fn record_profile(&mut self, py: Python<'_>, profile: &PlanarProfile) -> PyResult<()> {
        py.detach(|| paired!(&mut self.0, &profile.0, a, p => a.record_profile(p)))
            .map_err(refused)
    }

    fn mean_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, a => vectors(py, a.mean_velocity()))
    }

    /// Time average of the spatial variance within each plane.
    fn mean_variance_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, a => vectors(py, a.mean_variance_velocity()))
    }

    fn mean_reynolds_stress<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, a => vectors(py, a.mean_reynolds_stress()))
    }

    /// RMS fluctuation of each plane's mean velocity over time.
    fn temporal_rms_velocity<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(&self.0, a => {
            let mut rows = buffer(a.positions().len(), [0.0; _])?;
            a.temporal_rms_velocity_into(&mut rows).map_err(refused)?;
            vectors(py, &rows)
        })
    }

    fn mean_scalar(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, a => profile(a.mean_scalar()))
    }

    fn mean_scalar_flux(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, a => profile(a.mean_scalar_flux()))
    }

    /// RMS about the temporal mean, or None before the first scalar sample.
    fn temporal_rms_scalar(&self) -> PyResult<Option<Vec<f64>>> {
        each!(&self.0, a => {
            let Some(mean) = a.mean_scalar() else { return Ok(None) };
            let mut rows = buffer(mean.len(), 0.0)?;
            a.temporal_rms_scalar_into(&mut rows).map_err(refused)?;
            Ok(Some(rows))
        })
    }
}

fn buffer<T: Copy>(n: usize, value: T) -> PyResult<Vec<T>> {
    let mut rows = Vec::new();
    rows.try_reserve_exact(n).map_err(no_memory)?;
    rows.resize(n, value);
    Ok(rows)
}

/// Streaming mean and variance of cell-centred snapshots on one grid.
#[pyclass(module = "navier.flow")]
pub struct FieldAverager(Dim<RustFieldAverager<2>, RustFieldAverager<3>>);

#[pymethods]
impl FieldAverager {
    /// Allocate for the flow's layout, with no samples yet.
    #[new]
    fn new(py: Python<'_>, flow: &Flow) -> PyResult<Self> {
        py.detach(|| match &flow.0 {
            Dim::Two(f) => RustFieldAverager::new(f.velocity().layout()).map(Dim::Two),
            Dim::Three(f) => RustFieldAverager::new(f.velocity().layout()).map(Dim::Three),
        })
        .map(Self)
        .map_err(no_memory)
    }

    #[getter]
    fn samples(&self) -> u64 {
        each!(&self.0, a => a.samples())
    }

    fn reset(&mut self, py: Python<'_>) {
        py.detach(|| each!(&mut self.0, a => a.reset()));
    }

    fn record(&mut self, py: Python<'_>, field: &Field) -> PyResult<()> {
        let cells = centered(field)?;
        py.detach(|| paired!(&mut self.0, cells, a, c => a.record(c)))
            .map_err(refused)
    }

    fn mean(&self, py: Python<'_>) -> PyResult<Field> {
        py.detach(|| each!(&self.0, a => Field::copy(a.mean())))
            .map_err(no_memory)
    }

    /// The population variance of the samples, zero before the first.
    fn variance(&self, py: Python<'_>) -> PyResult<Field> {
        py.detach(|| {
            each!(&self.0, a => {
                let mut out = Cells::zeros(a.layout()).map_err(no_memory)?;
                a.variance_into(&mut out).map_err(mismatch)?;
                Ok(Field::from(out))
            })
        })
    }

    /// RMS fluctuation about the mean at each cell.
    fn rms(&self, py: Python<'_>) -> PyResult<Field> {
        py.detach(|| each!(&self.0, a => a.rms().map(Field::from)))
            .map_err(no_memory)
    }
}

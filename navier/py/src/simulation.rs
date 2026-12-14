//! CPython bindings for `navier` conservative periodic transport and 2D Cartesian operators.

use navier::{
    NumericalError,
    cartesian::{
        Axis, Boundary, Diffusion2 as RustDiffusion2, DiffusionError, Grid2 as RustGrid2,
        GridError, GridLimits, Projection2 as RustProjection2, ProjectionBudget, ProjectionError,
        ProjectionLimits,
    },
    periodic::PeriodicTransport as RustPeriodicTransport,
};
use pyo3::{
    exceptions::{PyMemoryError, PyOverflowError, PyRuntimeError, PyValueError},
    prelude::*,
};

use crate::convert::{extract_bounded_f64_vec, extract_u32, extract_usize, try_clone_slice};

const DEFAULT_MAX_PERIODIC_CELLS: usize = 65_536;
const HARD_MAX_PERIODIC_CELLS: usize = 1_048_576;

fn numerical_error_to_py(err: NumericalError) -> PyErr {
    match err {
        NumericalError::Parameter(_)
        | NumericalError::Shape { .. }
        | NumericalError::Negative { .. } => PyValueError::new_err(err.to_string()),
        NumericalError::Nonfinite | NumericalError::ImaginaryResidual(_) => {
            PyRuntimeError::new_err(err.to_string())
        }
    }
}

fn grid_error_to_py(err: GridError) -> PyErr {
    PyValueError::new_err(err.to_string())
}

fn diffusion_error_to_py(err: DiffusionError) -> PyErr {
    match err {
        DiffusionError::Numerical(inner) => numerical_error_to_py(inner),
        DiffusionError::Allocation => PyMemoryError::new_err(err.to_string()),
        DiffusionError::Rate { .. } | DiffusionError::Face { .. } => {
            PyRuntimeError::new_err(err.to_string())
        }
    }
}

fn projection_error_to_py(err: ProjectionError) -> PyErr {
    match err {
        ProjectionError::Shape { .. }
        | ProjectionError::Nonfinite { .. }
        | ProjectionError::Gauge
        | ProjectionError::Limits => PyValueError::new_err(err.to_string()),
        ProjectionError::Allocation => PyMemoryError::new_err(err.to_string()),
        ProjectionError::Geometry { .. }
        | ProjectionError::Arithmetic(_)
        | ProjectionError::Work
        | ProjectionError::Residual { .. }
        | ProjectionError::Energy { .. } => PyRuntimeError::new_err(err.to_string()),
    }
}

fn parse_boundary(name: &str) -> PyResult<Boundary> {
    match name {
        "periodic" => Ok(Boundary::Periodic),
        "insulated" => Ok(Boundary::Insulated),
        _ => Err(PyValueError::new_err(
            "unknown boundary: expected 'periodic' or 'insulated'",
        )),
    }
}

fn format_boundary(boundary: Boundary) -> &'static str {
    match boundary {
        Boundary::Periodic => "periodic",
        Boundary::Insulated => "insulated",
    }
}

/// Constant-coefficient advection/diffusion on a uniform periodic ring.
#[pyclass(frozen, module = "navier")]
pub struct PeriodicTransport {
    inner: RustPeriodicTransport,
}

#[pymethods]
impl PeriodicTransport {
    /// Construct a ring with at least three equal-volume cells and positive length.
    #[new]
    #[pyo3(signature = (cells, length, diffusivity, velocity, *, max_cells=None))]
    fn new(
        py: Python<'_>,
        cells: &Bound<'_, PyAny>,
        length: f64,
        diffusivity: f64,
        velocity: f64,
        max_cells: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let cells = extract_usize(cells, "cells")?;
        let max_cells = match max_cells {
            Some(obj) => extract_usize(obj, "max_cells")?,
            None => DEFAULT_MAX_PERIODIC_CELLS,
        };
        if cells > HARD_MAX_PERIODIC_CELLS {
            return Err(PyValueError::new_err(format!(
                "cells {cells} exceeds library hard ceiling {HARD_MAX_PERIODIC_CELLS}"
            )));
        }
        if cells > max_cells {
            return Err(PyValueError::new_err(format!(
                "cells {cells} exceeds max_cells cap {max_cells}"
            )));
        }
        let inner = py
            .detach(|| RustPeriodicTransport::new(cells, length, diffusivity, velocity))
            .map_err(numerical_error_to_py)?;
        Ok(Self { inner })
    }

    /// Number of equal-volume cells on the ring.
    #[getter]
    fn cells(&self) -> usize {
        self.inner.cells()
    }

    /// Total ring circumference in metres.
    #[getter]
    fn length(&self) -> f64 {
        self.inner.length()
    }

    /// Signed advection velocity in metres per second.
    #[getter]
    fn velocity(&self) -> f64 {
        self.inner.velocity()
    }

    /// Zero-current, dilute 1:1 binary electrolyte ambipolar diffusivity.
    #[staticmethod]
    fn ambipolar(d_plus: f64, d_minus: f64) -> PyResult<f64> {
        RustPeriodicTransport::ambipolar(d_plus, d_minus).map_err(numerical_error_to_py)
    }

    /// Evaluate the conservative physical-space ODE right-hand side.
    fn rhs(&self, values: &Bound<'_, PyAny>) -> PyResult<Vec<f64>> {
        let values =
            extract_bounded_f64_vec(values, "values", self.inner.cells().saturating_add(1))?;
        self.inner.rhs(&values).map_err(numerical_error_to_py)
    }

    /// Apply the discrete generator exponential `exp(dt * A)` to `values`.
    fn evolve(&self, py: Python<'_>, values: &Bound<'_, PyAny>, dt: f64) -> PyResult<Vec<f64>> {
        let values =
            extract_bounded_f64_vec(values, "values", self.inner.cells().saturating_add(1))?;
        py.detach(|| self.inner.evolve(&values, dt))
            .map_err(numerical_error_to_py)
    }

    /// Diagnostic Fourier-collocation heat evolution (for comparison only).
    fn spectral_heat_diagnostic(
        &self,
        py: Python<'_>,
        values: &Bound<'_, PyAny>,
        dt: f64,
    ) -> PyResult<Vec<f64>> {
        let values =
            extract_bounded_f64_vec(values, "values", self.inner.cells().saturating_add(1))?;
        py.detach(|| self.inner.spectral_heat_diagnostic(&values, dt))
            .map_err(numerical_error_to_py)
    }

    fn __repr__(&self) -> String {
        format!(
            "PeriodicTransport(cells={}, length={}, velocity={})",
            self.inner.cells(),
            self.inner.length(),
            self.inner.velocity()
        )
    }
}

/// Uniform 2D Cartesian grid ordered row-major by `cell = y * nx + x`.
///
/// Face arrays (`face_count` entries) interleave each cell's outgoing positive-x face
/// `(x, y) -> (x + 1, y)` followed by its outgoing positive-y face `(x, y) -> (x, y + 1)`.
/// Periodic boundary seams appear once on the last cell along that axis wrapping back to
/// coordinate 0; insulated exterior faces are omitted. Positive face velocities point in
/// the `+x` or `+y` direction (out of `tail`, into `head`).
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct Grid2 {
    inner: RustGrid2,
}

#[pymethods]
impl Grid2 {
    /// Construct a validated 2D Cartesian grid within explicit cell and face ceilings.
    #[new]
    #[pyo3(signature = (shape, lengths, boundaries=("periodic", "periodic"), *, max_cells=None, max_faces=None))]
    fn new(
        shape: (Bound<'_, PyAny>, Bound<'_, PyAny>),
        lengths: (f64, f64),
        boundaries: (&str, &str),
        max_cells: Option<&Bound<'_, PyAny>>,
        max_faces: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let nx = extract_usize(&shape.0, "shape[0]")?;
        let ny = extract_usize(&shape.1, "shape[1]")?;
        let bx = parse_boundary(boundaries.0)?;
        let by = parse_boundary(boundaries.1)?;
        let limits = GridLimits {
            cells: match max_cells {
                Some(obj) => extract_usize(obj, "max_cells")?,
                None => 65_536,
            },
            faces: match max_faces {
                Some(obj) => extract_usize(obj, "max_faces")?,
                None => 131_072,
            },
        };
        let inner = RustGrid2::new([nx, ny], [lengths.0, lengths.1], [bx, by], limits)
            .map_err(grid_error_to_py)?;
        Ok(Self { inner })
    }

    /// Grid dimensions `(nx, ny)`.
    #[getter]
    fn shape(&self) -> (usize, usize) {
        let [nx, ny] = self.inner.shape();
        (nx, ny)
    }

    /// Cell spacings `(hx, hy)` in metres.
    #[getter]
    fn spacing(&self) -> (f64, f64) {
        let [hx, hy] = self.inner.spacing();
        (hx, hy)
    }

    /// Axis boundary conditions `('periodic' | 'insulated', 'periodic' | 'insulated')`.
    #[getter]
    fn boundaries(&self) -> (&'static str, &'static str) {
        let [bx, by] = self.inner.boundaries();
        (format_boundary(bx), format_boundary(by))
    }

    /// Total cell count `nx * ny`.
    #[getter]
    fn cells(&self) -> usize {
        self.inner.cells()
    }

    /// Total oriented face count.
    #[getter]
    fn face_count(&self) -> usize {
        self.inner.face_count()
    }

    fn __repr__(&self) -> String {
        let (nx, ny) = self.shape();
        let (bx, by) = self.boundaries();
        format!("Grid2(shape=({nx}, {ny}), boundaries=({bx:?}, {by:?}))")
    }
}

/// Conservative 2D Cartesian diffusion operator at stored nonnegative rates `D / h_axis^2`.
#[pyclass(frozen, module = "navier")]
pub struct Diffusion2 {
    inner: RustDiffusion2,
}

#[pymethods]
impl Diffusion2 {
    /// Construct a 2D diffusion operator on `grid` with nonnegative `diffusivity`.
    #[new]
    fn new(grid: &Grid2, diffusivity: f64) -> PyResult<Self> {
        let inner =
            RustDiffusion2::new(grid.inner.clone(), diffusivity).map_err(diffusion_error_to_py)?;
        Ok(Self { inner })
    }

    /// Copy of the owning 2D grid.
    #[getter]
    fn grid(&self) -> Grid2 {
        Grid2 {
            inner: self.inner.grid().clone(),
        }
    }

    /// Active per-axis transfer rates `(rate_x, rate_y)`.
    #[getter]
    fn rates(&self) -> (Option<f64>, Option<f64>) {
        (self.inner.rate(Axis::X), self.inner.rate(Axis::Y))
    }

    /// Validate nonnegative cell amounts and compute conservative amount rates.
    fn rhs(&self, amounts: &Bound<'_, PyAny>) -> PyResult<Vec<f64>> {
        let amounts = extract_bounded_f64_vec(
            amounts,
            "amounts",
            self.inner.grid().cells().saturating_add(1),
        )?;
        let checked = self.inner.amounts(amounts).map_err(diffusion_error_to_py)?;
        let rates = checked.rhs().map_err(diffusion_error_to_py)?;
        try_clone_slice(rates.as_slice(), "diffusion rates")
    }
}

/// Measured result and receipt from a committed 2D Hodge projection step.
#[pyclass(frozen, module = "navier")]
pub struct ProjectionResult {
    velocity: Vec<f64>,
    potential: Vec<f64>,
    iterations: u32,
    phases: u32,
    initial_divergence: f64,
    final_divergence: f64,
    relative_energy_change: f64,
}

#[pymethods]
impl ProjectionResult {
    /// Projected face velocities.
    #[getter]
    fn velocity(&self) -> PyResult<Vec<f64>> {
        try_clone_slice(&self.velocity, "projected velocity")
    }

    /// Cell-centered projection potential (pinned to zero at cell 0).
    #[getter]
    fn potential(&self) -> PyResult<Vec<f64>> {
        try_clone_slice(&self.potential, "projection potential")
    }

    /// Krylov iterations executed.
    #[getter]
    fn iterations(&self) -> u32 {
        self.iterations
    }

    /// Total budgeted phases charged.
    #[getter]
    fn phases(&self) -> u32 {
        self.phases
    }

    /// Measured divergence norm prior to projection.
    #[getter]
    fn initial_divergence(&self) -> f64 {
        self.initial_divergence
    }

    /// Measured divergence norm after projection.
    #[getter]
    fn final_divergence(&self) -> f64 {
        self.final_divergence
    }

    /// Measured relative squared-speed change.
    #[getter]
    fn relative_energy_change(&self) -> f64 {
        self.relative_energy_change
    }
}

/// 2D discrete divergence and pressure-projection operator on a [`Grid2`].
#[pyclass(frozen, module = "navier")]
pub struct Projection2 {
    inner: RustProjection2,
}

#[pymethods]
impl Projection2 {
    /// Construct a 2D projection operator on `grid`.
    #[new]
    fn new(grid: &Grid2) -> PyResult<Self> {
        let inner = RustProjection2::new(grid.inner.clone()).map_err(projection_error_to_py)?;
        Ok(Self { inner })
    }

    /// Copy of the owning 2D grid.
    #[getter]
    fn grid(&self) -> Grid2 {
        Grid2 {
            inner: self.inner.grid().clone(),
        }
    }

    /// Compute the discrete cell divergence of `face_velocity`.
    ///
    /// `face_velocity` uses the grid's interleaved face layout: iterating cells in row-major
    /// order (`cell = y * nx + x`), each cell emits its outgoing `+x` face then its outgoing
    /// `+y` face, wrapping once on periodic seams and omitting insulated exterior faces.
    /// Positive velocity is oriented from `tail` to `head` (`+x` / `+y`), contributing
    /// `+v / h_axis` to `tail` and `-v / h_axis` to `head`.
    fn divergence(&self, face_velocity: &Bound<'_, PyAny>) -> PyResult<Vec<f64>> {
        let face_velocity = extract_bounded_f64_vec(
            face_velocity,
            "face_velocity",
            self.inner.grid().face_count().saturating_add(1),
        )?;
        let vel = self
            .inner
            .velocity(face_velocity)
            .map_err(projection_error_to_py)?;
        let div = vel.divergence().map_err(projection_error_to_py)?;
        try_clone_slice(div.as_slice(), "divergence")
    }

    /// Project `face_velocity` onto discrete divergence-free space under explicit limits and budget.
    ///
    /// Uses the same interleaved row-major `(+x, +y)` face layout as `divergence`.
    /// When `budget_phases` is omitted, defaults to `2 + 2 * max_iterations` (matching the
    /// solver's two setup phases plus two phases per Krylov iteration). Releases the GIL
    /// around Krylov arithmetic; on the main Python thread, checks Python signals between
    /// iterations so `KeyboardInterrupt` cancels long solves promptly (calls on background
    /// threads run to completion).
    #[pyo3(signature = (face_velocity, *, max_divergence=1e-10, max_relative_energy_growth=1e-9, max_iterations=None, budget_phases=None))]
    fn project(
        &self,
        py: Python<'_>,
        face_velocity: &Bound<'_, PyAny>,
        max_divergence: f64,
        max_relative_energy_growth: f64,
        max_iterations: Option<&Bound<'_, PyAny>>,
        budget_phases: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<ProjectionResult> {
        let face_velocity = extract_bounded_f64_vec(
            face_velocity,
            "face_velocity",
            self.inner.grid().face_count().saturating_add(1),
        )?;
        let max_iterations = match max_iterations {
            Some(obj) => extract_u32(obj, "max_iterations")?,
            None => 1_000,
        };
        let budget_phases = match budget_phases {
            Some(obj) => extract_u32(obj, "budget_phases")?,
            None => max_iterations
                .checked_mul(2)
                .and_then(|v| v.checked_add(2))
                .ok_or_else(|| {
                    PyOverflowError::new_err(
                        "default budget_phases overflowed u32 for max_iterations",
                    )
                })?,
        };
        let limits =
            ProjectionLimits::new(max_divergence, max_relative_energy_growth, max_iterations)
                .map_err(projection_error_to_py)?;
        py.detach(|| -> PyResult<ProjectionResult> {
            let mut budget = ProjectionBudget::new(budget_phases);
            let mut vel = self
                .inner
                .velocity(face_velocity)
                .map_err(projection_error_to_py)?;
            let prepared = vel
                .prepare_with_checkpoint(limits, &mut budget, || {
                    // Use fallible attachment so calls from CPython __del__ finalizers
                    // during interpreter shutdown skip signal polling instead of panicking.
                    match Python::try_attach(|py| py.check_signals()) {
                        Some(Err(err)) => Err(err),
                        Some(Ok(())) | None => Ok(()),
                    }
                })?
                .map_err(projection_error_to_py)?;
            let outcome = prepared.commit();
            let receipt = outcome.receipt;
            let mut velocity = Vec::new();
            velocity
                .try_reserve_exact(vel.as_slice().len())
                .map_err(|_| projection_error_to_py(ProjectionError::Allocation))?;
            velocity.extend_from_slice(vel.as_slice());
            let mut potential = Vec::new();
            potential
                .try_reserve_exact(outcome.potential.as_slice().len())
                .map_err(|_| projection_error_to_py(ProjectionError::Allocation))?;
            potential.extend_from_slice(outcome.potential.as_slice());
            Ok(ProjectionResult {
                velocity,
                potential,
                iterations: receipt.iterations(),
                phases: receipt.phases(),
                initial_divergence: receipt.initial_divergence(),
                final_divergence: receipt.final_divergence(),
                relative_energy_change: receipt.relative_energy_change(),
            })
        })
    }
}

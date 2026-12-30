//! Step reports and sampled signals.

use navier::flow::{
    EnergyLedger as RustEnergyLedger, ScalarLedger as RustScalarLedger,
    ScalarStatistics as RustScalarStatistics, StepReport as RustStepReport,
    diagnostics::{Oscillation as RustOscillation, Trace as RustTrace, TraceError},
};
use pyo3::{
    exceptions::{PyIndexError, PyMemoryError, PyOverflowError, PyRuntimeError, PyValueError},
    prelude::*,
};

use super::Whole;

use crate::convert::extract_bounded_vec;

/// The kinetic energy of one step and what changed it, per unit density.
#[pyclass(frozen, get_all, module = "navier.flow")]
#[derive(Debug, Clone, Copy)]
pub struct EnergyLedger {
    before: f64,
    after: f64,
    dissipated: f64,
    wall_work: f64,
    force_work: f64,
    drag_work: f64,
    buoyancy_work: f64,
    driven_work: f64,
    residual: f64,
}

impl From<RustEnergyLedger> for EnergyLedger {
    fn from(ledger: RustEnergyLedger) -> Self {
        let residual = ledger.residual();
        let RustEnergyLedger {
            before,
            after,
            dissipated,
            wall_work,
            force_work,
            drag_work,
            buoyancy_work,
            driven_work,
            ..
        } = ledger;
        Self {
            before,
            after,
            dissipated,
            wall_work,
            force_work,
            drag_work,
            buoyancy_work,
            driven_work,
            residual,
        }
    }
}

/// Spatial mean, population variance and extrema of the carried scalar.
#[pyclass(frozen, get_all, module = "navier.flow")]
#[derive(Debug, Clone, Copy)]
pub struct ScalarStatistics {
    mean: f64,
    variance: f64,
    minimum: f64,
    maximum: f64,
}

impl From<RustScalarStatistics> for ScalarStatistics {
    fn from(s: RustScalarStatistics) -> Self {
        Self {
            mean: s.mean,
            variance: s.variance,
            minimum: s.minimum,
            maximum: s.maximum,
        }
    }
}

/// Scalar integrals over one step, with wall inflow and volumetric source separated.
#[pyclass(frozen, get_all, module = "navier.flow")]
#[derive(Debug, Clone, Copy)]
pub struct ScalarLedger {
    before: f64,
    after: f64,
    inflow: f64,
    source: f64,
    residual: f64,
}

impl From<RustScalarLedger> for ScalarLedger {
    fn from(ledger: RustScalarLedger) -> Self {
        let residual = ledger.residual();
        let RustScalarLedger {
            before,
            after,
            inflow,
            source,
            ..
        } = ledger;
        Self {
            before,
            after,
            inflow,
            source,
            residual,
        }
    }
}

/// What a committed step did.
#[pyclass(frozen, get_all, module = "navier.flow")]
#[derive(Debug, Clone, Copy)]
pub struct StepReport {
    step: u64,
    time: f64,
    dt: f64,
    energy: EnergyLedger,
    scalar: Option<ScalarLedger>,
}

impl From<RustStepReport> for StepReport {
    fn from(report: RustStepReport) -> Self {
        let RustStepReport {
            step,
            time,
            dt,
            energy,
            scalar,
            ..
        } = report;
        Self {
            step,
            time,
            dt,
            energy: energy.into(),
            scalar: scalar.map(ScalarLedger::from),
        }
    }
}

/// How a signal swings, over a whole number of its periods.
#[pyclass(frozen, get_all, module = "navier.flow")]
#[derive(Debug, Clone, Copy)]
pub struct Oscillation {
    mean: f64,
    deviation: f64,
    frequency: f64,
    periods: usize,
}

const MOST_SAMPLES: usize = 1 << 24;

#[pymethods]
impl Oscillation {
    /// Of at most 2**24 `samples`, each a time and a value, in the order of time. `None` if they hold no
    /// whole period, if a number is not finite or beyond 1e100, if two times are less than
    /// 1e-100 apart, or if all values are.
    #[staticmethod]
    fn of(py: Python<'_>, samples: &Bound<'_, PyAny>) -> PyResult<Option<Self>> {
        let sample = |sample: Bound<'_, PyAny>| sample.extract::<(f64, f64)>();
        let samples = extract_bounded_vec(samples, "samples", MOST_SAMPLES, sample)?;
        Ok(py.detach(|| RustOscillation::of(&samples)).map(Self::from))
    }

    fn __repr__(&self) -> String {
        format!("{self:?}")
    }
}

impl From<RustOscillation> for Oscillation {
    fn from(signal: RustOscillation) -> Self {
        Self {
            mean: signal.mean,
            deviation: signal.deviation,
            frequency: signal.frequency,
            periods: signal.periods,
        }
    }
}

fn rejected_trace(error: TraceError) -> PyErr {
    match error {
        TraceError::Memory(_) => PyMemoryError::new_err(error.to_string()),
        _ => PyValueError::new_err(error.to_string()),
    }
}

/// A bounded sequence of (time, value) pairs, indexed in measurement order.
/// Iterators cover the readings present when iteration starts.
/// Reserve at most 2**24 readings. A full trace refuses additional samples.
#[pyclass(module = "navier.flow")]
pub struct Trace {
    series: RustTrace,
    generation: u64,
}

#[pymethods]
impl Trace {
    #[new]
    fn new(capacity: Whole) -> PyResult<Self> {
        if capacity.0 > MOST_SAMPLES {
            return Err(PyValueError::new_err("trace capacity exceeds 2**24"));
        }
        Ok(Self {
            series: RustTrace::new(capacity.0).map_err(rejected_trace)?,
            generation: 0,
        })
    }

    #[getter]
    fn capacity(&self) -> usize {
        self.series.capacity()
    }

    fn __len__(&self) -> usize {
        self.series.samples().len()
    }

    fn __getitem__(&self, index: isize) -> PyResult<(f64, f64)> {
        // Keep PyO3's default slots so indexing from either protocol
        // adjusts a negative offset exactly once, including isize::MIN.
        let samples = self.series.samples();
        let base = if index < 0 { samples.len() } else { 0 };
        base.checked_add_signed(index)
            .and_then(|i| samples.get(i))
            .copied()
            .ok_or_else(|| PyIndexError::new_err("trace index out of range"))
    }

    fn __iter__(slf: PyRef<'_, Self>) -> Readings {
        Readings::new(slf, false)
    }

    fn __reversed__(slf: PyRef<'_, Self>) -> Readings {
        Readings::new(slf, true)
    }

    /// Append one finite observation at a strictly increasing time.
    fn record(&mut self, time: f64, value: f64) -> PyResult<()> {
        self.series.record(time, value).map_err(rejected_trace)
    }

    /// Reuse the storage. A pending iterator cannot cross into the new run.
    fn reset(&mut self) -> PyResult<()> {
        self.generation = self
            .generation
            .checked_add(1)
            .ok_or_else(|| PyOverflowError::new_err("trace reset limit reached"))?;
        self.series.reset();
        Ok(())
    }

    /// Measure complete periods under the same conditions as Oscillation.of.
    fn oscillation(&self, py: Python<'_>) -> Option<Oscillation> {
        py.detach(|| self.series.oscillation())
            .map(Oscillation::from)
    }

    /// Mean over elapsed time with linear interpolation between readings.
    /// Choose 2 through capacity. Returns None until the window fills.
    fn time_mean(&self, py: Python<'_>, last: Whole) -> PyResult<Option<f64>> {
        py.detach(|| self.series.time_mean(last.0))
            .map_err(rejected_trace)
    }

    /// Signed trapezoidal time integral. Rounds once, possibly to infinity.
    /// Choose 2 through capacity. Returns None until the window fills.
    fn time_integral(&self, py: Python<'_>, last: Whole) -> PyResult<Option<f64>> {
        py.detach(|| self.series.time_integral(last.0))
            .map_err(rejected_trace)
    }

    /// Is the range of the last readings at most absolute + relative * peak magnitude?
    /// Both tolerances are nonnegative. Returns None until the window fills.
    /// This tests a sampled signal and cannot establish convergence of the flow.
    #[pyo3(signature = (last, *, absolute=0.0, relative=0.0))]
    fn is_steady(
        &self,
        py: Python<'_>,
        last: Whole,
        absolute: f64,
        relative: f64,
    ) -> PyResult<Option<bool>> {
        py.detach(|| self.series.is_steady(last.0, absolute, relative))
            .map_err(rejected_trace)
    }
}

// Borrow only while copying a pair. A live iterator sees the original
// prefix, even if recording continues between two reads.
#[pyclass(module = "navier.flow")]
struct Readings {
    trace: Py<Trace>,
    generation: u64,
    indices: std::ops::Range<usize>,
    reverse: bool,
}

impl Readings {
    fn new(trace: PyRef<'_, Trace>, reverse: bool) -> Self {
        Self {
            generation: trace.generation,
            indices: 0..trace.series.samples().len(),
            trace: trace.into(),
            reverse,
        }
    }
}

#[pymethods]
impl Readings {
    fn __iter__(slf: PyRef<'_, Self>) -> PyRef<'_, Self> {
        slf
    }

    fn __next__(&mut self, py: Python<'_>) -> PyResult<Option<(f64, f64)>> {
        if self.indices.is_empty() {
            return Ok(None);
        }
        let trace = self.trace.try_borrow(py)?;
        if trace.generation != self.generation {
            return Err(PyRuntimeError::new_err("trace reset during iteration"));
        }
        let index = if self.reverse {
            self.indices.next_back()
        } else {
            self.indices.next()
        };
        Ok(index.map(|i| trace.series.samples()[i]))
    }
}

macro_rules! shown {
    ($($class:ty),*) => {$(
        #[pymethods]
        impl $class {
            fn __repr__(&self) -> String {
                format!("{self:?}")
            }
        }
    )*};
}
shown!(EnergyLedger, ScalarLedger, StepReport);

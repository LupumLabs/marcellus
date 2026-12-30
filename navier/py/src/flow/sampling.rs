//! Physical sampling grids and interruptible runs over the live Python flow.

use std::iter::Peekable;

use navier::flow::{SampleTimes as RustTimes, SamplingError, TimeStep};
use pyo3::{
    exceptions::{PyOverflowError, PyRuntimeError, PyValueError},
    prelude::*,
};

use super::{Flow, Whole, not_stepped, time_step};

fn invalid(error: SamplingError) -> PyErr {
    PyValueError::new_err(error.to_string())
}

/// Absolute output times in seconds, starting one interval after the origin.
/// The same grid can be reused across runs and checkpoints. Give a count
/// from 1 through 2**32 - 1. Larger counts raise OverflowError.
#[pyclass(frozen, module = "navier.flow")]
pub(super) struct SampleTimes(RustTimes);

#[pymethods]
impl SampleTimes {
    #[new]
    pub(super) fn new(origin: f64, interval: f64, count: Whole) -> PyResult<Self> {
        let count = u32::try_from(count.0)
            .map_err(|_| PyOverflowError::new_err("count exceeds 4294967295"))?;
        RustTimes::new(origin, interval, count)
            .map(Self)
            .map_err(invalid)
    }

    fn __iter__(&self) -> Times {
        Times(self.0.clone())
    }

    /// Yield the future target times, advancing the flow before each yield.
    /// Inspect the flow or take a snapshot before requesting the next time.
    #[pyo3(signature = (flow, *, cfl=None, dt=None))]
    fn run(
        &self,
        py: Python<'_>,
        flow: Py<Flow>,
        cfl: Option<f64>,
        dt: Option<f64>,
    ) -> PyResult<Samples> {
        let time = flow.try_borrow(py)?.time();
        self.start(flow, time, time_step(cfl, dt)?)
    }
}

impl SampleTimes {
    pub(super) fn start(&self, flow: Py<Flow>, time: f64, size: TimeStep) -> PyResult<Samples> {
        size.validate().map_err(not_stepped)?;
        Ok(Samples {
            times: self.0.clone().after(time).map_err(invalid)?.peekable(),
            flow: Some(flow),
            expected: time,
            size,
        })
    }
}

#[pyclass(module = "navier.flow")]
struct Times(RustTimes);

#[pymethods]
impl Times {
    fn __iter__(slf: PyRef<'_, Self>) -> PyRef<'_, Self> {
        slf
    }

    fn __next__(&mut self) -> Option<f64> {
        self.0.next()
    }
}

#[pyclass(module = "navier.flow")]
pub(super) struct Samples {
    times: Peekable<RustTimes>,
    flow: Option<Py<Flow>>,
    expected: f64,
    size: TimeStep,
}

#[pymethods]
impl Samples {
    fn __iter__(slf: PyRef<'_, Self>) -> PyRef<'_, Self> {
        slf
    }

    fn __next__(&mut self, py: Python<'_>) -> PyResult<Option<f64>> {
        let Some(&end) = self.times.peek() else {
            self.flow = None;
            return Ok(None);
        };
        let mut flow = self
            .flow
            .as_ref()
            .expect("a pending run owns its flow")
            .try_borrow_mut(py)?;
        if flow.time() != self.expected {
            return Err(PyRuntimeError::new_err(
                "flow advanced outside this sampling run",
            ));
        }
        let result = flow.advance(py, end, self.size);
        // A Python signal can interrupt even the last step. Leave this
        // target pending until it has actually been yielded.
        self.expected = flow.time();
        result?;
        Ok(self.times.next())
    }
}

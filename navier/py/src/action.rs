//! CPython bindings for `navier-action` exact rational action benchmark certification.

use navier_action::{
    benchmarks::{
        run_anisotropic_corner, run_forced_jump, run_one_cell_radial, run_two_cell_stopping,
    },
    producer::ProducerError,
};
use navier_core::WorkBudget;
use num_rational::BigRational;
use pyo3::{
    exceptions::{PyRuntimeError, PyValueError},
    prelude::*,
};

use crate::convert::{big_rational_to_fraction, extract_i128, extract_usize};

/// Certified exact rational action bracket `[lower, upper]` from `navier-action`.
#[pyclass(frozen, module = "navier")]
pub struct ActionBenchmarkResult {
    name: &'static str,
    model_id_hex: String,
    lower: BigRational,
    upper: BigRational,
    dual_sign_checks: usize,
    primal_sign_checks: usize,
    dual_read_words: u64,
    primal_read_words: u64,
}

#[pymethods]
impl ActionBenchmarkResult {
    /// Benchmark name.
    #[getter]
    fn name(&self) -> &'static str {
        self.name
    }

    /// Hex-encoded canonical identity of the certified `SlabModel`.
    #[getter]
    fn model_id_hex(&self) -> &str {
        &self.model_id_hex
    }

    /// Exact certified lower bound as a `fractions.Fraction`.
    #[getter]
    fn lower(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        big_rational_to_fraction(py, &self.lower)
    }

    /// Exact certified upper bound as a `fractions.Fraction`.
    #[getter]
    fn upper(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        big_rational_to_fraction(py, &self.upper)
    }

    /// Exact duality gap `upper - lower` as a `fractions.Fraction`.
    #[getter]
    fn gap(&self, py: Python<'_>) -> PyResult<Py<PyAny>> {
        let gap = &self.upper - &self.lower;
        big_rational_to_fraction(py, &gap)
    }

    /// Number of exact `unit_sign` checks replayed for the dual lower bound.
    #[getter]
    fn dual_sign_checks(&self) -> usize {
        self.dual_sign_checks
    }

    /// Number of exact `unit_sign` checks replayed for the primal upper bound.
    #[getter]
    fn primal_sign_checks(&self) -> usize {
        self.primal_sign_checks
    }

    /// Metered logical read words billed for dual verification.
    #[getter]
    fn dual_read_words(&self) -> u64 {
        self.dual_read_words
    }

    /// Metered logical read words billed for primal verification and bracket pairing.
    #[getter]
    fn primal_read_words(&self) -> u64 {
        self.primal_read_words
    }

    fn __repr__(&self) -> String {
        format!(
            "ActionBenchmarkResult(name={:?}, lower={}, upper={})",
            self.name, self.lower, self.upper
        )
    }
}

/// Run and certify one of Navier's built-in exact rational two-slab action benchmarks.
///
/// Supported names: `'forced_jump'`, `'anisotropic_corner'`, `'two_cell_stopping'`,
/// and `'one_cell_radial'`. Runs on the dedicated 2 MiB native worker thread while
/// releasing the GIL so small-stack Python threads never overflow the native stack.
#[pyfunction]
#[pyo3(signature = (name, *, degree=None, quant_den=None))]
pub fn certify_action_benchmark(
    py: Python<'_>,
    name: &str,
    degree: Option<&Bound<'_, PyAny>>,
    quant_den: Option<&Bound<'_, PyAny>>,
) -> PyResult<ActionBenchmarkResult> {
    if name != "one_cell_radial" && (degree.is_some() || quant_den.is_some()) {
        return Err(PyValueError::new_err(
            "degree and quant_den are only supported for 'one_cell_radial'",
        ));
    }
    let canonical_name: &'static str = match name {
        "forced_jump" => "forced_jump",
        "anisotropic_corner" => "anisotropic_corner",
        "two_cell_stopping" => "two_cell_stopping",
        "one_cell_radial" => "one_cell_radial",
        _ => {
            return Err(PyValueError::new_err(
                "unknown benchmark: expected 'forced_jump', 'anisotropic_corner', 'two_cell_stopping', or 'one_cell_radial'",
            ));
        }
    };
    let degree = match degree {
        Some(obj) => extract_usize(obj, "degree")?,
        None => 6,
    };
    let quant_den = match quant_den {
        Some(obj) => extract_i128(obj, "quant_den")?,
        None => 10_000,
    };
    let outcome = crate::unit_sign::run_with_kernel_stack(py, move || {
        let budget = WorkBudget::UNBOUNDED;
        match canonical_name {
            "forced_jump" => run_forced_jump(budget),
            "anisotropic_corner" => run_anisotropic_corner(budget),
            "two_cell_stopping" => run_two_cell_stopping(budget),
            "one_cell_radial" => run_one_cell_radial(degree, quant_den, budget),
            _ => unreachable!("canonical_name validated above"),
        }
    })?;
    let (bracket, dual_usage, primal_usage) = outcome.map_err(|err| match err {
        ProducerError::InvalidInput(_) | ProducerError::Model(_) => {
            PyValueError::new_err(format!("invalid benchmark input: {err}"))
        }
        other => PyRuntimeError::new_err(format!("certification failed: {other}")),
    })?;
    let id_hex: String = bracket
        .lower()
        .model_id()
        .as_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    Ok(ActionBenchmarkResult {
        name: canonical_name,
        model_id_hex: id_hex,
        lower: bracket.lower().price().clone(),
        upper: bracket.upper().action().clone(),
        dual_sign_checks: bracket.lower().sign_checks(),
        primal_sign_checks: bracket.upper().sign_checks(),
        dual_read_words: dual_usage.read_words,
        primal_read_words: primal_usage.read_words,
    })
}

//! CPython bindings for Navier periodic transport, 2D Cartesian diffusion and Hodge projection, and exact certificate kernels.

mod action;
mod convert;
mod env;
mod flow;
mod hom_poly;
mod simulation;
mod unit_sign;

use std::sync::atomic::{AtomicBool, Ordering};

use pyo3::{exceptions::PyImportError, ffi, prelude::*, sync::PyOnceLock};

use crate::{
    action::{ActionBenchmarkResult, certify_action_benchmark},
    hom_poly::{
        HomPoly, check_outward_dyadic_bracket, check_radii_polynomial_contraction,
        de_casteljau_halves_deg12,
    },
    simulation::{Diffusion2, Grid2, PeriodicTransport, Projection2, ProjectionResult},
    unit_sign::{
        DyadicLeaf, UnitSignVerification, UnitSquareTerm, propose_unit_sign_leaves,
        refute_unit_sign, verify_unit_sign, verify_weighted_unit_sign,
    },
};

#[expect(
    unsafe_code,
    reason = "CPython's Stable ABI exposes interpreter ownership and finalization"
)]
fn require_main_interpreter(py: Python<'_>) -> PyResult<()> {
    static FINALIZED: AtomicBool = AtomicBool::new(false);
    static REGISTERED: PyOnceLock<()> = PyOnceLock::new();

    extern "C" fn mark_finalized() {
        FINALIZED.store(true, Ordering::Release);
    }

    // SAFETY: `py` witnesses an attached thread. CPython returns its live interpreter state.
    let id = unsafe { ffi::PyInterpreterState_GetID(ffi::PyInterpreterState_Get()) };
    if id == -1 {
        return Err(PyErr::fetch(py));
    }
    if id != 0 {
        return Err(PyImportError::new_err(
            "Navier requires the main CPython interpreter",
        ));
    }
    if FINALIZED.load(Ordering::Acquire) {
        return Err(PyImportError::new_err(
            "Navier cannot be imported after CPython finalization",
        ));
    }
    REGISTERED.get_or_try_init(py, || {
        // SAFETY: CPython retains loaded extension libraries through finalization.
        // The callback accesses only process-lifetime Rust state and calls no Python API.
        if unsafe { ffi::Py_AtExit(Some(mark_finalized)) } != 0 {
            return Err(PyImportError::new_err(
                "Navier could not register its CPython finalization guard",
            ));
        }
        Ok(())
    })?;
    Ok(())
}

/// Native extension module `navier._native`.
#[pymodule(name = "_native", gil_used = true)]
fn native(module: &Bound<'_, PyModule>) -> PyResult<()> {
    require_main_interpreter(module.py())?;
    convert::init_cached_types(module.py())?;

    module.add_class::<PeriodicTransport>()?;
    module.add_class::<Grid2>()?;
    module.add_class::<Diffusion2>()?;
    module.add_class::<Projection2>()?;
    module.add_class::<ProjectionResult>()?;

    module.add_class::<DyadicLeaf>()?;
    module.add_class::<UnitSquareTerm>()?;
    module.add_class::<UnitSignVerification>()?;
    module.add_function(wrap_pyfunction!(propose_unit_sign_leaves, module)?)?;
    module.add_function(wrap_pyfunction!(verify_unit_sign, module)?)?;
    module.add_function(wrap_pyfunction!(verify_weighted_unit_sign, module)?)?;
    module.add_function(wrap_pyfunction!(refute_unit_sign, module)?)?;

    module.add_class::<HomPoly>()?;
    module.add_function(wrap_pyfunction!(de_casteljau_halves_deg12, module)?)?;
    module.add_function(wrap_pyfunction!(check_outward_dyadic_bracket, module)?)?;
    module.add_function(wrap_pyfunction!(
        check_radii_polynomial_contraction,
        module
    )?)?;

    module.add_class::<ActionBenchmarkResult>()?;
    module.add_function(wrap_pyfunction!(certify_action_benchmark, module)?)?;

    module.add(
        "UNIT_SIGN_MAX_LEAVES",
        navier_arith::unit_sign::UNIT_SIGN_MAX_LEAVES,
    )?;

    env::register(module)?;
    flow::register(module)?;
    Ok(())
}

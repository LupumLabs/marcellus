//! CPython bindings for `navier::unit_sign` exact polynomial sign replay.

use std::sync::{
    Arc, Condvar, Mutex,
    atomic::{AtomicBool, Ordering},
};
use std::time::Duration;

use navier::unit_sign::{
    DyadicLeaf as RustDyadicLeaf, LeafProposalFailure, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_DEPTH,
    UNIT_SIGN_MAX_LEAVES, UnitMultiplier, UnitPoint, UnitSignCertificate, UnitSignClaim,
    UnitSquareTerm as RustUnitSquareTerm, UnitWeightedCertificate,
    refute_unit_sign as rust_refute_unit_sign, verify_unit_sign as rust_verify_unit_sign,
    verify_weighted_unit_sign as rust_verify_weighted_unit_sign,
};
use navier_arith::unit_sign::{UNIT_SIGN_MAX_TERMS, propose_leaves_with_checkpoint};
use pyo3::{
    exceptions::{PyRuntimeError, PyValueError},
    prelude::*,
};

use crate::convert::{
    extract_bounded_i128_vec, extract_bounded_pyref_vec, extract_i128, extract_u32, extract_u64,
    extract_usize,
};

fn parse_claim(name: &str) -> PyResult<UnitSignClaim> {
    match name {
        "nonnegative" => Ok(UnitSignClaim::Nonnegative),
        "positive" => Ok(UnitSignClaim::Positive),
        "first_contact" => Ok(UnitSignClaim::FirstContact),
        _ => Err(PyValueError::new_err(
            "unknown claim: expected 'nonnegative', 'positive', or 'first_contact'",
        )),
    }
}

fn format_claim(claim: UnitSignClaim) -> &'static str {
    match claim {
        UnitSignClaim::Nonnegative => "nonnegative",
        UnitSignClaim::Positive => "positive",
        UnitSignClaim::FirstContact => "first_contact",
    }
}

fn parse_multiplier(name: &str) -> PyResult<UnitMultiplier> {
    match name {
        "one" => Ok(UnitMultiplier::One),
        "left" => Ok(UnitMultiplier::Left),
        "right" => Ok(UnitMultiplier::Right),
        "both" => Ok(UnitMultiplier::Both),
        _ => Err(PyValueError::new_err(
            "unknown multiplier: expected 'one', 'left', 'right', or 'both'",
        )),
    }
}

fn format_multiplier(mult: UnitMultiplier) -> &'static str {
    match mult {
        UnitMultiplier::One => "one",
        UnitMultiplier::Left => "left",
        UnitMultiplier::Right => "right",
        UnitMultiplier::Both => "both",
    }
}

/// Dyadic subinterval `[index / 2^depth, (index + 1) / 2^depth]` of `[0, 1]`.
#[pyclass(frozen, module = "navier")]
#[derive(Clone, Copy)]
pub struct DyadicLeaf {
    pub(crate) inner: RustDyadicLeaf,
}

#[pymethods]
impl DyadicLeaf {
    /// Construct a dyadic leaf `(depth, index)`.
    #[new]
    fn new(depth: &Bound<'_, PyAny>, index: &Bound<'_, PyAny>) -> PyResult<Self> {
        let depth = extract_u32(depth, "depth")?;
        let index = extract_u64(index, "index")?;
        Ok(Self {
            inner: RustDyadicLeaf { depth, index },
        })
    }

    /// Binary subdivision depth `D`.
    #[getter]
    fn depth(&self) -> u32 {
        self.inner.depth
    }

    /// Dyadic tile index `a`.
    #[getter]
    fn index(&self) -> u64 {
        self.inner.index
    }

    fn __repr__(&self) -> String {
        format!(
            "DyadicLeaf(depth={}, index={})",
            self.inner.depth, self.inner.index
        )
    }
}

/// One weighted squared term `weight * multiplier * square(u)^2` for weighted SOS replay.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct UnitSquareTerm {
    pub(crate) inner: RustUnitSquareTerm,
}

#[pymethods]
impl UnitSquareTerm {
    /// Construct a weighted squared polynomial term.
    #[new]
    fn new(
        weight: &Bound<'_, PyAny>,
        multiplier: &str,
        square: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        let weight = extract_i128(weight, "weight")?;
        let multiplier = parse_multiplier(multiplier)?;
        let coeffs = extract_bounded_i128_vec(square, "square", UNIT_SIGN_COEFFICIENTS)?;
        let mut padded = [0i128; UNIT_SIGN_COEFFICIENTS];
        padded[..coeffs.len()].copy_from_slice(&coeffs);
        Ok(Self {
            inner: RustUnitSquareTerm {
                weight,
                multiplier,
                square: padded,
            },
        })
    }

    /// Positive integer weight.
    #[getter]
    fn weight(&self) -> i128 {
        self.inner.weight
    }

    /// Multiplier tag (`'one'`, `'left'`, `'right'`, or `'both'`).
    #[getter]
    fn multiplier(&self) -> &'static str {
        format_multiplier(self.inner.multiplier)
    }

    /// Ascending integer coefficients of the squared factor `F(u)`.
    #[getter]
    fn square(&self) -> Vec<i128> {
        self.inner.square.to_vec()
    }
}

/// Result of replaying a `unit_sign` certificate.
#[pyclass(frozen, module = "navier")]
pub struct UnitSignVerification {
    ok: bool,
    claim: &'static str,
    refusal: Option<String>,
}

#[pymethods]
impl UnitSignVerification {
    /// Whether the trusted kernel accepted the certificate.
    #[getter]
    fn ok(&self) -> bool {
        self.ok
    }

    /// Verified or tested claim tag.
    #[getter]
    fn claim(&self) -> &'static str {
        self.claim
    }

    /// Diagnostic refusal description when `ok` is `False`, or `None` on acceptance.
    #[getter]
    fn refusal(&self) -> Option<&str> {
        self.refusal.as_deref()
    }

    fn __repr__(&self) -> String {
        format!(
            "UnitSignVerification(ok={}, claim={:?}, refusal={:?})",
            self.ok, self.claim, self.refusal
        )
    }
}

const UNIT_SIGN_WORKER_STACK_BYTES: usize = 2 * 1024 * 1024;
const SIGNAL_POLL_INTERVAL: Duration = Duration::from_millis(20);

/// Execute a stack-heavy pinned Aeneas/Charon kernel on a dedicated native worker thread
/// with an explicit 2 MiB stack while releasing the GIL.
///
/// The verified kernels (`crates/navier-arith/src/unit_sign/kernel.rs` and `navier-action`)
/// are pure, bounded, single-file Lean captures without mid-call callbacks, so replay runs
/// atomically and checks pending Python signals immediately upon joining.
pub(crate) fn run_with_kernel_stack<R: Send + 'static>(
    py: Python<'_>,
    f: impl FnOnce() -> R + Send + 'static,
) -> PyResult<R> {
    let result = py.detach(|| {
        let handle = std::thread::Builder::new()
            .name("navier-unit-sign".to_owned())
            .stack_size(UNIT_SIGN_WORKER_STACK_BYTES)
            .spawn(f)
            .map_err(|err| {
                PyRuntimeError::new_err(format!("failed to spawn unit_sign worker thread: {err}"))
            })?;
        handle
            .join()
            .map_err(|_| PyRuntimeError::new_err("unit_sign worker thread panicked"))
    })?;
    py.check_signals()?;
    Ok(result)
}

/// Execute a cooperatively cancellable worker on a 2 MiB native stack, polling Python
/// signals on the calling thread and joining the worker cleanly before propagating any
/// `KeyboardInterrupt` or signal exception.
fn run_cancellable_with_kernel_stack<R: Send + 'static>(
    py: Python<'_>,
    f: impl FnOnce(&AtomicBool) -> R + Send + 'static,
) -> PyResult<R> {
    let stop = Arc::new(AtomicBool::new(false));
    let done = Arc::new((Mutex::new(false), Condvar::new()));
    let worker_stop = Arc::clone(&stop);
    let worker_done = Arc::clone(&done);
    let handle = std::thread::Builder::new()
        .name("navier-unit-sign".to_owned())
        .stack_size(UNIT_SIGN_WORKER_STACK_BYTES)
        .spawn(move || {
            struct DoneGuard(Arc<(Mutex<bool>, Condvar)>);
            impl Drop for DoneGuard {
                fn drop(&mut self) {
                    let (lock, cvar) = &*self.0;
                    if let Ok(mut finished) = lock.lock() {
                        *finished = true;
                        cvar.notify_one();
                    }
                }
            }
            let _guard = DoneGuard(worker_done);
            f(&worker_stop)
        })
        .map_err(|err| {
            PyRuntimeError::new_err(format!("failed to spawn unit_sign worker thread: {err}"))
        })?;

    let origin_pid = std::process::id();
    let mut signal_err: Option<PyErr> = None;
    loop {
        let finished = py.detach(|| {
            let (lock, cvar) = &*done;
            let guard = lock.lock().unwrap_or_else(|e| e.into_inner());
            if *guard {
                return true;
            }
            let (guard, _) = cvar
                .wait_timeout(guard, SIGNAL_POLL_INTERVAL)
                .unwrap_or_else(|e| e.into_inner());
            *guard
        });
        if finished {
            break;
        }
        let check = py.check_signals();
        if std::process::id() != origin_pid {
            // A Python signal handler called os.fork(); the parent's worker thread does not
            // exist in the child, so skip inherited synchronization and thread handles.
            std::mem::forget(handle);
            return match check {
                Err(err) => Err(err),
                Ok(()) => Err(PyRuntimeError::new_err(
                    "unit_sign worker cannot continue in a forked child process",
                )),
            };
        }
        if let Err(err) = check {
            stop.store(true, Ordering::Relaxed);
            signal_err = Some(err);
            break;
        }
    }

    let joined = py.detach(|| handle.join());
    if let Some(err) = signal_err {
        return Err(err);
    }
    let result = joined.map_err(|_| PyRuntimeError::new_err("unit_sign worker thread panicked"))?;
    py.check_signals()?;
    Ok(result)
}

/// Untrusted dyadic bisection producer returning candidate leaves for `verify_unit_sign`.
///
/// `factor` uses ascending monomial order `[c_0, c_1, ..., c_d]` representing
/// `c_0 + c_1*u + ... + c_d*u^d` on `[0, 1]`. Releases the GIL on a 2 MiB worker stack;
/// on the main Python thread, checks signals cooperatively between leaves so
/// `KeyboardInterrupt` cancels deep bisections promptly (background-thread calls run to
/// completion).
#[pyfunction]
#[pyo3(signature = (factor, *, max_depth=None, max_leaves=None))]
pub fn propose_unit_sign_leaves(
    py: Python<'_>,
    factor: &Bound<'_, PyAny>,
    max_depth: Option<&Bound<'_, PyAny>>,
    max_leaves: Option<&Bound<'_, PyAny>>,
) -> PyResult<Vec<DyadicLeaf>> {
    let factor = extract_bounded_i128_vec(factor, "factor", UNIT_SIGN_COEFFICIENTS)?;
    let max_depth = match max_depth {
        Some(obj) => extract_u32(obj, "max_depth")?,
        None => 16,
    }
    .min(UNIT_SIGN_MAX_DEPTH);
    let max_leaves = match max_leaves {
        Some(obj) => extract_usize(obj, "max_leaves")?,
        None => 256,
    }
    .min(UNIT_SIGN_MAX_LEAVES);
    if max_leaves == 0 {
        return Err(PyValueError::new_err("max_leaves must be positive"));
    }
    let proposed = run_cancellable_with_kernel_stack(py, move |stop| {
        let mut out = vec![RustDyadicLeaf { depth: 0, index: 0 }; max_leaves];
        match propose_leaves_with_checkpoint(&factor, max_depth, &mut out, || {
            if stop.load(Ordering::Relaxed) {
                Err(())
            } else {
                Ok(())
            }
        }) {
            Ok(Ok(count)) => {
                out.truncate(count);
                Ok(out)
            }
            Ok(Err(err)) => Err(err),
            Err(()) => Err(LeafProposalFailure::LeafCap),
        }
    })?;
    let leaves = proposed.map_err(|err| match err {
        LeafProposalFailure::DegreeCap => {
            PyValueError::new_err(format!("leaf proposal rejected input: {err:?}"))
        }
        other => PyRuntimeError::new_err(format!("leaf proposal failed: {other:?}")),
    })?;
    Ok(leaves
        .into_iter()
        .map(|inner| DyadicLeaf { inner })
        .collect())
}

/// Replay a dyadic Bernstein subdivision certificate through the exact `unit_sign` kernel.
///
/// Polynomial arguments (`coeffs`, `root`, `factor`) use ascending monomial order
/// `[c_0, c_1, ..., c_d]` representing `c_0 + c_1*u + ... + c_d*u^d` on `[0, 1]`.
/// Runs the pinned Lean-verified kernel (`crates/navier-arith/src/unit_sign/kernel.rs`)
/// atomically on a dedicated 2 MiB worker thread while releasing the GIL, then checks
/// pending Python signals before returning.
#[pyfunction]
#[pyo3(signature = (claim, coeffs, *, scale, left_order, right_order, root, factor, leaves))]
#[allow(clippy::too_many_arguments)]
pub fn verify_unit_sign(
    py: Python<'_>,
    claim: &str,
    coeffs: &Bound<'_, PyAny>,
    scale: &Bound<'_, PyAny>,
    left_order: &Bound<'_, PyAny>,
    right_order: &Bound<'_, PyAny>,
    root: &Bound<'_, PyAny>,
    factor: &Bound<'_, PyAny>,
    leaves: &Bound<'_, PyAny>,
) -> PyResult<UnitSignVerification> {
    let claim_val = parse_claim(claim)?;
    let coeffs = extract_bounded_i128_vec(coeffs, "coeffs", UNIT_SIGN_COEFFICIENTS + 1)?;
    let scale = extract_u64(scale, "scale")?;
    let left_order = extract_usize(left_order, "left_order")?;
    let right_order = extract_usize(right_order, "right_order")?;
    let root = extract_bounded_i128_vec(root, "root", UNIT_SIGN_COEFFICIENTS + 1)?;
    let factor = extract_bounded_i128_vec(factor, "factor", UNIT_SIGN_COEFFICIENTS + 1)?;
    let leaves =
        extract_bounded_pyref_vec::<DyadicLeaf>(leaves, "leaves", UNIT_SIGN_MAX_LEAVES + 1)?;
    let leaf_vals: Vec<RustDyadicLeaf> = leaves.iter().map(|l| l.inner).collect();
    run_with_kernel_stack(py, move || {
        let cert = UnitSignCertificate {
            scale,
            left_order,
            right_order,
            root: &root,
            factor: &factor,
            leaves: &leaf_vals,
        };
        match rust_verify_unit_sign(claim_val, &coeffs, &cert) {
            Ok(proof) => UnitSignVerification {
                ok: true,
                claim: format_claim(proof.claim()),
                refusal: None,
            },
            Err(refusal) => UnitSignVerification {
                ok: false,
                claim: format_claim(claim_val),
                refusal: Some(format!("{refusal:?}")),
            },
        }
    })
}

/// Replay a weighted sum-of-squares certificate through the exact `unit_sign` kernel.
///
/// Polynomial arguments (`coeffs`, `root`, and each `UnitSquareTerm.square`) use
/// ascending monomial order `[c_0, c_1, ..., c_d]` representing
/// `c_0 + c_1*u + ... + c_d*u^d` on `[0, 1]`.
/// Runs the exact kernel on a dedicated 2 MiB worker thread while releasing the GIL.
#[pyfunction]
#[pyo3(signature = (claim, coeffs, *, scale, left_order, right_order, root, offset, terms))]
#[allow(clippy::too_many_arguments)]
pub fn verify_weighted_unit_sign(
    py: Python<'_>,
    claim: &str,
    coeffs: &Bound<'_, PyAny>,
    scale: &Bound<'_, PyAny>,
    left_order: &Bound<'_, PyAny>,
    right_order: &Bound<'_, PyAny>,
    root: &Bound<'_, PyAny>,
    offset: &Bound<'_, PyAny>,
    terms: &Bound<'_, PyAny>,
) -> PyResult<UnitSignVerification> {
    let claim_val = parse_claim(claim)?;
    let coeffs = extract_bounded_i128_vec(coeffs, "coeffs", UNIT_SIGN_COEFFICIENTS + 1)?;
    let scale = extract_i128(scale, "scale")?;
    let left_order = extract_usize(left_order, "left_order")?;
    let right_order = extract_usize(right_order, "right_order")?;
    let root = extract_bounded_i128_vec(root, "root", UNIT_SIGN_COEFFICIENTS + 1)?;
    let offset = extract_i128(offset, "offset")?;
    let terms =
        extract_bounded_pyref_vec::<UnitSquareTerm>(terms, "terms", UNIT_SIGN_MAX_TERMS + 1)?;
    let term_vals: Vec<RustUnitSquareTerm> = terms.iter().map(|t| t.inner).collect();
    run_with_kernel_stack(py, move || {
        let cert = UnitWeightedCertificate {
            scale,
            left_order,
            right_order,
            root: &root,
            offset,
            terms: &term_vals,
        };
        match rust_verify_weighted_unit_sign(claim_val, &coeffs, &cert) {
            Ok(proof) => UnitSignVerification {
                ok: true,
                claim: format_claim(proof.claim()),
                refusal: None,
            },
            Err(refusal) => UnitSignVerification {
                ok: false,
                claim: format_claim(claim_val),
                refusal: Some(format!("{refusal:?}")),
            },
        }
    })
}

/// Verify an exact rational counterexample `numerator / denominator in [0, 1]` refuting a sign claim.
///
/// `coeffs` uses ascending monomial order `[c_0, c_1, ..., c_d]` representing
/// `c_0 + c_1*u + ... + c_d*u^d` on `[0, 1]`.
#[pyfunction]
pub fn refute_unit_sign(
    py: Python<'_>,
    claim: &str,
    coeffs: &Bound<'_, PyAny>,
    numerator: &Bound<'_, PyAny>,
    denominator: &Bound<'_, PyAny>,
) -> PyResult<(bool, Option<String>)> {
    let claim_val = parse_claim(claim)?;
    let coeffs = extract_bounded_i128_vec(coeffs, "coeffs", UNIT_SIGN_COEFFICIENTS + 1)?;
    let point = UnitPoint {
        numerator: extract_u64(numerator, "numerator")?,
        denominator: extract_u64(denominator, "denominator")?,
    };
    run_with_kernel_stack(py, move || {
        match rust_refute_unit_sign(claim_val, &coeffs, point) {
            Ok(_) => (true, None),
            Err(refusal) => (false, Some(format!("{refusal:?}"))),
        }
    })
}

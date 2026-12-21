//! CPython bindings for `navier_env::barrier` (`BarrierTask`, `BarrierEnv`,
//! procedural generator, and GIL-free parallel batch evaluator).

use std::sync::Arc;

use navier::barrier::{
    AmountBounds, Boundary, CheckError, Graph, Mesh, Observation, Pair, Parameters, Problem,
    Proposal, Role, Scalar, Slab, Stage,
};
use navier_core::{Verdict, WorkBudget as RustWorkBudget};
use navier_env::{
    BarrierAction, BarrierEnv as RustBarrierEnv, BarrierEnvConfig, BarrierObservation,
    BarrierProbe, BarrierRefusal, BarrierStepCertified, BarrierTask as RustBarrierTask,
    BarrierVerdict, BarrierWidthGrader as RustBarrierWidthGrader, CertifiedBarrierInterval,
    DEFAULT_BARRIER_BUDGET, Environment, eval_batch_parallel,
    generate_barrier_task as rust_generate_barrier_task, run_on_worker_stack,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyList, PyString},
};

use crate::convert::{
    big_rational_to_fraction, extract_bool, extract_bounded_any_vec, extract_raw_rational,
    extract_tag_str, extract_u64, extract_usize,
};
use crate::env::{
    BarrierWidthGrader, DecodeBudget, MAX_BATCH_DECODE_BYTES, MAX_BATCH_SIZE,
    MAX_SINGLE_DECODE_BYTES, OwnerCounters, WorkBudget, WorkUsage, budget_exceeded_dict,
    format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};

const MAX_OBSERVATIONS: usize = 64;
const MAX_MESH_BREAKS: usize = 33;
const MAX_SLABS: usize = 32;
const MAX_PATCHES: usize = 32;
const MAX_BATCH_STEPS_PER_ITEM: usize = 64;
const MAX_BATCH_STEPS_TOTAL: usize = 512;
const MAX_FFI_GCD_WORK: u64 = 4_000_000;
const MAX_TARGET_WIDTH_BITS: usize = 4096;

fn scalar_to_fraction<'py>(py: Python<'py>, s: Scalar) -> PyResult<Bound<'py, PyAny>> {
    let r = BigRational::new(BigInt::from(s.numerator()), BigInt::from(s.denominator()));
    big_rational_to_fraction(py, &r).map(|obj| obj.into_bound(py))
}

fn parse_scalar_str(s: &str, name: &str) -> PyResult<Scalar> {
    if s.is_empty() || s.len() > 48 || s.bytes().any(|b| b.is_ascii_whitespace()) {
        return Err(PyValueError::new_err(format!(
            "{name} string must be a compact 'int' or 'num/den' rational"
        )));
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        if den_s.contains('/') {
            return Err(PyValueError::new_err(format!(
                "{name} string has multiple '/' separators"
            )));
        }
        let n: i64 = num_s
            .parse()
            .map_err(|_| PyValueError::new_err(format!("{name} numerator out of i64 range")))?;
        let d: u64 = den_s
            .parse()
            .map_err(|_| PyValueError::new_err(format!("{name} denominator out of u64 range")))?;
        Scalar::ratio(n, d).map_err(|e| PyValueError::new_err(format!("{name}: {e}")))
    } else {
        let n: i64 = s
            .parse()
            .map_err(|_| PyValueError::new_err(format!("{name} integer out of i64 range")))?;
        Ok(Scalar::integer(n))
    }
}

fn extract_scalar(
    obj: &Bound<'_, PyAny>,
    name: &str,
    budget: &mut DecodeBudget,
) -> PyResult<Scalar> {
    budget.charge_bytes(16, name)?;
    if obj.is_exact_instance_of::<PyString>() {
        let s = extract_tag_str(obj, name)?;
        return parse_scalar_str(&s, name);
    }
    let raw = extract_raw_rational(obj, name, 128)?;
    budget.charge_gcd_work(raw.gcd_work(), name)?;
    let r = raw.into_canonical();
    let n = i64::try_from(r.numer())
        .map_err(|_| PyValueError::new_err(format!("{name} numerator exceeds i64 range")))?;
    let d = u64::try_from(r.denom())
        .map_err(|_| PyValueError::new_err(format!("{name} denominator exceeds u64 range")))?;
    Scalar::ratio(n, d).map_err(|e| PyValueError::new_err(format!("{name}: {e}")))
}

fn require_dict<'py>(obj: &Bound<'py, PyAny>, name: &str) -> PyResult<Bound<'py, PyDict>> {
    if !obj.is_exact_instance_of::<PyDict>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be an exact dict"
        )));
    }
    Ok(obj.cast::<PyDict>()?.clone())
}

fn get_required<'py>(
    dict: &Bound<'py, PyDict>,
    key: &str,
    ctx: &str,
) -> PyResult<Bound<'py, PyAny>> {
    dict.get_item(key)?
        .ok_or_else(|| PyValueError::new_err(format!("{ctx} missing required field '{key}'")))
}

fn extract_parameters(obj: &Bound<'_, PyAny>, budget: &mut DecodeBudget) -> PyResult<Parameters> {
    let d = require_dict(obj, "parameters")?;
    budget.charge_bytes(96, "parameters")?;
    let epsilon = extract_scalar(
        &get_required(&d, "epsilon", "parameters")?,
        "epsilon",
        budget,
    )?;
    let kappa = extract_scalar(&get_required(&d, "kappa", "parameters")?, "kappa", budget)?;
    let outer_radius = extract_scalar(
        &get_required(&d, "outer_radius", "parameters")?,
        "outer_radius",
        budget,
    )?;
    let minimum_radius = extract_scalar(
        &get_required(&d, "minimum_radius", "parameters")?,
        "minimum_radius",
        budget,
    )?;
    let raw_boundary = get_required(&d, "boundary", "parameters")?;
    let boundary = if raw_boundary.is_exact_instance_of::<PyString>() {
        let tag = extract_tag_str(&raw_boundary, "boundary")?;
        if tag == "closed" {
            Boundary::Closed
        } else {
            return Err(PyValueError::new_err(
                "boundary string must be 'closed' or dict {'kind': 'closed'|'controlled', ...}",
            ));
        }
    } else {
        let bd = require_dict(&raw_boundary, "boundary")?;
        let kind = extract_tag_str(&get_required(&bd, "kind", "boundary")?, "boundary.kind")?;
        match kind.as_str() {
            "closed" => Boundary::Closed,
            "controlled" => {
                let c = extract_scalar(
                    &get_required(&bd, "concentration", "boundary")?,
                    "boundary.concentration",
                    budget,
                )?;
                Boundary::Controlled(c)
            }
            _ => {
                return Err(PyValueError::new_err(
                    "unknown boundary kind: expected 'closed' or 'controlled'",
                ));
            }
        }
    };
    Ok(Parameters {
        epsilon,
        kappa,
        outer_radius,
        minimum_radius,
        boundary,
    })
}

fn extract_observations(
    obj: &Bound<'_, PyAny>,
    budget: &mut DecodeBudget,
) -> PyResult<Vec<Observation>> {
    let items = extract_bounded_any_vec(obj, "observations", MAX_OBSERVATIONS)?;
    budget.charge_bytes(items.len() * 64, "observations")?;
    let mut out = Vec::with_capacity(items.len());
    for (i, item) in items.iter().enumerate() {
        let ctx = format!("observations[{i}]");
        let d = require_dict(item, &ctx)?;
        let outer_radius = extract_scalar(
            &get_required(&d, "outer_radius", &ctx)?,
            "outer_radius",
            budget,
        )?;
        let amount = if let Some(exact) = d.get_item("amount")? {
            if exact.is_exact_instance_of::<PyDict>() {
                let ad = exact.cast::<PyDict>()?;
                let lo = extract_scalar(&get_required(ad, "lower", &ctx)?, "amount.lower", budget)?;
                let hi = extract_scalar(&get_required(ad, "upper", &ctx)?, "amount.upper", budget)?;
                AmountBounds::new(lo, hi).map_err(|e| PyValueError::new_err(e.to_string()))?
            } else {
                let val = extract_scalar(&exact, "amount", budget)?;
                AmountBounds::exact(val).map_err(|e| PyValueError::new_err(e.to_string()))?
            }
        } else {
            let lo = extract_scalar(
                &get_required(&d, "amount_lower", &ctx)?,
                "amount_lower",
                budget,
            )?;
            let hi = extract_scalar(
                &get_required(&d, "amount_upper", &ctx)?,
                "amount_upper",
                budget,
            )?;
            AmountBounds::new(lo, hi).map_err(|e| PyValueError::new_err(e.to_string()))?
        };
        out.push(Observation {
            outer_radius,
            amount,
        });
    }
    Ok(out)
}

fn extract_graph(obj: &Bound<'_, PyAny>, ctx: &str, budget: &mut DecodeBudget) -> PyResult<Graph> {
    let rows = extract_bounded_any_vec(obj, ctx, 4)?;
    if rows.len() != 4 {
        return Err(PyValueError::new_err(format!("{ctx} must be a 4x4 matrix")));
    }
    budget.charge_bytes(256, ctx)?;
    let mut coeffs = [[Scalar::ZERO; 4]; 4];
    for (i, row_obj) in rows.iter().enumerate() {
        let cols = extract_bounded_any_vec(row_obj, ctx, 4)?;
        if cols.len() != 4 {
            return Err(PyValueError::new_err(format!(
                "{ctx}[{i}] must have length 4"
            )));
        }
        for (j, cell) in cols.iter().enumerate() {
            coeffs[i][j] = extract_scalar(cell, ctx, budget)?;
        }
    }
    Ok(Graph::new(coeffs))
}

fn extract_proposal(
    obj: &Bound<'_, PyAny>,
    ctx: &str,
    budget: &mut DecodeBudget,
) -> PyResult<Proposal> {
    let d = require_dict(obj, ctx)?;
    budget.charge_bytes(128, ctx)?;
    let initial_radius = extract_scalar(
        &get_required(&d, "initial_radius", ctx)?,
        "initial_radius",
        budget,
    )?;
    let raw_mesh =
        extract_bounded_any_vec(&get_required(&d, "mesh", ctx)?, "mesh", MAX_MESH_BREAKS)?;
    let mut breaks = Vec::with_capacity(raw_mesh.len());
    for b in &raw_mesh {
        breaks.push(extract_scalar(b, "mesh", budget)?);
    }
    let mesh = Mesh::new(breaks).map_err(|e| PyValueError::new_err(format!("{ctx}.mesh: {e}")))?;

    let raw_slabs = extract_bounded_any_vec(&get_required(&d, "slabs", ctx)?, "slabs", MAX_SLABS)?;
    let mut slabs = Vec::with_capacity(raw_slabs.len());
    for (si, slab_obj) in raw_slabs.iter().enumerate() {
        let sctx = format!("{ctx}.slabs[{si}]");
        let sd = require_dict(slab_obj, &sctx)?;
        budget.charge_bytes(64, &sctx)?;
        let duration = extract_scalar(&get_required(&sd, "duration", &sctx)?, "duration", budget)?;
        let end_radius = extract_scalar(
            &get_required(&sd, "end_radius", &sctx)?,
            "end_radius",
            budget,
        )?;
        let raw_patches = extract_bounded_any_vec(
            &get_required(&sd, "patches", &sctx)?,
            "patches",
            MAX_PATCHES,
        )?;
        let mut patches = Vec::with_capacity(raw_patches.len());
        for (pi, p_obj) in raw_patches.iter().enumerate() {
            patches.push(extract_graph(
                p_obj,
                &format!("{sctx}.patches[{pi}]"),
                budget,
            )?);
        }
        slabs.push(
            Slab::new(duration, end_radius, patches)
                .map_err(|e| PyValueError::new_err(format!("{sctx}: {e}")))?,
        );
    }
    Proposal::new(initial_radius, mesh, slabs)
        .map_err(|e| PyValueError::new_err(format!("{ctx}: {e}")))
}

fn extract_pair(
    upper_obj: &Bound<'_, PyAny>,
    lower_obj: &Bound<'_, PyAny>,
    budget: &mut DecodeBudget,
) -> PyResult<Pair> {
    let upper_deficit = extract_proposal(upper_obj, "upper_deficit", budget)?;
    let lower_deficit = extract_proposal(lower_obj, "lower_deficit", budget)?;
    Ok(Pair {
        upper_deficit,
        lower_deficit,
    })
}

fn proposal_to_py<'py>(py: Python<'py>, prop: &Proposal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item(
        "initial_radius",
        scalar_to_fraction(py, prop.initial_radius())?,
    )?;
    let mesh = PyList::empty(py);
    for &b in prop.mesh().breaks() {
        mesh.append(scalar_to_fraction(py, b)?)?;
    }
    d.set_item("mesh", mesh)?;
    let slabs = PyList::empty(py);
    for slab in prop.slabs() {
        let sd = PyDict::new(py);
        sd.set_item("duration", scalar_to_fraction(py, slab.duration())?)?;
        sd.set_item("end_radius", scalar_to_fraction(py, slab.end_radius())?)?;
        let patches = PyList::empty(py);
        for g in slab.patches() {
            let rows = PyList::empty(py);
            for row in g.coefficients() {
                let cols = PyList::empty(py);
                for &cell in row {
                    cols.append(scalar_to_fraction(py, cell)?)?;
                }
                rows.append(cols)?;
            }
            patches.append(rows)?;
        }
        sd.set_item("patches", patches)?;
        slabs.append(sd)?;
    }
    d.set_item("slabs", slabs)?;
    Ok(d)
}

fn pair_to_py<'py>(py: Python<'py>, pair: &Pair) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("upper_deficit", proposal_to_py(py, &pair.upper_deficit)?)?;
    d.set_item("lower_deficit", proposal_to_py(py, &pair.lower_deficit)?)?;
    Ok(d)
}

fn role_str(role: Role) -> &'static str {
    match role {
        Role::UpperDeficit => "upper_deficit",
        Role::LowerDeficit => "lower_deficit",
    }
}

fn stage_str(stage: Stage) -> &'static str {
    match stage {
        Stage::Initial => "initial",
        Stage::Slope => "slope",
        Stage::Bulk => "bulk",
        Stage::Kinetic => "kinetic",
        Stage::OuterBoundary => "outer_boundary",
        Stage::SpatialJoin => "spatial_join",
        Stage::TemporalJoin => "temporal_join",
        Stage::Zero => "zero",
        Stage::Radius => "radius",
    }
}

fn refusal_to_py<'py>(py: Python<'py>, refusal: &BarrierRefusal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match refusal {
        BarrierRefusal::EpisodeClosed => {
            d.set_item("kind", "episode_closed")?;
        }
        BarrierRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("detail", budget_exceeded_dict(py, *b)?)?;
        }
        BarrierRefusal::HorizonMismatch => {
            d.set_item("kind", "horizon_mismatch")?;
        }
        BarrierRefusal::Input(e) => {
            d.set_item("kind", "input")?;
            d.set_item("message", e.to_string())?;
        }
        BarrierRefusal::NoCertifiedInterval => {
            d.set_item("kind", "no_certified_interval")?;
        }
        BarrierRefusal::StartupProbeDisabled => {
            d.set_item("kind", "startup_probe_disabled")?;
        }
        BarrierRefusal::Startup(err) => {
            d.set_item("kind", "startup")?;
            d.set_item("message", err.to_string())?;
        }
        BarrierRefusal::Check(check_err) => match *check_err {
            CheckError::Operations => {
                d.set_item("kind", "operations_exhausted")?;
            }
            CheckError::Boxes => {
                d.set_item("kind", "boxes_exhausted")?;
            }
            CheckError::Arithmetic => {
                d.set_item("kind", "arithmetic_capacity")?;
            }
            CheckError::EndpointOrder => {
                d.set_item("kind", "endpoint_order")?;
            }
            CheckError::Violated {
                role,
                slab,
                patch,
                stage,
            } => {
                d.set_item("kind", "violated")?;
                d.set_item("role", role_str(role))?;
                d.set_item("slab", slab)?;
                d.set_item("patch", patch)?;
                d.set_item("stage", stage_str(stage))?;
            }
            CheckError::Unresolved {
                role,
                slab,
                patch,
                stage,
            } => {
                d.set_item("kind", "unresolved")?;
                d.set_item("role", role_str(role))?;
                d.set_item("slab", slab)?;
                d.set_item("patch", patch)?;
                d.set_item("stage", stage_str(stage))?;
            }
        },
    }
    Ok(d)
}

fn receipt_to_py<'py>(
    py: Python<'py>,
    receipt: &CertifiedBarrierInterval,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(receipt.task_id()))?;
    d.set_item("lower", big_rational_to_fraction(py, receipt.lower())?)?;
    d.set_item("upper", big_rational_to_fraction(py, receipt.upper())?)?;
    d.set_item("width", big_rational_to_fraction(py, receipt.width())?)?;
    d.set_item(
        "fallback_width",
        big_rational_to_fraction(py, receipt.fallback_width())?,
    )?;
    Ok(d)
}

fn observation_to_py<'py>(
    py: Python<'py>,
    obs: &BarrierObservation,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("horizon", scalar_to_fraction(py, obs.horizon)?)?;
    d.set_item(
        "fallback_lower",
        big_rational_to_fraction(py, &obs.fallback_lower)?,
    )?;
    d.set_item(
        "fallback_upper",
        big_rational_to_fraction(py, &obs.fallback_upper)?,
    )?;
    d.set_item(
        "fallback_width",
        big_rational_to_fraction(py, &obs.fallback_width)?,
    )?;
    match &obs.best_lower {
        Some(v) => d.set_item("best_lower", big_rational_to_fraction(py, v)?)?,
        None => d.set_item("best_lower", py.None())?,
    }
    match &obs.best_upper {
        Some(v) => d.set_item("best_upper", big_rational_to_fraction(py, v)?)?,
        None => d.set_item("best_upper", py.None())?,
    }
    match &obs.best_width {
        Some(v) => d.set_item("best_width", big_rational_to_fraction(py, v)?)?,
        None => d.set_item("best_width", py.None())?,
    }
    match &obs.target_width {
        Some(v) => d.set_item("target_width", big_rational_to_fraction(py, v)?)?,
        None => d.set_item("target_width", py.None())?,
    }
    match &obs.last_refusal {
        Some(r) => d.set_item("last_refusal", refusal_to_py(py, r)?)?,
        None => d.set_item("last_refusal", py.None())?,
    }
    d.set_item(
        "remaining",
        WorkUsage {
            inner: obs.remaining,
        },
    )?;
    d.set_item(
        "counters",
        OwnerCounters {
            inner: obs.counters,
        },
    )?;
    Ok(d)
}

struct PyVerdictParts {
    outcome: &'static str,
    certified: Py<PyAny>,
    probe: Py<PyAny>,
    refusal: Py<PyAny>,
}

fn verdict_to_py<'py>(py: Python<'py>, verdict: &BarrierVerdict) -> PyResult<PyVerdictParts> {
    match verdict {
        Verdict::Certified(cert) => {
            let cd = PyDict::new(py);
            match cert {
                BarrierStepCertified::PairVerified {
                    submission,
                    best,
                    improved,
                } => {
                    cd.set_item("kind", "pair_verified")?;
                    cd.set_item("submission", receipt_to_py(py, submission)?)?;
                    cd.set_item("best", receipt_to_py(py, best)?)?;
                    cd.set_item("improved", *improved)?;
                }
                BarrierStepCertified::Finished { best } => {
                    cd.set_item("kind", "finished")?;
                    cd.set_item("best", receipt_to_py(py, best)?)?;
                }
            }
            Ok(PyVerdictParts {
                outcome: "certified",
                certified: cd.into_any().unbind(),
                probe: py.None(),
                refusal: py.None(),
            })
        }
        Verdict::Refuted(never) => match *never {},
        Verdict::Inconclusive(probe) => {
            let pd = PyDict::new(py);
            match probe {
                BarrierProbe::StartupPair(pair) => {
                    pd.set_item("kind", "startup_pair")?;
                    pd.set_item("upper_deficit", proposal_to_py(py, &pair.upper_deficit)?)?;
                    pd.set_item("lower_deficit", proposal_to_py(py, &pair.lower_deficit)?)?;
                }
            }
            Ok(PyVerdictParts {
                outcome: "inconclusive",
                certified: py.None(),
                probe: pd.into_any().unbind(),
                refusal: py.None(),
            })
        }
        Verdict::Refused(r) => Ok(PyVerdictParts {
            outcome: "refused",
            certified: py.None(),
            probe: py.None(),
            refusal: refusal_to_py(py, r)?.into_any().unbind(),
        }),
    }
}

fn parameters_to_py<'py>(py: Python<'py>, p: Parameters) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("epsilon", scalar_to_fraction(py, p.epsilon)?)?;
    d.set_item("kappa", scalar_to_fraction(py, p.kappa)?)?;
    d.set_item("outer_radius", scalar_to_fraction(py, p.outer_radius)?)?;
    d.set_item("minimum_radius", scalar_to_fraction(py, p.minimum_radius)?)?;
    let b = PyDict::new(py);
    match p.boundary {
        Boundary::Closed => {
            b.set_item("kind", "closed")?;
        }
        Boundary::Controlled(c) => {
            b.set_item("kind", "controlled")?;
            b.set_item("concentration", scalar_to_fraction(py, c)?)?;
        }
    }
    d.set_item("boundary", b)?;
    Ok(d)
}

fn observations_to_py<'py>(py: Python<'py>, obs: &[Observation]) -> PyResult<Bound<'py, PyList>> {
    let list = PyList::empty(py);
    for o in obs {
        let od = PyDict::new(py);
        od.set_item("outer_radius", scalar_to_fraction(py, o.outer_radius)?)?;
        od.set_item(
            "amount_lower",
            big_rational_to_fraction(py, o.amount.lower())?,
        )?;
        od.set_item(
            "amount_upper",
            big_rational_to_fraction(py, o.amount.upper())?,
        )?;
        list.append(od)?;
    }
    Ok(list)
}

/// Validated, canonically identified moving-sphere PDE barrier RLVR task.
#[pyclass(frozen, from_py_object, module = "navier")]
#[derive(Clone)]
pub struct BarrierTask {
    pub(crate) inner: Arc<RustBarrierTask>,
}

#[pymethods]
impl BarrierTask {
    /// Construct a validated `BarrierTask` from `parameters`, `observations`, `horizon`,
    /// and optional nonnegative `target_width`.
    #[new]
    #[pyo3(signature = (parameters, observations, horizon, *, target_width=None))]
    fn new(
        parameters: &Bound<'_, PyAny>,
        observations: &Bound<'_, PyAny>,
        horizon: &Bound<'_, PyAny>,
        target_width: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let mut budget = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, MAX_FFI_GCD_WORK);
        let params = extract_parameters(parameters, &mut budget)?;
        let obs = extract_observations(observations, &mut budget)?;
        let horizon_scalar = extract_scalar(horizon, "horizon", &mut budget)?;
        let target = match target_width {
            None => None,
            Some(tw) if tw.is_none() => None,
            Some(tw) => {
                if tw.is_exact_instance_of::<PyString>() {
                    let s = extract_scalar(tw, "target_width", &mut budget)?;
                    Some(BigRational::new(
                        BigInt::from(s.numerator()),
                        BigInt::from(s.denominator()),
                    ))
                } else {
                    let raw = extract_raw_rational(tw, "target_width", MAX_TARGET_WIDTH_BITS)?;
                    budget.charge_gcd_work(raw.gcd_work(), "target_width")?;
                    Some(raw.into_canonical())
                }
            }
        };
        let problem =
            Problem::new(params, obs).map_err(|e| PyValueError::new_err(e.to_string()))?;
        let task = RustBarrierTask::new(problem, horizon_scalar, target)
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Canonical hex task identity (`navier.env.barrier.task.v1`).
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Required common positive horizon as an exact `Fraction`.
    #[getter]
    fn horizon<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyAny>> {
        scalar_to_fraction(py, self.inner.horizon())
    }

    /// Analytic fallback lower bound as an exact `Fraction`.
    #[getter]
    fn fallback_lower<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        big_rational_to_fraction(py, self.inner.fallback().lower())
    }

    /// Analytic fallback upper bound as an exact `Fraction`.
    #[getter]
    fn fallback_upper<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        big_rational_to_fraction(py, self.inner.fallback().upper())
    }

    /// Analytic fallback width as an exact `Fraction`.
    #[getter]
    fn fallback_width<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        big_rational_to_fraction(py, self.inner.fallback_width())
    }

    /// Optional exact `Fraction` target width for auto-settlement.
    #[getter]
    fn target_width<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        match self.inner.target_width() {
            Some(w) => big_rational_to_fraction(py, w),
            None => Ok(py.None()),
        }
    }

    /// Physical sphere parameters as a dict of exact `Fraction` values.
    #[getter]
    fn parameters<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        parameters_to_py(py, self.inner.problem().parameters())
    }

    /// Concentric shell observations as a list of dicts with exact `Fraction` bounds.
    #[getter]
    fn observations<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        observations_to_py(py, self.inner.problem().observations())
    }

    /// Export the complete canonical task specification as a plain dict.
    fn to_dict<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let d = PyDict::new(py);
        d.set_item("task_id_hex", self.task_id_hex())?;
        d.set_item("parameters", self.parameters(py)?)?;
        d.set_item("observations", self.observations(py)?)?;
        d.set_item("horizon", self.horizon(py)?)?;
        d.set_item("fallback_lower", self.fallback_lower(py)?)?;
        d.set_item("fallback_upper", self.fallback_upper(py)?)?;
        d.set_item("fallback_width", self.fallback_width(py)?)?;
        d.set_item("target_width", self.target_width(py)?)?;
        Ok(d)
    }

    fn __repr__(&self) -> String {
        format!(
            "BarrierTask(horizon={}/{}, shells={})",
            self.inner.horizon().numerator(),
            self.inner.horizon().denominator(),
            self.inner.problem().observations().len()
        )
    }
}

/// Interactive, forkable, work-metered RLVR environment for `navier::barrier`.
#[pyclass(module = "navier")]
pub struct BarrierEnv {
    inner: RustBarrierEnv,
}

#[pymethods]
impl BarrierEnv {
    /// Construct a fresh `BarrierEnv` for `task` under an optional `WorkBudget`
    /// and `allow_startup_probe` flag (default `False`).
    #[new]
    #[pyo3(signature = (task, *, budget=None, allow_startup_probe=None))]
    fn new(
        task: &BarrierTask,
        budget: Option<WorkBudget>,
        allow_startup_probe: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let allow_startup_probe = match allow_startup_probe {
            Some(obj) if !obj.is_none() => extract_bool(obj, "allow_startup_probe")?,
            _ => false,
        };
        let budget = budget.map_or(DEFAULT_BARRIER_BUDGET, |b| b.inner);
        Ok(Self {
            inner: RustBarrierEnv::from_shared_with_config(
                Arc::clone(&task.inner),
                budget,
                BarrierEnvConfig {
                    allow_startup_probe,
                },
            ),
        })
    }

    /// Immutable assigned `BarrierTask`.
    #[getter]
    fn task(&self) -> BarrierTask {
        BarrierTask {
            inner: Arc::new(self.inner.task().clone()),
        }
    }

    /// Canonical hex identity of the assigned task.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Current episode status (`'running'`, `'settled'`, or `'truncated'`).
    #[getter]
    fn status(&self) -> &'static str {
        format_status(self.inner.status())
    }

    /// Configured `WorkBudget`.
    #[getter]
    fn budget(&self) -> WorkBudget {
        WorkBudget {
            inner: self.inner.budget(),
        }
    }

    /// Cumulative logical work billed so far.
    #[getter]
    fn usage(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.usage(),
        }
    }

    /// Remaining logical work allowance.
    #[getter]
    fn remaining(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.remaining(),
        }
    }

    /// Monotonic owner lifecycle counters.
    #[getter]
    fn counters(&self) -> OwnerCounters {
        OwnerCounters {
            inner: self.inner.counters(),
        }
    }

    /// Best certified `(lower, upper)` release interval as exact `Fraction`s, or `None`.
    #[getter]
    fn best_interval<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        match self.inner.best_interval() {
            Some((lo, hi)) => Ok((
                big_rational_to_fraction(py, lo)?,
                big_rational_to_fraction(py, hi)?,
            )
                .into_pyobject(py)?
                .into_any()
                .unbind()),
            None => Ok(py.None()),
        }
    }

    /// Best certified interval width as an exact `Fraction`, or `None`.
    #[getter]
    fn best_width<'py>(&self, py: Python<'py>) -> PyResult<Py<PyAny>> {
        match self.inner.best_width() {
            Some(w) => big_rational_to_fraction(py, w),
            None => Ok(py.None()),
        }
    }

    /// Current structured observation without spending work budget.
    fn observation<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        observation_to_py(py, &self.inner.observation())
    }

    /// Fork the episode at its current committed state and remaining budget.
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
        }
    }

    /// Submit a candidate `(upper_deficit, lower_deficit)` polynomial-slab barrier pair.
    fn submit_pair<'py>(
        &mut self,
        py: Python<'py>,
        upper_deficit: &Bound<'py, PyAny>,
        lower_deficit: &Bound<'py, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode_budget = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, MAX_FFI_GCD_WORK);
        let pair = extract_pair(upper_deficit, lower_deficit, &mut decode_budget)?;
        let action = BarrierAction::submit_pair(pair);
        let step_out = py
            .detach(|| run_on_worker_stack(|| self.inner.step(action)))
            .map_err(|e| PyRuntimeError::new_err(format!("failed to spawn worker thread: {e}")))?;
        step_outcome_to_py(py, &step_out)
    }

    /// Metered speculative probe invoking `navier::barrier::propose_startup`
    /// without mutating committed state (requires `allow_startup_probe=True`).
    fn propose_startup<'py>(
        &mut self,
        py: Python<'py>,
        smoothing: &Bound<'py, PyAny>,
        durations: &Bound<'py, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode_budget = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, MAX_FFI_GCD_WORK);
        let smoothing_scalar = extract_scalar(smoothing, "smoothing", &mut decode_budget)?;
        let raw_durs = extract_bounded_any_vec(durations, "durations", MAX_SLABS)?;
        let mut dur_scalars = Vec::with_capacity(raw_durs.len());
        for d in &raw_durs {
            dur_scalars.push(extract_scalar(d, "durations", &mut decode_budget)?);
        }
        let action = BarrierAction::propose_startup(smoothing_scalar, dur_scalars);
        let step_out = py
            .detach(|| run_on_worker_stack(|| self.inner.step(action)))
            .map_err(|e| PyRuntimeError::new_err(format!("failed to spawn worker thread: {e}")))?;
        step_outcome_to_py(py, &step_out)
    }

    /// Explicitly settle the episode once a certified release interval exists.
    fn finish<'py>(&mut self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let step_out = py
            .detach(|| run_on_worker_stack(|| self.inner.step(BarrierAction::Finish)))
            .map_err(|e| PyRuntimeError::new_err(format!("failed to spawn worker thread: {e}")))?;
        step_outcome_to_py(py, &step_out)
    }

    /// Grade the episode using `BarrierWidthGrader` (exact RNE relative width reduction).
    #[pyo3(signature = (grader=None))]
    fn grade<'py>(
        &self,
        py: Python<'py>,
        grader: Option<BarrierWidthGrader>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let g = grader.map_or_else(RustBarrierWidthGrader::default, |x| x.inner);
        let out = g.grade_env(&self.inner);
        let d = PyDict::new(py);
        d.set_item("reward", out.reward)?;
        d.set_item("certified", out.certified)?;
        d.set_item("tightening", out.tightening)?;
        d.set_item("work_penalty", out.work_penalty)?;
        Ok(d)
    }
}

fn step_outcome_to_py<'py>(
    py: Python<'py>,
    out: &navier_env::StepOutcome<BarrierObservation, BarrierVerdict>,
) -> PyResult<Bound<'py, PyDict>> {
    let parts = verdict_to_py(py, &out.verdict)?;
    let d = PyDict::new(py);
    d.set_item("outcome", parts.outcome)?;
    d.set_item("status", format_status(out.status))?;
    d.set_item("certified", parts.certified)?;
    d.set_item("probe", parts.probe)?;
    d.set_item("refusal", parts.refusal)?;
    d.set_item("observation", observation_to_py(py, &out.observation)?)?;
    d.set_item(
        "step_usage",
        WorkUsage {
            inner: out.step_usage,
        },
    )?;
    d.set_item(
        "total_usage",
        WorkUsage {
            inner: out.total_usage,
        },
    )?;
    d.set_item(
        "remaining",
        WorkUsage {
            inner: out.remaining,
        },
    )?;
    d.set_item(
        "counters",
        OwnerCounters {
            inner: out.counters,
        },
    )?;
    Ok(d)
}

/// Deterministically generate a validated, guaranteed-solvable `BarrierTask` from `(seed, difficulty)`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn generate_barrier_task<'py>(
    py: Python<'py>,
    seed: &Bound<'py, PyAny>,
    difficulty: Option<&Bound<'py, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(obj) if !obj.is_none() => parse_difficulty_obj(obj)?,
        _ => navier_env::Difficulty::Medium,
    };
    let generated = py.detach(|| rust_generate_barrier_task(seed, difficulty));
    let d = PyDict::new(py);
    d.set_item(
        "task",
        BarrierTask {
            inner: Arc::new(generated.task),
        },
    )?;
    d.set_item("seed", generated.seed)?;
    d.set_item("difficulty", format_difficulty(generated.difficulty))?;
    d.set_item("family", generated.family.as_str())?;
    d.set_item("reference_pair", pair_to_py(py, &generated.reference_pair)?)?;
    d.set_item(
        "reference_width",
        big_rational_to_fraction(py, &generated.reference_width)?,
    )?;
    Ok(d)
}

fn extract_barrier_step(
    obj: &Bound<'_, PyAny>,
    ctx: &str,
    budget: &mut DecodeBudget,
) -> PyResult<BarrierAction> {
    let d = require_dict(obj, ctx)?;
    let kind = extract_tag_str(&get_required(&d, "kind", ctx)?, "kind")?;
    match kind.as_str() {
        "submit_pair" => {
            let upper = get_required(&d, "upper_deficit", ctx)?;
            let lower = get_required(&d, "lower_deficit", ctx)?;
            let pair = extract_pair(&upper, &lower, budget)?;
            Ok(BarrierAction::submit_pair(pair))
        }
        "propose_startup" => {
            let smoothing =
                extract_scalar(&get_required(&d, "smoothing", ctx)?, "smoothing", budget)?;
            let raw_durs = extract_bounded_any_vec(
                &get_required(&d, "durations", ctx)?,
                "durations",
                MAX_SLABS,
            )?;
            let mut durs = Vec::with_capacity(raw_durs.len());
            for item in &raw_durs {
                durs.push(extract_scalar(item, "durations", budget)?);
            }
            // Conservatively charge worst-case synthesized output size (2 proposals *
            // durations * up to MAX_PATCHES * 16 coefficients * 32 bytes each) against
            // the cumulative batch decode cap before worker dispatch.
            let synth_charge = durs
                .len()
                .max(1)
                .saturating_mul(2)
                .saturating_mul(MAX_PATCHES)
                .saturating_mul(16 * 32);
            budget.charge_bytes(synth_charge, ctx)?;
            Ok(BarrierAction::propose_startup(smoothing, durs))
        }
        "finish" => Ok(BarrierAction::Finish),
        _ => Err(PyValueError::new_err(
            "unknown barrier step kind: expected 'submit_pair', 'propose_startup', or 'finish'",
        )),
    }
}

struct SharedBarrierBatchItem {
    task: Arc<RustBarrierTask>,
    actions: Vec<BarrierAction>,
    budget: RustWorkBudget,
}

struct SharedBarrierBatchResult {
    task_id: navier_core::CanonicalId,
    status: navier_env::EpisodeStatus,
    best_receipt: Option<CertifiedBarrierInterval>,
    total_usage: navier_core::WorkUsage,
    counters: navier_core::OwnerCounters,
    verdicts: Vec<BarrierVerdict>,
    last_refusal: Option<BarrierRefusal>,
}

/// Evaluate a batch of `(BarrierTask, actions, budget?)` episodes in parallel without holding the GIL.
#[pyfunction]
#[pyo3(signature = (items, *, max_workers=None, grader=None, allow_startup_probe=None))]
pub fn evaluate_barrier_batch<'py>(
    py: Python<'py>,
    items: &Bound<'py, PyAny>,
    max_workers: Option<&Bound<'py, PyAny>>,
    grader: Option<BarrierWidthGrader>,
    allow_startup_probe: Option<&Bound<'py, PyAny>>,
) -> PyResult<Bound<'py, PyList>> {
    let allow_startup_probe = match allow_startup_probe {
        Some(obj) if !obj.is_none() => extract_bool(obj, "allow_startup_probe")?,
        _ => false,
    };
    let config = BarrierEnvConfig {
        allow_startup_probe,
    };
    let workers = match max_workers {
        Some(obj) if !obj.is_none() => {
            let w = extract_usize(obj, "max_workers")?;
            if w == 0 {
                return Err(PyValueError::new_err("max_workers must be >= 1"));
            }
            w
        }
        _ => std::thread::available_parallelism()
            .map(std::num::NonZeroUsize::get)
            .unwrap_or(1),
    };
    let rust_grader = grader.map_or_else(RustBarrierWidthGrader::default, |g| g.inner);
    let raw_items = extract_bounded_any_vec(items, "items", MAX_BATCH_SIZE)?;
    let mut decode_budget = DecodeBudget::new(MAX_BATCH_DECODE_BYTES, MAX_FFI_GCD_WORK);

    let mut batch: Vec<SharedBarrierBatchItem> = Vec::with_capacity(raw_items.len());
    let mut total_steps: usize = 0;

    for (idx, entry) in raw_items.iter().enumerate() {
        let ctx = format!("items[{idx}]");
        let tuple = extract_bounded_any_vec(entry, &ctx, 3)?;
        if !(2..=3).contains(&tuple.len()) {
            return Err(PyValueError::new_err(format!(
                "{ctx} must be a 2-tuple (task, actions) or 3-tuple (task, actions, budget)"
            )));
        }
        let task_ref = tuple[0]
            .extract::<PyRef<'_, BarrierTask>>()
            .map_err(|_| PyTypeError::new_err(format!("{ctx}[0] must be a BarrierTask")))?;
        // Tasks stay shared via Arc (no Problem/Segment deep-cloning); charge per-item
        // CanonicalId and output serialization overhead.
        let id_charge = task_ref
            .inner
            .task_id()
            .as_bytes()
            .len()
            .saturating_mul(6)
            .saturating_add(128);
        decode_budget.charge_bytes(id_charge, &ctx)?;

        let step_objs =
            extract_bounded_any_vec(&tuple[1], &format!("{ctx}[1]"), MAX_BATCH_STEPS_PER_ITEM)?;
        total_steps = total_steps.saturating_add(step_objs.len());
        if total_steps > MAX_BATCH_STEPS_TOTAL {
            return Err(PyValueError::new_err(format!(
                "aggregate barrier batch steps exceed cap ({MAX_BATCH_STEPS_TOTAL})"
            )));
        }
        let mut actions = Vec::with_capacity(step_objs.len());
        for (si, step_obj) in step_objs.iter().enumerate() {
            actions.push(extract_barrier_step(
                step_obj,
                &format!("{ctx}[1][{si}]"),
                &mut decode_budget,
            )?);
        }
        let budget: RustWorkBudget = if tuple.len() == 3 && !tuple[2].is_none() {
            tuple[2]
                .extract::<WorkBudget>()
                .map_err(|_| {
                    PyTypeError::new_err(format!("{ctx}[2] must be a WorkBudget or None"))
                })?
                .inner
        } else {
            DEFAULT_BARRIER_BUDGET
        };
        batch.push(SharedBarrierBatchItem {
            task: Arc::clone(&task_ref.inner),
            actions,
            budget,
        });
    }

    let budgets: Vec<RustWorkBudget> = batch.iter().map(|b| b.budget).collect();
    let results = py
        .detach(|| {
            eval_batch_parallel(&batch, workers, |item| {
                let mut env = RustBarrierEnv::from_shared_with_config(
                    Arc::clone(&item.task),
                    item.budget,
                    config,
                );
                let mut verdicts = Vec::with_capacity(item.actions.len());
                for action in &item.actions {
                    if env.status().is_done() {
                        break;
                    }
                    let outcome = env.step_ref(action);
                    verdicts.push(outcome.verdict);
                }
                SharedBarrierBatchResult {
                    task_id: env.task_id().clone(),
                    status: env.status(),
                    best_receipt: env.best_receipt().cloned(),
                    total_usage: env.usage(),
                    counters: env.counters(),
                    verdicts,
                    last_refusal: env.last_refusal().cloned(),
                }
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("batch worker execution failed: {e}")))?;

    let out = PyList::empty(py);
    for (res, budget) in results.iter().zip(budgets.iter()) {
        let graded = rust_grader.grade_receipt_for_task(
            &res.task_id,
            res.best_receipt.as_ref(),
            res.total_usage,
            *budget,
        );
        let d = PyDict::new(py);
        d.set_item("task_id_hex", hex_encode(&res.task_id))?;
        d.set_item("status", format_status(res.status))?;
        d.set_item("certified", graded.certified)?;
        d.set_item("reward", graded.reward)?;
        d.set_item("tightening", graded.tightening)?;
        d.set_item("work_penalty", graded.work_penalty)?;
        match &res.best_receipt {
            Some(r) => {
                d.set_item("best_lower", big_rational_to_fraction(py, r.lower())?)?;
                d.set_item("best_upper", big_rational_to_fraction(py, r.upper())?)?;
                d.set_item("best_width", big_rational_to_fraction(py, r.width())?)?;
                d.set_item("receipt", receipt_to_py(py, r)?)?;
            }
            None => {
                d.set_item("best_lower", py.None())?;
                d.set_item("best_upper", py.None())?;
                d.set_item("best_width", py.None())?;
                d.set_item("receipt", py.None())?;
            }
        }
        d.set_item(
            "total_usage",
            WorkUsage {
                inner: res.total_usage,
            },
        )?;
        d.set_item(
            "counters",
            OwnerCounters {
                inner: res.counters,
            },
        )?;
        let verdicts = PyList::empty(py);
        for v in &res.verdicts {
            let parts = verdict_to_py(py, v)?;
            let vd = PyDict::new(py);
            vd.set_item("outcome", parts.outcome)?;
            vd.set_item("certified", parts.certified)?;
            vd.set_item("probe", parts.probe)?;
            vd.set_item("refusal", parts.refusal)?;
            verdicts.append(vd)?;
        }
        d.set_item("verdicts", verdicts)?;
        match &res.last_refusal {
            Some(r) => d.set_item("last_refusal", refusal_to_py(py, r)?)?,
            None => d.set_item("last_refusal", py.None())?,
        }
        out.append(d)?;
    }
    Ok(out)
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<BarrierTask>()?;
    module.add_class::<BarrierEnv>()?;
    module.add_function(wrap_pyfunction!(generate_barrier_task, module)?)?;
    module.add_function(wrap_pyfunction!(evaluate_barrier_batch, module)?)?;
    Ok(())
}

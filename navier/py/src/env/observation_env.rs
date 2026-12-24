//! CPython bindings for `navier_env::observation` (`ObservationTask`,
//! `ObservationEnv`, procedural generator, and GIL-free parallel batch verifier).

use std::sync::Arc;

use navier::observation_certificates::{Edge, Refusal as KernelRefusal};
use navier_core::{Verdict, WorkBudget as RustWorkBudget};
use navier_env::{
    BinaryVerdictGrader as RustBinaryVerdictGrader, DEFAULT_OBSERVATION_BUDGET, Difficulty,
    Environment, OBSERVATION_MAX_EDGES, OBSERVATION_MAX_ENTRY, OBSERVATION_MAX_GENERATORS,
    OBSERVATION_MAX_PERIOD, OBSERVATION_MAX_STATES, ObservationAction,
    ObservationEnv as RustObservationEnv, ObservationEnvView, ObservationRefusal,
    ObservationTask as RustObservationTask, ObservationVerdict, StepOutcome, eval_batch_parallel,
    generate_observation_task as rust_generate_observation_task,
    reference_observation_action as rust_reference_observation_action, run_on_worker_stack,
};
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyTuple},
};

use crate::convert::{extract_bounded_any_vec, extract_i128, extract_usize};
use crate::env::{
    BinaryVerdictGrader, DecodeBudget, MAX_BATCH_DECODE_BYTES, MAX_BATCH_SIZE,
    MAX_SINGLE_DECODE_BYTES, OwnerCounters, WorkBudget, WorkUsage, budget_exceeded_dict,
    format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};

const MAX_PREFIX_LEN: usize = (OBSERVATION_MAX_ENTRY + 1) * OBSERVATION_MAX_STATES;
const MAX_TRAJECTORIES_LEN: usize =
    OBSERVATION_MAX_GENERATORS * (OBSERVATION_MAX_PERIOD + 1) * OBSERVATION_MAX_STATES;
const MAX_BLOCK_WEIGHTS_LEN: usize = OBSERVATION_MAX_GENERATORS * OBSERVATION_MAX_GENERATORS;

fn extract_metered_i128_vec(
    obj: &Bound<'_, PyAny>,
    name: &str,
    max_len: usize,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<i128>> {
    let items = extract_bounded_any_vec(obj, name, max_len)?;
    decode.charge_bytes(
        items.len().saturating_mul(std::mem::size_of::<i128>()),
        name,
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        out.push(extract_i128(item, &format!("{name}[{idx}]"))?);
    }
    Ok(out)
}

fn extract_edges(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<Edge>> {
    let items = extract_bounded_any_vec(obj, name, OBSERVATION_MAX_EDGES)?;
    decode.charge_bytes(
        items.len().saturating_mul(std::mem::size_of::<Edge>()),
        name,
    )?;
    let mut out = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "{name}[{idx}] must be a (source, target, weight) tuple"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if tup.len() != 3 {
            return Err(PyValueError::new_err(format!(
                "{name}[{idx}] must have length 3 (source, target, weight)"
            )));
        }
        out.push(Edge {
            source: extract_usize(&tup.get_item(0)?, &format!("{name}[{idx}][0]"))?,
            target: extract_usize(&tup.get_item(1)?, &format!("{name}[{idx}][1]"))?,
            weight: extract_i128(&tup.get_item(2)?, &format!("{name}[{idx}][2]"))?,
        });
    }
    Ok(out)
}

fn extract_observation_action_dict(
    dict: &Bound<'_, PyDict>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<ObservationAction> {
    decode.charge_bytes(std::mem::size_of::<ObservationAction>(), name)?;
    let get = |key: &str| -> PyResult<Bound<'_, PyAny>> {
        dict.get_item(key)?
            .ok_or_else(|| PyValueError::new_err(format!("{name} missing '{key}'")))
    };
    let witness_scale = extract_i128(&get("witness_scale")?, &format!("{name}.witness_scale"))?;
    let primal = extract_metered_i128_vec(
        &get("primal")?,
        &format!("{name}.primal"),
        OBSERVATION_MAX_STATES,
        decode,
    )?;
    let dual = extract_metered_i128_vec(
        &get("dual")?,
        &format!("{name}.dual"),
        OBSERVATION_MAX_STATES,
        decode,
    )?;
    let entry_time = extract_usize(&get("entry_time")?, &format!("{name}.entry_time"))?;
    let period = extract_usize(&get("period")?, &format!("{name}.period"))?;
    let prefix = extract_metered_i128_vec(
        &get("prefix")?,
        &format!("{name}.prefix"),
        MAX_PREFIX_LEN,
        decode,
    )?;
    let trajectories = extract_metered_i128_vec(
        &get("trajectories")?,
        &format!("{name}.trajectories"),
        MAX_TRAJECTORIES_LEN,
        decode,
    )?;
    let heights = extract_metered_i128_vec(
        &get("heights")?,
        &format!("{name}.heights"),
        OBSERVATION_MAX_GENERATORS,
        decode,
    )?;
    let coefficient_denominator = extract_i128(
        &get("coefficient_denominator")?,
        &format!("{name}.coefficient_denominator"),
    )?;
    let entry_weights = extract_metered_i128_vec(
        &get("entry_weights")?,
        &format!("{name}.entry_weights"),
        OBSERVATION_MAX_GENERATORS,
        decode,
    )?;
    let block_weights = extract_metered_i128_vec(
        &get("block_weights")?,
        &format!("{name}.block_weights"),
        MAX_BLOCK_WEIGHTS_LEN,
        decode,
    )?;
    Ok(ObservationAction {
        witness_scale,
        primal,
        dual,
        entry_time,
        period,
        prefix,
        trajectories,
        heights,
        coefficient_denominator,
        entry_weights,
        block_weights,
    })
}

fn refusal_to_dict<'py>(
    py: Python<'py>,
    reason: ObservationRefusal,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match reason {
        ObservationRefusal::EpisodeClosed => {
            d.set_item("kind", "episode_closed")?;
        }
        ObservationRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, b)?)?;
        }
        ObservationRefusal::InvalidScale => {
            d.set_item("kind", "invalid_scale")?;
        }
        ObservationRefusal::Kernel(k) => match k {
            KernelRefusal::Capacity => d.set_item("kind", "capacity")?,
            KernelRefusal::Arithmetic => d.set_item("kind", "arithmetic")?,
            KernelRefusal::Denominator => d.set_item("kind", "denominator")?,
            KernelRefusal::Shape => d.set_item("kind", "shape")?,
            KernelRefusal::Mass(state) => {
                d.set_item("kind", "mass")?;
                d.set_item("state", state)?;
            }
            KernelRefusal::Edge(index) => {
                d.set_item("kind", "edge")?;
                d.set_item("index", index)?;
            }
            KernelRefusal::Row(state) => {
                d.set_item("kind", "row")?;
                d.set_item("state", state)?;
            }
            KernelRefusal::Stationarity(state) => {
                d.set_item("kind", "stationarity")?;
                d.set_item("state", state)?;
            }
            KernelRefusal::Primal(state) => {
                d.set_item("kind", "primal")?;
                d.set_item("state", state)?;
            }
            KernelRefusal::Adjoint(state) => {
                d.set_item("kind", "adjoint")?;
                d.set_item("state", state)?;
            }
            KernelRefusal::PrefixStep { horizon, state } => {
                d.set_item("kind", "prefix_step")?;
                d.set_item("horizon", horizon)?;
                d.set_item("state", state)?;
            }
            KernelRefusal::GeneratorStep {
                generator,
                step,
                state,
            } => {
                d.set_item("kind", "generator_step")?;
                d.set_item("generator", generator)?;
                d.set_item("step", step)?;
                d.set_item("state", state)?;
            }
            KernelRefusal::NegativeCoefficient => {
                d.set_item("kind", "negative_coefficient")?;
            }
            KernelRefusal::Entry => {
                d.set_item("kind", "entry")?;
            }
            KernelRefusal::Block(generator) => {
                d.set_item("kind", "block")?;
                d.set_item("generator", generator)?;
            }
            KernelRefusal::PrefixExceeds(horizon) => {
                d.set_item("kind", "prefix_exceeds")?;
                d.set_item("horizon", horizon)?;
            }
            KernelRefusal::UnsafeResidue { generator, residue } => {
                d.set_item("kind", "unsafe_residue")?;
                d.set_item("generator", generator)?;
                d.set_item("residue", residue)?;
            }
        },
    }
    Ok(d)
}

fn observation_to_dict<'py>(
    py: Python<'py>,
    obs: &ObservationEnvView,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("state_count", obs.state_count)?;
    d.set_item("edge_count", obs.edge_count)?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("attempts", obs.attempts)?;
    match obs.settled_rate_parts {
        Some(parts) => d.set_item("settled_rate_parts", parts)?,
        None => d.set_item("settled_rate_parts", py.None())?,
    }
    match obs.last_refusal {
        Some(r) => d.set_item("last_refusal", refusal_to_dict(py, r)?)?,
        None => d.set_item("last_refusal", py.None())?,
    }
    Ok(d)
}

fn step_outcome_to_dict<'py>(
    py: Python<'py>,
    step: &StepOutcome<ObservationEnvView, ObservationVerdict>,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("observation", observation_to_dict(py, &step.observation)?)?;
    d.set_item("status", format_status(step.status))?;
    d.set_item(
        "step_usage",
        WorkUsage {
            inner: step.step_usage,
        },
    )?;
    d.set_item(
        "total_usage",
        WorkUsage {
            inner: step.total_usage,
        },
    )?;
    d.set_item(
        "remaining",
        WorkUsage {
            inner: step.remaining,
        },
    )?;
    d.set_item(
        "counters",
        OwnerCounters {
            inner: step.counters,
        },
    )?;
    match &step.verdict {
        Verdict::Certified(receipt) => {
            d.set_item("outcome", "certified")?;
            d.set_item("task_id_hex", hex_encode(receipt.task_id()))?;
            d.set_item("variance_rate_parts", receipt.variance_rate_parts())?;
            d.set_item("entry_time", receipt.entry_time())?;
            d.set_item("period", receipt.period())?;
            d.set_item("generators", receipt.generators())?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Refused(reason) => {
            d.set_item("outcome", "refused")?;
            d.set_item("refusal", refusal_to_dict(py, *reason)?)?;
        }
        Verdict::Refuted(never) | Verdict::Inconclusive(never) => match *never {},
    }
    Ok(d)
}

/// Validated, canonically identified stationary Markov-chain variance task.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct ObservationTask {
    pub(crate) inner: Arc<RustObservationTask>,
}

#[pymethods]
impl ObservationTask {
    /// Construct an `ObservationTask` from a validated stationary law and zero-mean residual.
    #[new]
    #[pyo3(signature = (*, transition_denominator, masses, edges, residual, residual_denominator=None))]
    fn new(
        transition_denominator: &Bound<'_, PyAny>,
        masses: &Bound<'_, PyAny>,
        edges: &Bound<'_, PyAny>,
        residual: &Bound<'_, PyAny>,
        residual_denominator: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        let t_den = extract_i128(transition_denominator, "transition_denominator")?;
        let parsed_masses =
            extract_metered_i128_vec(masses, "masses", OBSERVATION_MAX_STATES, &mut decode)?;
        let parsed_edges = extract_edges(edges, "edges", &mut decode)?;
        let parsed_residual =
            extract_metered_i128_vec(residual, "residual", OBSERVATION_MAX_STATES, &mut decode)?;
        let r_den = match residual_denominator {
            Some(v) => extract_i128(v, "residual_denominator")?,
            None => 1,
        };
        let task =
            RustObservationTask::new(t_den, parsed_masses, parsed_edges, parsed_residual, r_den)
                .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Common positive transition denominator.
    #[getter]
    fn transition_denominator(&self) -> i128 {
        self.inner.transition_denominator()
    }

    /// Positive integer stationary masses.
    #[getter]
    fn masses(&self) -> Vec<i128> {
        self.inner.masses().to_vec()
    }

    /// Checked sum of `masses`.
    #[getter]
    fn mass_sum(&self) -> i128 {
        self.inner.mass_sum()
    }

    /// Canonical sparse transition edges as `(source, target, weight)` tuples.
    #[getter]
    fn edges(&self) -> Vec<(usize, usize, i128)> {
        self.inner
            .edges()
            .iter()
            .map(|e| (e.source, e.target, e.weight))
            .collect()
    }

    /// Zero-mean readout residual numerators.
    #[getter]
    fn residual(&self) -> Vec<i128> {
        self.inner.residual().to_vec()
    }

    /// Positive residual denominator.
    #[getter]
    fn residual_denominator(&self) -> i128 {
        self.inner.residual_denominator()
    }

    /// Number of states in the Markov chain.
    #[getter]
    fn state_count(&self) -> usize {
        self.inner.state_count()
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    fn __repr__(&self) -> String {
        format!(
            "ObservationTask(states={}, edges={})",
            self.state_count(),
            self.inner.edges().len()
        )
    }
}

/// Interactive, forkable, work-metered RLVR environment for
/// `navier::observation_certificates`.
#[pyclass(module = "navier")]
pub struct ObservationEnv {
    inner: RustObservationEnv,
}

#[pymethods]
impl ObservationEnv {
    /// Create a fresh `ObservationEnv` episode for `task`.
    #[new]
    #[pyo3(signature = (task, *, budget=None))]
    fn new(task: &ObservationTask, budget: Option<WorkBudget>) -> Self {
        let budget = budget.map_or(DEFAULT_OBSERVATION_BUDGET, |b| b.inner);
        Self {
            inner: RustObservationEnv::from_shared(Arc::clone(&task.inner), budget),
        }
    }

    /// Assigned `ObservationTask`.
    #[getter]
    fn task(&self) -> ObservationTask {
        ObservationTask {
            inner: Arc::new(self.inner.task().clone()),
        }
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Current episode lifecycle status.
    #[getter]
    fn status(&self) -> &'static str {
        format_status(self.inner.status())
    }

    /// Declared work budget.
    #[getter]
    fn budget(&self) -> WorkBudget {
        WorkBudget {
            inner: self.inner.budget(),
        }
    }

    /// Cumulative work billed so far.
    #[getter]
    fn usage(&self) -> WorkUsage {
        WorkUsage {
            inner: self.inner.usage(),
        }
    }

    /// Remaining work allowance.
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

    /// Structured observation dictionary without spending work.
    fn observation<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        observation_to_dict(py, &self.inner.observation())
    }

    /// Fork the episode at its current committed state and remaining work budget.
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
        }
    }

    /// Submit a Poisson + conic block witness, releasing the GIL on a 2 MiB stack.
    #[pyo3(signature = (*, witness_scale, primal, dual, entry_time, period, prefix, trajectories, heights, coefficient_denominator, entry_weights, block_weights))]
    #[allow(clippy::too_many_arguments)]
    fn submit_certificate<'py>(
        &mut self,
        py: Python<'py>,
        witness_scale: &Bound<'_, PyAny>,
        primal: &Bound<'_, PyAny>,
        dual: &Bound<'_, PyAny>,
        entry_time: &Bound<'_, PyAny>,
        period: &Bound<'_, PyAny>,
        prefix: &Bound<'_, PyAny>,
        trajectories: &Bound<'_, PyAny>,
        heights: &Bound<'_, PyAny>,
        coefficient_denominator: &Bound<'_, PyAny>,
        entry_weights: &Bound<'_, PyAny>,
        block_weights: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        decode.charge_bytes(std::mem::size_of::<ObservationAction>(), "certificate")?;
        let action = ObservationAction {
            witness_scale: extract_i128(witness_scale, "witness_scale")?,
            primal: extract_metered_i128_vec(
                primal,
                "primal",
                OBSERVATION_MAX_STATES,
                &mut decode,
            )?,
            dual: extract_metered_i128_vec(dual, "dual", OBSERVATION_MAX_STATES, &mut decode)?,
            entry_time: extract_usize(entry_time, "entry_time")?,
            period: extract_usize(period, "period")?,
            prefix: extract_metered_i128_vec(prefix, "prefix", MAX_PREFIX_LEN, &mut decode)?,
            trajectories: extract_metered_i128_vec(
                trajectories,
                "trajectories",
                MAX_TRAJECTORIES_LEN,
                &mut decode,
            )?,
            heights: extract_metered_i128_vec(
                heights,
                "heights",
                OBSERVATION_MAX_GENERATORS,
                &mut decode,
            )?,
            coefficient_denominator: extract_i128(
                coefficient_denominator,
                "coefficient_denominator",
            )?,
            entry_weights: extract_metered_i128_vec(
                entry_weights,
                "entry_weights",
                OBSERVATION_MAX_GENERATORS,
                &mut decode,
            )?,
            block_weights: extract_metered_i128_vec(
                block_weights,
                "block_weights",
                MAX_BLOCK_WEIGHTS_LEN,
                &mut decode,
            )?,
        };
        // Steps in place, so work billed before a panic stays billed.
        let step = py
            .detach(|| run_on_worker_stack(|| self.inner.step_ref(&action)))
            .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
        step_outcome_to_dict(py, &step)
    }

    /// Grade this episode's verified outcome using `grader` (defaults to `BinaryVerdictGrader()`).
    #[pyo3(signature = (grader=None))]
    fn grade<'py>(
        &self,
        py: Python<'py>,
        grader: Option<BinaryVerdictGrader>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let grader = grader.map_or_else(RustBinaryVerdictGrader::default, |g| g.inner);
        let verdict: Verdict<(), (), (), ()> = if self.inner.settled_receipt().is_some() {
            Verdict::Certified(())
        } else {
            Verdict::Inconclusive(())
        };
        let out = grader.grade(&verdict, self.inner.usage(), self.inner.budget());
        let d = PyDict::new(py);
        d.set_item("reward", out.reward)?;
        d.set_item("settled", out.settled)?;
        d.set_item("work_penalty", out.work_penalty)?;
        Ok(d)
    }
}

/// Deterministically generate a validated, guaranteed-solvable `ObservationTask`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn generate_observation_task<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = crate::convert::extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(v) => parse_difficulty_obj(v)?,
        None => Difficulty::Medium,
    };
    let generated = rust_generate_observation_task(seed, difficulty);
    let d = PyDict::new(py);
    d.set_item(
        "task",
        ObservationTask {
            inner: Arc::new(generated.task),
        },
    )?;
    d.set_item("seed", generated.seed)?;
    d.set_item("difficulty", format_difficulty(generated.difficulty))?;
    d.set_item("reversible", generated.reversible)?;
    Ok(d)
}

/// Reference solution of `generate_observation_task(seed, difficulty)`, as the
/// arguments of `ObservationEnv.submit_certificate`.
///
/// This is a solution, for benchmarks and tests. Never show it to a policy.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn reference_observation_action<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = crate::convert::extract_u64(seed, "seed")?;
    let difficulty = difficulty.map_or(Ok(Difficulty::Medium), parse_difficulty_obj)?;
    let action = rust_reference_observation_action(seed, difficulty);
    let d = PyDict::new(py);
    d.set_item("witness_scale", action.witness_scale)?;
    d.set_item("primal", action.primal)?;
    d.set_item("dual", action.dual)?;
    d.set_item("entry_time", action.entry_time)?;
    d.set_item("period", action.period)?;
    d.set_item("prefix", action.prefix)?;
    d.set_item("trajectories", action.trajectories)?;
    d.set_item("heights", action.heights)?;
    d.set_item("coefficient_denominator", action.coefficient_denominator)?;
    d.set_item("entry_weights", action.entry_weights)?;
    d.set_item("block_weights", action.block_weights)?;
    Ok(d)
}

struct SharedObservationBatchItem {
    task: Arc<RustObservationTask>,
    action: ObservationAction,
    budget: RustWorkBudget,
}

/// Verify a batch of `(ObservationTask, witness_dict[, budget])` tuples in
/// parallel across up to `max_workers` 2 MiB-stack Rust threads while releasing
/// the GIL.
#[pyfunction]
#[pyo3(signature = (items, *, max_workers=None))]
pub fn verify_observation_batch<'py>(
    py: Python<'py>,
    items: &Bound<'_, PyAny>,
    max_workers: Option<&Bound<'_, PyAny>>,
) -> PyResult<Vec<Bound<'py, PyDict>>> {
    let workers = match max_workers {
        Some(v) => {
            let n = extract_usize(v, "max_workers")?;
            if n == 0 {
                return Err(PyValueError::new_err("max_workers must be >= 1"));
            }
            n
        }
        None => std::thread::available_parallelism()
            .map(|p| p.get())
            .unwrap_or(1),
    };
    let raw_items = extract_bounded_any_vec(items, "items", MAX_BATCH_SIZE)?;
    let mut decode = DecodeBudget::new(MAX_BATCH_DECODE_BYTES, 0);
    decode.charge_bytes(
        raw_items
            .len()
            .saturating_mul(std::mem::size_of::<SharedObservationBatchItem>()),
        "observation batch",
    )?;
    let mut batch = Vec::with_capacity(raw_items.len());
    for (idx, item) in raw_items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "items[{idx}] must be a tuple (task, witness_dict[, budget])"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if !(2..=3).contains(&tup.len()) {
            return Err(PyValueError::new_err(format!(
                "items[{idx}] tuple length must be 2 or 3"
            )));
        }
        let task_ref = tup.get_item(0)?.extract::<PyRef<'_, ObservationTask>>()?;
        // Account for per-item CanonicalId clones (observation + receipt) and
        // 2x-expanded hex strings returned to Python before dispatching workers.
        decode.charge_bytes(
            task_ref.inner.task_id().as_bytes().len().saturating_mul(6),
            "observation batch task_id",
        )?;
        let wit_obj = tup.get_item(1)?;
        let wd = wit_obj
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("items[{idx}][1] must be a witness dict")))?;
        let action = extract_observation_action_dict(wd, &format!("items[{idx}][1]"), &mut decode)?;
        let budget: RustWorkBudget = if tup.len() == 3 && !tup.get_item(2)?.is_none() {
            tup.get_item(2)?.extract::<PyRef<'_, WorkBudget>>()?.inner
        } else {
            DEFAULT_OBSERVATION_BUDGET
        };
        batch.push(SharedObservationBatchItem {
            task: Arc::clone(&task_ref.inner),
            action,
            budget,
        });
    }

    let results = py
        .detach(|| {
            eval_batch_parallel(&batch, workers, |item| {
                let mut env = RustObservationEnv::from_shared(Arc::clone(&item.task), item.budget);
                env.step_ref(&item.action)
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("batch worker spawn failed: {e}")))?;

    let mut out = Vec::with_capacity(results.len());
    for step in &results {
        out.push(step_outcome_to_dict(py, step)?);
    }
    Ok(out)
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<ObservationTask>()?;
    module.add_class::<ObservationEnv>()?;
    module.add_function(wrap_pyfunction!(generate_observation_task, module)?)?;
    module.add_function(wrap_pyfunction!(reference_observation_action, module)?)?;
    module.add_function(wrap_pyfunction!(verify_observation_batch, module)?)?;
    Ok(())
}

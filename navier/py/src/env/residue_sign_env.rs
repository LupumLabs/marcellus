//! CPython bindings for `navier_env::residue_sign` (`ResidueSignTask`,
//! `ResidueSignEnv`, procedural generator, and GIL-free parallel batch verifier).

use std::num::NonZeroU64;
use std::sync::Arc;

use navier::residue_sign::{
    MAX_MODULI, MAX_TERMS, Modulus, Refusal as KernelRefusal, Scale, Sign, Term,
};
use navier_core::{Verdict, WorkBudget as RustWorkBudget};
use navier_env::{
    BinaryVerdictGrader as RustBinaryVerdictGrader, DEFAULT_RESIDUE_SIGN_BUDGET, Difficulty,
    Environment, ResidueSignAction, ResidueSignEnv as RustResidueSignEnv, ResidueSignObservation,
    ResidueSignRefusal, ResidueSignTask as RustResidueSignTask, ResidueSignVerdict, StepOutcome,
    eval_batch_parallel, generate_residue_sign_task as rust_generate_residue_sign_task,
    run_on_worker_stack,
};
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyInt, PyString, PyTuple},
};

use crate::convert::{
    extract_bounded_any_vec, extract_i64, extract_tag_str, extract_u64, extract_usize,
};
use crate::env::{
    BinaryVerdictGrader, DecodeBudget, MAX_BATCH_DECODE_BYTES, MAX_BATCH_SIZE,
    MAX_SINGLE_DECODE_BYTES, OwnerCounters, WorkBudget, WorkUsage, budget_exceeded_dict,
    format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};

fn parse_sign(name: &str) -> PyResult<Sign> {
    match name {
        "negative" => Ok(Sign::Negative),
        "zero" => Ok(Sign::Zero),
        "positive" => Ok(Sign::Positive),
        _ => Err(PyValueError::new_err(
            "unknown sign: expected 'negative', 'zero', or 'positive'",
        )),
    }
}

fn format_sign(sign: Sign) -> &'static str {
    match sign {
        Sign::Negative => "negative",
        Sign::Zero => "zero",
        Sign::Positive => "positive",
    }
}

fn extract_term(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Term> {
    if !obj.is_exact_instance_of::<PyTuple>() {
        return Err(PyTypeError::new_err(format!(
            "{name} must be a (numerator, denominator) tuple of exact ints"
        )));
    }
    let tup = obj.cast::<PyTuple>()?;
    if tup.len() != 2 {
        return Err(PyValueError::new_err(format!(
            "{name} must have length 2 (numerator, denominator)"
        )));
    }
    let numerator = extract_i64(&tup.get_item(0)?, &format!("{name}[0]"))?;
    let den_raw = extract_u64(&tup.get_item(1)?, &format!("{name}[1]"))?;
    let denominator = NonZeroU64::new(den_raw)
        .ok_or_else(|| PyValueError::new_err(format!("{name}[1] denominator must be positive")))?;
    Ok(Term {
        numerator,
        denominator,
    })
}

fn extract_scale(obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Scale> {
    if obj.is_exact_instance_of::<PyString>() {
        let tag = extract_tag_str(obj, name)?;
        if tag == "product" {
            return Ok(Scale::Product);
        }
        return Err(PyValueError::new_err(format!(
            "{name} must be 'product' or a positive exact int"
        )));
    }
    if obj.is_exact_instance_of::<PyInt>() {
        let val = extract_u64(obj, name)?;
        let nz = NonZeroU64::new(val)
            .ok_or_else(|| PyValueError::new_err(format!("{name} must be positive")))?;
        return Ok(Scale::Common(nz));
    }
    Err(PyTypeError::new_err(format!(
        "{name} must be 'product' or a positive exact int"
    )))
}

fn extract_schedule(
    obj: &Bound<'_, PyAny>,
    name: &str,
    decode: &mut DecodeBudget,
) -> PyResult<Vec<Modulus>> {
    let raw = extract_bounded_any_vec(obj, name, MAX_MODULI)?;
    decode.charge_bytes(
        raw.len().saturating_mul(std::mem::size_of::<Modulus>()),
        name,
    )?;
    let mut out = Vec::with_capacity(raw.len());
    for (idx, item) in raw.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "{name}[{idx}] must be a (modulus, cofactor_inverse) tuple"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if tup.len() != 2 {
            return Err(PyValueError::new_err(format!(
                "{name}[{idx}] must have length 2 (modulus, cofactor_inverse)"
            )));
        }
        out.push(Modulus {
            modulus: extract_u64(&tup.get_item(0)?, &format!("{name}[{idx}][0]"))?,
            cofactor_inverse: extract_u64(&tup.get_item(1)?, &format!("{name}[{idx}][1]"))?,
        });
    }
    Ok(out)
}

fn refusal_to_dict<'py>(
    py: Python<'py>,
    reason: ResidueSignRefusal,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match reason {
        ResidueSignRefusal::EpisodeClosed => {
            d.set_item("kind", "episode_closed")?;
        }
        ResidueSignRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, b)?)?;
        }
        ResidueSignRefusal::SignMismatch => {
            d.set_item("kind", "sign_mismatch")?;
        }
        ResidueSignRefusal::Kernel(k) => match k {
            KernelRefusal::TooManyTerms => {
                d.set_item("kind", "too_many_terms")?;
            }
            KernelRefusal::ScheduleSize => {
                d.set_item("kind", "schedule_size")?;
            }
            KernelRefusal::IncompatibleScale { index } => {
                d.set_item("kind", "incompatible_scale")?;
                d.set_item("index", index)?;
            }
            KernelRefusal::InvalidModulus { index } => {
                d.set_item("kind", "invalid_modulus")?;
                d.set_item("index", index)?;
            }
            KernelRefusal::InvalidInverse { index } => {
                d.set_item("kind", "invalid_inverse")?;
                d.set_item("index", index)?;
            }
            KernelRefusal::MagnitudeCapacity => {
                d.set_item("kind", "magnitude_capacity")?;
            }
            KernelRefusal::InsufficientCoverage => {
                d.set_item("kind", "insufficient_coverage")?;
            }
            KernelRefusal::Allocation => {
                d.set_item("kind", "allocation")?;
            }
            KernelRefusal::ReadLimit {
                limit,
                used,
                needed,
            } => {
                d.set_item("kind", "read_limit")?;
                d.set_item("limit", limit)?;
                d.set_item("used", used)?;
                d.set_item("needed", needed)?;
            }
            KernelRefusal::RoundLimit { used } => {
                d.set_item("kind", "round_limit")?;
                d.set_item("used", used)?;
            }
            KernelRefusal::ReplayInvariant => {
                d.set_item("kind", "replay_invariant")?;
            }
        },
    }
    Ok(d)
}

fn observation_to_dict<'py>(
    py: Python<'py>,
    obs: &ResidueSignObservation,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("term_count", obs.term_count)?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("attempts", obs.attempts)?;
    match obs.settled_sign {
        Some(s) => d.set_item("settled_sign", format_sign(s))?,
        None => d.set_item("settled_sign", py.None())?,
    }
    match obs.last_refusal {
        Some(r) => d.set_item("last_refusal", refusal_to_dict(py, r)?)?,
        None => d.set_item("last_refusal", py.None())?,
    }
    Ok(d)
}

fn step_outcome_to_dict<'py>(
    py: Python<'py>,
    step: &StepOutcome<ResidueSignObservation, ResidueSignVerdict>,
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
            d.set_item("sign", format_sign(receipt.sign()))?;
            match receipt.scale() {
                Scale::Product => d.set_item("scale", "product")?,
                Scale::Common(s) => d.set_item("scale", s.get())?,
            }
            d.set_item("schedule_len", receipt.schedule_len())?;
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

/// Validated, canonically identified `residue_sign` CRT rational comparison task.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct ResidueSignTask {
    pub(crate) inner: Arc<RustResidueSignTask>,
}

#[pymethods]
impl ResidueSignTask {
    /// Construct a `ResidueSignTask` from `terms` (1..=4096 `(num, den)` tuples)
    /// and `candidate` (`(num, den)` tuple).
    #[new]
    fn new(terms: &Bound<'_, PyAny>, candidate: &Bound<'_, PyAny>) -> PyResult<Self> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        let raw_terms = extract_bounded_any_vec(terms, "terms", MAX_TERMS)?;
        decode.charge_bytes(
            raw_terms.len().saturating_mul(std::mem::size_of::<Term>()),
            "terms",
        )?;
        let mut parsed_terms = Vec::with_capacity(raw_terms.len());
        for (idx, item) in raw_terms.iter().enumerate() {
            parsed_terms.push(extract_term(item, &format!("terms[{idx}]"))?);
        }
        let parsed_cand = extract_term(candidate, "candidate")?;
        let task = RustResidueSignTask::new(parsed_terms, parsed_cand)
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self {
            inner: Arc::new(task),
        })
    }

    /// Rational summands as `(numerator, denominator)` tuples.
    #[getter]
    fn terms(&self) -> Vec<(i64, u64)> {
        self.inner
            .terms()
            .iter()
            .map(|t| (t.numerator, t.denominator.get()))
            .collect()
    }

    /// Candidate rational as `(numerator, denominator)`.
    #[getter]
    fn candidate(&self) -> (i64, u64) {
        let c = self.inner.candidate();
        (c.numerator, c.denominator.get())
    }

    /// Number of summands in `terms`.
    #[getter]
    fn term_count(&self) -> usize {
        self.inner.terms().len()
    }

    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    fn __repr__(&self) -> String {
        format!("ResidueSignTask(term_count={})", self.term_count())
    }
}

/// Interactive, forkable, work-metered RLVR environment for `navier::residue_sign`.
#[pyclass(module = "navier")]
pub struct ResidueSignEnv {
    inner: RustResidueSignEnv,
}

#[pymethods]
impl ResidueSignEnv {
    /// Create a fresh `ResidueSignEnv` episode for `task`.
    #[new]
    #[pyo3(signature = (task, *, budget=None))]
    fn new(task: &ResidueSignTask, budget: Option<WorkBudget>) -> Self {
        let budget = budget.map_or(DEFAULT_RESIDUE_SIGN_BUDGET, |b| b.inner);
        Self {
            inner: RustResidueSignEnv::from_shared(Arc::clone(&task.inner), budget),
        }
    }

    /// Assigned `ResidueSignTask`.
    #[getter]
    fn task(&self) -> ResidueSignTask {
        ResidueSignTask {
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

    /// Submit a claimed exact sign (`'negative'`, `'zero'`, `'positive'`),
    /// positive scale (`'product'` or positive `int`), and coprime CRT schedule
    /// `[(modulus, cofactor_inverse), ...]`, releasing the GIL on a 2 MiB stack.
    #[pyo3(signature = (*, claimed_sign, scale, schedule))]
    fn submit_schedule<'py>(
        &mut self,
        py: Python<'py>,
        claimed_sign: &Bound<'_, PyAny>,
        scale: &Bound<'_, PyAny>,
        schedule: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let mut decode = DecodeBudget::new(MAX_SINGLE_DECODE_BYTES, 0);
        let sign = parse_sign(&extract_tag_str(claimed_sign, "claimed_sign")?)?;
        let parsed_scale = extract_scale(scale, "scale")?;
        let parsed_schedule = extract_schedule(schedule, "schedule", &mut decode)?;
        let action = ResidueSignAction::SubmitSchedule {
            claimed_sign: sign,
            scale: parsed_scale,
            schedule: parsed_schedule,
        };
        let mut env_copy = self.inner.clone();
        let (next_env, step) = py
            .detach(|| {
                run_on_worker_stack(move || {
                    let step = env_copy.step_ref(&action);
                    (env_copy, step)
                })
            })
            .map_err(|e| PyRuntimeError::new_err(format!("worker thread spawn failed: {e}")))?;
        self.inner = next_env;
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

/// Deterministically generate a calibrated `ResidueSignTask` for `(seed, difficulty)`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn generate_residue_sign_task<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(v) => parse_difficulty_obj(v)?,
        None => Difficulty::Medium,
    };
    let generated = rust_generate_residue_sign_task(seed, difficulty);
    let d = PyDict::new(py);
    d.set_item(
        "task",
        ResidueSignTask {
            inner: Arc::new(generated.task),
        },
    )?;
    d.set_item("seed", generated.seed)?;
    d.set_item("difficulty", format_difficulty(generated.difficulty))?;
    d.set_item("expected_sign", format_sign(generated.expected_sign))?;
    d.set_item("common_scale", generated.common_scale.get())?;
    Ok(d)
}

struct SharedResidueSignBatchItem {
    task: Arc<RustResidueSignTask>,
    action: ResidueSignAction,
    budget: RustWorkBudget,
}

/// Verify a batch of `(ResidueSignTask, action_dict[, budget])` tuples in
/// parallel across up to `max_workers` 2 MiB-stack Rust threads while releasing
/// the GIL.
#[pyfunction]
#[pyo3(signature = (items, *, max_workers=None))]
pub fn verify_residue_sign_batch<'py>(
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
            .saturating_mul(std::mem::size_of::<SharedResidueSignBatchItem>()),
        "residue_sign batch",
    )?;
    let mut batch = Vec::with_capacity(raw_items.len());
    for (idx, item) in raw_items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "items[{idx}] must be a tuple (task, action_dict[, budget])"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if !(2..=3).contains(&tup.len()) {
            return Err(PyValueError::new_err(format!(
                "items[{idx}] tuple length must be 2 or 3"
            )));
        }
        let task_ref = tup.get_item(0)?.extract::<PyRef<'_, ResidueSignTask>>()?;
        // Account for per-item CanonicalId clones (observation + receipt) and
        // 2x-expanded hex strings returned to Python before dispatching workers.
        decode.charge_bytes(
            task_ref.inner.task_id().as_bytes().len().saturating_mul(6),
            "residue_sign batch task_id",
        )?;
        let action_obj = tup.get_item(1)?;
        let ad = action_obj
            .cast::<PyDict>()
            .map_err(|_| PyTypeError::new_err(format!("items[{idx}][1] must be an action dict")))?;
        let sign_obj = ad.get_item("claimed_sign")?.ok_or_else(|| {
            PyValueError::new_err(format!("items[{idx}][1] missing 'claimed_sign'"))
        })?;
        let scale_obj = ad
            .get_item("scale")?
            .ok_or_else(|| PyValueError::new_err(format!("items[{idx}][1] missing 'scale'")))?;
        let sched_obj = ad
            .get_item("schedule")?
            .ok_or_else(|| PyValueError::new_err(format!("items[{idx}][1] missing 'schedule'")))?;
        let claimed_sign = parse_sign(&extract_tag_str(
            &sign_obj,
            &format!("items[{idx}][1].claimed_sign"),
        )?)?;
        let scale = extract_scale(&scale_obj, &format!("items[{idx}][1].scale"))?;
        let schedule = extract_schedule(
            &sched_obj,
            &format!("items[{idx}][1].schedule"),
            &mut decode,
        )?;
        let budget: RustWorkBudget = if tup.len() == 3 && !tup.get_item(2)?.is_none() {
            tup.get_item(2)?.extract::<PyRef<'_, WorkBudget>>()?.inner
        } else {
            DEFAULT_RESIDUE_SIGN_BUDGET
        };
        batch.push(SharedResidueSignBatchItem {
            task: Arc::clone(&task_ref.inner),
            action: ResidueSignAction::SubmitSchedule {
                claimed_sign,
                scale,
                schedule,
            },
            budget,
        });
    }

    let results = py
        .detach(|| {
            eval_batch_parallel(&batch, workers, |item| {
                let mut env = RustResidueSignEnv::from_shared(Arc::clone(&item.task), item.budget);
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
    module.add_class::<ResidueSignTask>()?;
    module.add_class::<ResidueSignEnv>()?;
    module.add_function(wrap_pyfunction!(generate_residue_sign_task, module)?)?;
    module.add_function(wrap_pyfunction!(verify_residue_sign_batch, module)?)?;
    Ok(())
}

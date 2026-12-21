//! CPython bindings for `navier_env::film` discrete physical control RLVR
//! environment, procedural generator, and GIL-free parallel batch evaluator.

use std::sync::Arc;

use navier_core::{
    CanonicalId, OwnerCounters as RustOwnerCounters, Verdict, WorkBudget as RustWorkBudget,
    WorkUsage as RustWorkUsage,
};
use navier_env::{
    BinaryVerdictGrader as RustBinaryVerdictGrader, DEFAULT_FILM_BUDGET, Difficulty, Environment,
    EpisodeStatus, FilmAction, FilmEnv as RustFilmEnv, FilmEnvConfig, FilmGoal, FilmObservation,
    FilmProgress, FilmStepRefusal, FilmTask as RustFilmTask, FilmTickSummary, FilmVerdict,
    eval_batch_parallel, generate_film_task as rust_generate_film_task,
};
use pyo3::{
    exceptions::{PyRuntimeError, PyTypeError, PyValueError},
    prelude::*,
    types::{PyDict, PyTuple},
};

use crate::convert::{
    extract_bool, extract_bounded_any_vec, extract_i16, extract_u64, extract_usize,
};
use crate::env::{
    BinaryVerdictGrader, MAX_BATCH_SIZE, OwnerCounters, WorkBudget, WorkUsage,
    budget_exceeded_dict, format_difficulty, format_status, hex_encode, parse_difficulty_obj,
};

const MAX_BATCH_ACTIONS_PER_ITEM: usize = 4096;
const MAX_BATCH_ACTIONS_TOTAL: usize = 65_536;

fn goal_to_dict<'py>(py: Python<'py>, goal: FilmGoal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match goal {
        FilmGoal::RunoffAtLeast { min_runoff_nl } => {
            d.set_item("kind", "runoff_at_least")?;
            d.set_item("min_runoff_nl", min_runoff_nl)?;
        }
        FilmGoal::MaxFinalPane { max_on_pane_nl } => {
            d.set_item("kind", "max_final_pane")?;
            d.set_item("max_on_pane_nl", max_on_pane_nl)?;
        }
        FilmGoal::RetainWithin {
            min_on_pane_nl,
            max_on_pane_nl,
        } => {
            d.set_item("kind", "retain_within")?;
            d.set_item("min_on_pane_nl", min_on_pane_nl)?;
            d.set_item("max_on_pane_nl", max_on_pane_nl)?;
        }
    }
    Ok(d)
}

fn tick_summary_to_dict<'py>(
    py: Python<'py>,
    summary: FilmTickSummary,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("tick", summary.tick)?;
    d.set_item("before_nl", summary.before_nl)?;
    d.set_item("arrived_nl", summary.arrived_nl)?;
    d.set_item("on_pane_nl", summary.on_pane_nl)?;
    d.set_item("runoff_nl", summary.runoff_nl)?;
    d.set_item("evaporated_nl", summary.evaporated_nl)?;
    d.set_item("digest", summary.digest)?;
    let w = PyDict::new(py);
    w.set_item("arrivals", summary.work.arrivals)?;
    w.set_item("merges", summary.work.merges)?;
    w.set_item("moves", summary.work.moves)?;
    w.set_item("pair_checks", summary.work.pair_checks)?;
    d.set_item("work", w)?;
    Ok(d)
}

fn refusal_to_dict<'py>(py: Python<'py>, r: FilmStepRefusal) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    match r {
        FilmStepRefusal::EpisodeClosed => d.set_item("kind", "episode_closed")?,
        FilmStepRefusal::ProbeDisabled => d.set_item("kind", "probe_disabled")?,
        FilmStepRefusal::WindOutOfBounds { drift, min, max } => {
            d.set_item("kind", "wind_out_of_bounds")?;
            d.set_item("drift", drift)?;
            d.set_item("min", min)?;
            d.set_item("max", max)?;
        }
        FilmStepRefusal::Budget(b) => {
            d.set_item("kind", "budget")?;
            d.set_item("budget", budget_exceeded_dict(py, b)?)?;
        }
        FilmStepRefusal::Kernel { reason, work } => {
            d.set_item("kind", "kernel")?;
            d.set_item("reason", format!("{reason:?}"))?;
            let w = PyDict::new(py);
            w.set_item("arrivals", work.arrivals)?;
            w.set_item("merges", work.merges)?;
            w.set_item("moves", work.moves)?;
            w.set_item("pair_checks", work.pair_checks)?;
            d.set_item("work", w)?;
        }
        FilmStepRefusal::Checkpoint(e) => {
            d.set_item("kind", "checkpoint")?;
            d.set_item("reason", format!("{e:?}"))?;
        }
        FilmStepRefusal::LedgerInvariant => d.set_item("kind", "ledger_invariant")?,
    }
    Ok(d)
}

fn observation_to_dict<'py>(
    py: Python<'py>,
    obs: &FilmObservation,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("task_id_hex", hex_encode(&obs.task_id))?;
    d.set_item("status", format_status(obs.status))?;
    d.set_item("ticks_completed", obs.ticks_completed)?;
    d.set_item("horizon_ticks", obs.horizon_ticks)?;
    d.set_item("wind_bounds", obs.wind_bounds)?;
    d.set_item("allow_probe", obs.allow_probe)?;
    d.set_item("goal", goal_to_dict(py, obs.goal)?)?;
    d.set_item("on_pane_nl", obs.on_pane_nl)?;
    d.set_item("total_arrived_nl", obs.total_arrived_nl)?;
    d.set_item("total_runoff_nl", obs.total_runoff_nl)?;
    d.set_item("total_evaporated_nl", obs.total_evaporated_nl)?;
    let drops: Vec<(u16, u16, u16, u16)> = obs
        .drops
        .iter()
        .map(|drop| (drop.x, drop.y, drop.radius, drop.contact_permille))
        .collect();
    d.set_item("drops", drops)?;
    match obs.last_receipt {
        Some(r) => d.set_item("last_receipt", tick_summary_to_dict(py, r)?)?,
        None => d.set_item("last_receipt", py.None())?,
    }
    match obs.last_probe {
        Some(p) => d.set_item("last_probe", tick_summary_to_dict(py, p)?)?,
        None => d.set_item("last_probe", py.None())?,
    }
    match obs.last_refusal {
        Some(r) => d.set_item("last_refusal", refusal_to_dict(py, r)?)?,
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

fn step_outcome_to_dict<'py>(
    py: Python<'py>,
    step: &navier_env::StepOutcome<FilmObservation, FilmVerdict>,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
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
    d.set_item("observation", observation_to_dict(py, &step.observation)?)?;

    match &step.verdict {
        Verdict::Certified(receipt) => {
            d.set_item("outcome", "certified")?;
            d.set_item("task_id_hex", hex_encode(receipt.task_id()))?;
            d.set_item("final_on_pane_nl", receipt.final_on_pane_nl())?;
            d.set_item("total_runoff_nl", receipt.total_runoff_nl())?;
            d.set_item(
                "receipt",
                tick_summary_to_dict(py, receipt.final_receipt())?,
            )?;
            d.set_item("refusal", py.None())?;
        }
        Verdict::Inconclusive(progress) => {
            d.set_item("outcome", "inconclusive")?;
            d.set_item("refusal", py.None())?;
            match progress {
                FilmProgress::TickCommitted(s) => {
                    d.set_item("progress", "tick_committed")?;
                    d.set_item("receipt", tick_summary_to_dict(py, *s)?)?;
                }
                FilmProgress::Probed(s) => {
                    d.set_item("progress", "probed")?;
                    d.set_item("receipt", tick_summary_to_dict(py, *s)?)?;
                }
                FilmProgress::HorizonMissed(m) => {
                    d.set_item("progress", "horizon_missed")?;
                    d.set_item("final_on_pane_nl", m.final_on_pane_nl)?;
                    d.set_item("total_runoff_nl", m.total_runoff_nl)?;
                    d.set_item("receipt", tick_summary_to_dict(py, m.final_receipt)?)?;
                }
            }
        }
        Verdict::Refused(reason) => {
            d.set_item("outcome", "refused")?;
            d.set_item("refusal", refusal_to_dict(py, *reason)?)?;
        }
        Verdict::Refuted(never) => match *never {},
    }
    Ok(d)
}

/// Validated, canonically identified `navier::film` control RLVR task.
#[pyclass(frozen, module = "navier")]
#[derive(Clone)]
pub struct FilmTask {
    pub(crate) inner: Arc<RustFilmTask>,
}

#[pymethods]
impl FilmTask {
    /// Hex-encoded canonical task identity.
    #[getter]
    fn task_id_hex(&self) -> String {
        hex_encode(self.inner.task_id())
    }

    /// Pane dimensions `(cols, rows)`.
    #[getter]
    fn pane_dimensions(&self) -> (u16, u16) {
        self.inner.pane().dimensions()
    }

    /// Pane cell pitch in calibrated units.
    #[getter]
    fn pane_pitch(&self) -> u16 {
        self.inner.pane().pitch()
    }

    /// Deterministic rain arrival seed (`u64`).
    #[getter]
    fn rain_seed(&self) -> u64 {
        self.inner.rain_seed().0
    }

    /// Per-tick kernel work limits (`arrivals`, `merges`, `moves`).
    #[getter]
    fn per_tick_budget<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let b = self.inner.per_tick_budget();
        let d = PyDict::new(py);
        d.set_item("arrivals", b.arrivals)?;
        d.set_item("merges", b.merges)?;
        d.set_item("moves", b.moves)?;
        Ok(d)
    }

    /// Exact physical film law parameters (`critical_nl`, `coalesce_radius_cells`,
    /// `evaporation_nl_per_tick`, `rain`, and `bands`).
    #[getter]
    fn law<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        let law = self.inner.law();
        let rain = law.rain();
        let d = PyDict::new(py);
        d.set_item("critical_nl", law.critical_nl())?;
        d.set_item("coalesce_radius_cells", law.coalesce_radius_cells())?;
        d.set_item("evaporation_nl_per_tick", law.evaporation_nl_per_tick())?;
        let rd = PyDict::new(py);
        rd.set_item("attempts", rain.attempts())?;
        rd.set_item("chance_permille", rain.chance_permille())?;
        rd.set_item("min_volume_nl", rain.min_volume_nl())?;
        rd.set_item("max_volume_nl", rain.max_volume_nl())?;
        d.set_item("rain", rd)?;
        let mut bands = Vec::with_capacity(8);
        for band in law.bands() {
            let bd = PyDict::new(py);
            bd.set_item("max_volume_nl", band.max_volume_nl)?;
            bd.set_item("slide_cells_per_tick", band.slide_cells_per_tick)?;
            bd.set_item("radius", band.radius)?;
            bd.set_item("contact_permille", band.contact_permille)?;
            bands.push(bd);
        }
        d.set_item("bands", bands)?;
        Ok(d)
    }

    /// Episode horizon in physical ticks.
    #[getter]
    fn horizon_ticks(&self) -> u64 {
        self.inner.horizon_ticks()
    }

    /// Allowed inclusive `(min_drift, max_drift)` wind range.
    #[getter]
    fn wind_bounds(&self) -> (i16, i16) {
        self.inner.wind_bounds()
    }

    /// Terminal physical control goal dictionary.
    #[getter]
    fn goal<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        goal_to_dict(py, self.inner.goal())
    }

    fn __repr__(&self) -> String {
        format!(
            "FilmTask(pane={:?}, horizon_ticks={}, wind_bounds={:?})",
            self.pane_dimensions(),
            self.horizon_ticks(),
            self.wind_bounds()
        )
    }
}

/// Interactive, forkable, work-metered RLVR control environment for `navier::film`.
#[pyclass(module = "navier")]
pub struct FilmEnv {
    inner: RustFilmEnv,
}

#[pymethods]
impl FilmEnv {
    /// Create a fresh `FilmEnv` episode for `task`.
    #[new]
    #[pyo3(signature = (task, *, budget=None, allow_probe=None))]
    fn new(
        task: &FilmTask,
        budget: Option<WorkBudget>,
        allow_probe: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let allow_probe = match allow_probe {
            Some(obj) => extract_bool(obj, "allow_probe")?,
            None => true,
        };
        let config = FilmEnvConfig {
            budget: budget.map_or(DEFAULT_FILM_BUDGET, |b| b.inner),
            allow_probe,
        };
        Ok(Self {
            inner: RustFilmEnv::from_shared(Arc::clone(&task.inner), config),
        })
    }

    /// Assigned `FilmTask`.
    #[getter]
    fn task(&self) -> FilmTask {
        FilmTask {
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

    /// Current structured observation dictionary without spending work.
    fn observation<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyDict>> {
        observation_to_dict(py, &self.inner.observation())
    }

    /// Fork the episode at its current committed state and remaining work budget.
    fn fork(&self) -> Self {
        Self {
            inner: self.inner.fork(),
        }
    }

    /// Apply `wind_drift` and commit one conserved physical tick.
    fn step<'py>(
        &mut self,
        py: Python<'py>,
        wind_drift: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let drift = extract_i16(wind_drift, "wind_drift")?;
        let out = py.detach(|| self.inner.step(FilmAction::Step { wind_drift: drift }));
        step_outcome_to_dict(py, &out)
    }

    /// Speculatively evaluate `wind_drift` and cancel installation while billing work.
    fn probe<'py>(
        &mut self,
        py: Python<'py>,
        wind_drift: &Bound<'_, PyAny>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let drift = extract_i16(wind_drift, "wind_drift")?;
        let out = py.detach(|| self.inner.step(FilmAction::Probe { wind_drift: drift }));
        step_outcome_to_dict(py, &out)
    }

    /// Grade this episode's verified terminal goal using `grader` (defaults to `BinaryVerdictGrader()`).
    #[pyo3(signature = (grader=None))]
    fn grade<'py>(
        &self,
        py: Python<'py>,
        grader: Option<BinaryVerdictGrader>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let grader = grader.map_or_else(RustBinaryVerdictGrader::default, |g| g.inner);
        let verdict: Verdict<(), (), (), ()> = if self.inner.certified_goal().is_some() {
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

/// Deterministically generate a validated, guaranteed-solvable `FilmTask`.
#[pyfunction]
#[pyo3(signature = (seed, difficulty=None))]
pub fn generate_film_task<'py>(
    py: Python<'py>,
    seed: &Bound<'_, PyAny>,
    difficulty: Option<&Bound<'_, PyAny>>,
) -> PyResult<Bound<'py, PyDict>> {
    let seed = extract_u64(seed, "seed")?;
    let difficulty = match difficulty {
        Some(v) => parse_difficulty_obj(v)?,
        None => Difficulty::Medium,
    };
    let g = rust_generate_film_task(seed, difficulty);
    let d = PyDict::new(py);
    d.set_item(
        "task",
        FilmTask {
            inner: Arc::new(g.task),
        },
    )?;
    d.set_item("seed", g.seed)?;
    d.set_item("difficulty", format_difficulty(g.difficulty))?;
    d.set_item("reference_wind_drift", g.reference_wind_drift)?;
    Ok(d)
}

struct FilmSummaryItem {
    task: Arc<RustFilmTask>,
    actions: Vec<i16>,
    budget: RustWorkBudget,
}

struct FilmSummaryResult {
    task_id: CanonicalId,
    status: EpisodeStatus,
    certified: bool,
    total_usage: RustWorkUsage,
    counters: RustOwnerCounters,
}

/// Evaluate a batch of `(FilmTask, wind_drifts[, budget])` step rollouts in
/// parallel across Rust worker threads while releasing the GIL.
///
/// Discards per-step verdicts immediately (O(1) memory per episode) and caps
/// total actions across the entire batch at 65,536.
#[pyfunction]
#[pyo3(signature = (items, *, max_workers=None))]
pub fn evaluate_film_batch<'py>(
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
    let mut batch = Vec::with_capacity(raw_items.len());
    let mut total_actions: usize = 0;
    for (idx, item) in raw_items.iter().enumerate() {
        if !item.is_exact_instance_of::<PyTuple>() {
            return Err(PyTypeError::new_err(format!(
                "items[{idx}] must be a tuple (task, wind_drifts[, budget])"
            )));
        }
        let tup = item.cast::<PyTuple>()?;
        if !(2..=3).contains(&tup.len()) {
            return Err(PyValueError::new_err(format!(
                "items[{idx}] tuple length must be 2 or 3"
            )));
        }
        let task_ref = tup.get_item(0)?.extract::<PyRef<'_, FilmTask>>()?;
        let remaining_total = MAX_BATCH_ACTIONS_TOTAL.saturating_sub(total_actions);
        let item_cap = MAX_BATCH_ACTIONS_PER_ITEM.min(remaining_total);
        let raw_actions =
            extract_bounded_any_vec(&tup.get_item(1)?, &format!("items[{idx}][1]"), item_cap)?;
        total_actions += raw_actions.len();
        let mut actions = Vec::with_capacity(raw_actions.len());
        for (j, act) in raw_actions.iter().enumerate() {
            actions.push(extract_i16(act, &format!("items[{idx}][1][{j}]"))?);
        }
        let budget: RustWorkBudget = if tup.len() == 3 && !tup.get_item(2)?.is_none() {
            tup.get_item(2)?.extract::<PyRef<'_, WorkBudget>>()?.inner
        } else {
            DEFAULT_FILM_BUDGET
        };
        batch.push(FilmSummaryItem {
            task: Arc::clone(&task_ref.inner),
            actions,
            budget,
        });
    }

    let results = py
        .detach(|| {
            eval_batch_parallel(&batch, workers, |item| {
                let mut env = RustFilmEnv::from_shared(
                    Arc::clone(&item.task),
                    FilmEnvConfig {
                        budget: item.budget,
                        allow_probe: false,
                    },
                );
                for &drift in &item.actions {
                    if env.status().is_done() {
                        break;
                    }
                    let _ = env.step(FilmAction::Step { wind_drift: drift });
                }
                FilmSummaryResult {
                    task_id: env.task_id().clone(),
                    status: env.status(),
                    certified: env.certified_goal().is_some(),
                    total_usage: env.usage(),
                    counters: env.counters(),
                }
            })
        })
        .map_err(|e| PyRuntimeError::new_err(format!("batch worker spawn failed: {e}")))?;

    let mut out = Vec::with_capacity(results.len());
    for res in &results {
        let d = PyDict::new(py);
        d.set_item("task_id_hex", hex_encode(&res.task_id))?;
        d.set_item("status", format_status(res.status))?;
        d.set_item("certified", res.certified)?;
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
        out.push(d);
    }
    Ok(out)
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<FilmTask>()?;
    module.add_class::<FilmEnv>()?;
    module.add_function(wrap_pyfunction!(generate_film_task, module)?)?;
    module.add_function(wrap_pyfunction!(evaluate_film_batch, module)?)?;
    Ok(())
}

//! CPython bindings for `navier-env` verifiable RLVR environments, procedural
//! task generators, exact work-metered graders, and GIL-free parallel batch
//! verification.

mod action_env;
mod barrier_env;
mod film_env;
mod observation_env;
mod residue_sign_env;
mod unit_sign_env;

use navier_core::{
    BudgetExceeded, CanonicalId, OwnerCounters as RustOwnerCounters, WorkBudget as RustWorkBudget,
    WorkResource, WorkUsage as RustWorkUsage,
};
use navier_env::{
    ActionGapGrader as RustActionGapGrader, BarrierWidthGrader as RustBarrierWidthGrader,
    BinaryVerdictGrader as RustBinaryVerdictGrader, DatasetSplit, Difficulty, EnvironmentDomain,
    EpisodeStatus, split_seed as rust_split_seed,
};
use pyo3::{exceptions::PyValueError, prelude::*, types::PyDict};

use crate::convert::{extract_f64_strict, extract_tag_str, extract_u64};

/// Maximum number of items accepted in one Python batch verification call.
pub(crate) const MAX_BATCH_SIZE: usize = 16_384;

/// Maximum cumulative decoded payload bytes permitted across one Python call
/// (prevents repeated-reference allocation amplification before verification).
pub(crate) const MAX_SINGLE_DECODE_BYTES: usize = 16 * 1024 * 1024;

/// Maximum cumulative decoded payload bytes permitted across one batch call.
pub(crate) const MAX_BATCH_DECODE_BYTES: usize = 32 * 1024 * 1024;

/// Maximum bit length permitted for exact integers/rationals parsed from Python.
pub(crate) const MAX_PY_RATIONAL_BITS: usize = 16_384;

/// Cumulative FFI decode budget preventing repeated-reference allocation and
/// GCD amplification before Rust verification begins.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DecodeBudget {
    remaining_bytes: usize,
    remaining_gcd_work: u64,
}

impl DecodeBudget {
    pub(crate) fn new(max_bytes: usize, max_gcd_work: u64) -> Self {
        Self {
            remaining_bytes: max_bytes,
            remaining_gcd_work: max_gcd_work,
        }
    }

    pub(crate) fn remaining_bytes(&self) -> usize {
        self.remaining_bytes
    }

    pub(crate) fn remaining_gcd_work(&self) -> u64 {
        self.remaining_gcd_work
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize, context: &str) -> PyResult<()> {
        match self.remaining_bytes.checked_sub(bytes) {
            Some(rem) => {
                self.remaining_bytes = rem;
                Ok(())
            }
            None => Err(PyValueError::new_err(format!(
                "{context} exceeds cumulative decoded memory cap"
            ))),
        }
    }

    pub(crate) fn charge_gcd_work(&mut self, work: u64, context: &str) -> PyResult<()> {
        match self.remaining_gcd_work.checked_sub(work) {
            Some(rem) => {
                self.remaining_gcd_work = rem;
                Ok(())
            }
            None => Err(PyValueError::new_err(format!(
                "{context} exceeds cumulative rational normalization work cap"
            ))),
        }
    }
}

pub(crate) fn parse_difficulty_obj(obj: &Bound<'_, PyAny>) -> PyResult<Difficulty> {
    let name = extract_tag_str(obj, "difficulty")?;
    parse_difficulty(&name)
}

pub(crate) fn hex_encode(id: &CanonicalId) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let bytes = id.as_bytes();
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub(crate) fn parse_difficulty(name: &str) -> PyResult<Difficulty> {
    match name {
        "easy" => Ok(Difficulty::Easy),
        "medium" => Ok(Difficulty::Medium),
        "hard" => Ok(Difficulty::Hard),
        _ => Err(PyValueError::new_err(
            "unknown difficulty: expected 'easy', 'medium', or 'hard'",
        )),
    }
}

pub(crate) fn format_difficulty(d: Difficulty) -> &'static str {
    match d {
        Difficulty::Easy => "easy",
        Difficulty::Medium => "medium",
        Difficulty::Hard => "hard",
    }
}

pub(crate) fn format_status(status: EpisodeStatus) -> &'static str {
    match status {
        EpisodeStatus::Running => "running",
        EpisodeStatus::Settled => "settled",
        EpisodeStatus::Truncated => "truncated",
    }
}

pub(crate) fn budget_exceeded_dict<'py>(
    py: Python<'py>,
    b: BudgetExceeded,
) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    let resource = match b.resource {
        WorkResource::ReadWords => "read_words",
        WorkResource::Rounds => "rounds",
        WorkResource::Actions => "actions",
    };
    d.set_item("resource", resource)?;
    d.set_item("requested", b.requested)?;
    d.set_item("remaining", b.remaining)?;
    Ok(d)
}

/// Resource ceilings enforced by an RLVR environment's monotonic work meter.
#[pyclass(frozen, from_py_object, module = "navier")]
#[derive(Clone, Copy)]
pub struct WorkBudget {
    pub(crate) inner: RustWorkBudget,
}

#[pymethods]
impl WorkBudget {
    /// Construct a work budget with explicit `max_read_words`, `max_rounds`, and `max_actions`.
    #[new]
    fn new(
        max_read_words: &Bound<'_, PyAny>,
        max_rounds: &Bound<'_, PyAny>,
        max_actions: &Bound<'_, PyAny>,
    ) -> PyResult<Self> {
        Ok(Self {
            inner: RustWorkBudget::new(
                extract_u64(max_read_words, "max_read_words")?,
                extract_u64(max_rounds, "max_rounds")?,
                extract_u64(max_actions, "max_actions")?,
            ),
        })
    }

    /// Return an unbounded work budget (`u64::MAX` in every dimension).
    #[staticmethod]
    fn unbounded() -> Self {
        Self {
            inner: RustWorkBudget::UNBOUNDED,
        }
    }

    /// Maximum logical 64-bit words readable during the episode.
    #[getter]
    fn max_read_words(&self) -> u64 {
        self.inner.max_read_words
    }

    /// Maximum evaluation rounds allowed during the episode.
    #[getter]
    fn max_rounds(&self) -> u64 {
        self.inner.max_rounds
    }

    /// Maximum discrete actions allowed during the episode.
    #[getter]
    fn max_actions(&self) -> u64 {
        self.inner.max_actions
    }

    fn __repr__(&self) -> String {
        format!(
            "WorkBudget(max_read_words={}, max_rounds={}, max_actions={})",
            self.inner.max_read_words, self.inner.max_rounds, self.inner.max_actions
        )
    }
}

/// Exact logical work consumed across a step or episode.
#[pyclass(frozen, module = "navier")]
#[derive(Clone, Copy)]
pub struct WorkUsage {
    pub(crate) inner: RustWorkUsage,
}

#[pymethods]
impl WorkUsage {
    /// Logical 64-bit input/record words billed.
    #[getter]
    fn read_words(&self) -> u64 {
        self.inner.read_words
    }

    /// Evaluation rounds billed.
    #[getter]
    fn rounds(&self) -> u64 {
        self.inner.rounds
    }

    /// Discrete actions attempted or committed.
    #[getter]
    fn actions(&self) -> u64 {
        self.inner.actions
    }

    fn __repr__(&self) -> String {
        format!(
            "WorkUsage(read_words={}, rounds={}, actions={})",
            self.inner.read_words, self.inner.rounds, self.inner.actions
        )
    }
}

/// Monotonic lifecycle counters maintained by an environment's owner.
#[pyclass(frozen, module = "navier")]
#[derive(Clone, Copy)]
pub struct OwnerCounters {
    pub(crate) inner: RustOwnerCounters,
}

#[pymethods]
impl OwnerCounters {
    /// Total preparation attempts started.
    #[getter]
    fn attempted(&self) -> u64 {
        self.inner.attempted
    }

    /// Preparations installed via commit.
    #[getter]
    fn committed(&self) -> u64 {
        self.inner.committed
    }

    /// Preparations cancelled (for example speculative probes).
    #[getter]
    fn cancelled(&self) -> u64 {
        self.inner.cancelled
    }

    /// Preparations refused by budget or domain validation.
    #[getter]
    fn refused(&self) -> u64 {
        self.inner.refused
    }

    fn __repr__(&self) -> String {
        format!(
            "OwnerCounters(attempted={}, committed={}, cancelled={}, refused={})",
            self.inner.attempted, self.inner.committed, self.inner.cancelled, self.inner.refused
        )
    }
}

/// Binary verifiable reward grader with optional bounded work-efficiency deduction.
#[pyclass(frozen, from_py_object, module = "navier")]
#[derive(Clone, Copy)]
pub struct BinaryVerdictGrader {
    pub(crate) inner: RustBinaryVerdictGrader,
}

#[pymethods]
impl BinaryVerdictGrader {
    /// Construct a validated binary grader (`settled_reward > 0`, `efficiency_fraction in [0, 0.5)`).
    #[new]
    #[pyo3(signature = (*, settled_reward=None, efficiency_fraction=None))]
    fn new(
        settled_reward: Option<&Bound<'_, PyAny>>,
        efficiency_fraction: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let settled_reward = match settled_reward {
            Some(v) => extract_f64_strict(v, "settled_reward")?,
            None => 1.0,
        };
        let efficiency_fraction = match efficiency_fraction {
            Some(v) => extract_f64_strict(v, "efficiency_fraction")?,
            None => 0.0,
        };
        let inner = RustBinaryVerdictGrader::new(settled_reward, efficiency_fraction)
            .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self { inner })
    }

    /// Base reward for a settled certified or refuted outcome.
    #[getter]
    fn settled_reward(&self) -> f64 {
        self.inner.settled_reward()
    }

    /// Maximum work-efficiency deduction fraction in `[0.0, 0.5)`.
    #[getter]
    fn efficiency_fraction(&self) -> f64 {
        self.inner.efficiency_fraction()
    }

    fn __repr__(&self) -> String {
        format!(
            "BinaryVerdictGrader(settled_reward={}, efficiency_fraction={})",
            self.inner.settled_reward(),
            self.inner.efficiency_fraction()
        )
    }
}

/// Exact monotone continuous RLVR grader for `ActionEnv` brackets.
#[pyclass(frozen, from_py_object, module = "navier")]
#[derive(Clone, Copy)]
pub struct ActionGapGrader {
    pub(crate) inner: RustActionGapGrader,
}

#[pymethods]
impl ActionGapGrader {
    /// Construct a validated gap grader.
    #[new]
    #[pyo3(signature = (*, bracket_reward=None, gap_bonus=None, gap_scale=None, efficiency_fraction=None))]
    fn new(
        bracket_reward: Option<&Bound<'_, PyAny>>,
        gap_bonus: Option<&Bound<'_, PyAny>>,
        gap_scale: Option<&Bound<'_, PyAny>>,
        efficiency_fraction: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let bracket_reward = match bracket_reward {
            Some(v) => extract_f64_strict(v, "bracket_reward")?,
            None => 0.4,
        };
        let gap_bonus = match gap_bonus {
            Some(v) => extract_f64_strict(v, "gap_bonus")?,
            None => 0.6,
        };
        let gap_scale = match gap_scale {
            Some(v) => extract_f64_strict(v, "gap_scale")?,
            None => 1.0,
        };
        let efficiency_fraction = match efficiency_fraction {
            Some(v) => extract_f64_strict(v, "efficiency_fraction")?,
            None => 0.0,
        };
        let inner =
            RustActionGapGrader::new(bracket_reward, gap_bonus, gap_scale, efficiency_fraction)
                .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self { inner })
    }

    fn __repr__(&self) -> String {
        format!("{:?}", self.inner)
    }
}

/// Exact monotone continuous RLVR grader for `BarrierEnv` release enclosures.
#[pyclass(frozen, from_py_object, module = "navier")]
#[derive(Clone, Copy)]
pub struct BarrierWidthGrader {
    pub(crate) inner: RustBarrierWidthGrader,
}

#[pymethods]
impl BarrierWidthGrader {
    /// Construct a validated barrier width grader.
    #[new]
    #[pyo3(signature = (*, verify_reward=None, tightening_bonus=None, efficiency_fraction=None))]
    fn new(
        verify_reward: Option<&Bound<'_, PyAny>>,
        tightening_bonus: Option<&Bound<'_, PyAny>>,
        efficiency_fraction: Option<&Bound<'_, PyAny>>,
    ) -> PyResult<Self> {
        let verify_reward = match verify_reward {
            Some(v) => extract_f64_strict(v, "verify_reward")?,
            None => 0.25,
        };
        let tightening_bonus = match tightening_bonus {
            Some(v) => extract_f64_strict(v, "tightening_bonus")?,
            None => 0.75,
        };
        let efficiency_fraction = match efficiency_fraction {
            Some(v) => extract_f64_strict(v, "efficiency_fraction")?,
            None => 0.0,
        };
        let inner =
            RustBarrierWidthGrader::new(verify_reward, tightening_bonus, efficiency_fraction)
                .map_err(|e| PyValueError::new_err(e.to_string()))?;
        Ok(Self { inner })
    }

    /// Base reward for any verified barrier enclosure.
    #[getter]
    fn verify_reward(&self) -> f64 {
        self.inner.verify_reward()
    }

    /// Bonus reward for 100% exact width reduction (`width == 0`).
    #[getter]
    fn tightening_bonus(&self) -> f64 {
        self.inner.tightening_bonus()
    }

    /// Maximum work-efficiency deduction fraction in `[0.0, 0.5)`.
    #[getter]
    fn efficiency_fraction(&self) -> f64 {
        self.inner.efficiency_fraction()
    }

    fn __repr__(&self) -> String {
        format!(
            "BarrierWidthGrader(verify_reward={}, tightening_bonus={}, efficiency_fraction={})",
            self.inner.verify_reward(),
            self.inner.tightening_bonus(),
            self.inner.efficiency_fraction()
        )
    }
}

/// Derive a deterministic, domain-separated `u64` seed for `(split, domain, index)`.
///
/// Injectively partitions all `(split, domain)` pairs for `index < 2^60` on the
/// five legacy domains (`unit_sign`, `action`, `film`, `residue_sign`, `observation`)
/// and for `index < 2^58` on `barrier`, rejecting out-of-range `barrier` indices
/// to prevent cross-split seed collisions.
#[pyfunction]
pub fn split_seed(
    split: &Bound<'_, PyAny>,
    domain: &Bound<'_, PyAny>,
    index: &Bound<'_, PyAny>,
) -> PyResult<u64> {
    let split = match extract_tag_str(split, "split")?.as_str() {
        "train" => DatasetSplit::Train,
        "validation" => DatasetSplit::Validation,
        "test" => DatasetSplit::Test,
        _ => {
            return Err(PyValueError::new_err(
                "unknown split: expected 'train', 'validation', or 'test'",
            ));
        }
    };
    let domain = match extract_tag_str(domain, "domain")?.as_str() {
        "unit_sign" => EnvironmentDomain::UnitSign,
        "action" => EnvironmentDomain::Action,
        "film" => EnvironmentDomain::Film,
        "residue_sign" => EnvironmentDomain::ResidueSign,
        "observation" => EnvironmentDomain::Observation,
        "barrier" => EnvironmentDomain::Barrier,
        _ => {
            return Err(PyValueError::new_err(
                "unknown domain: expected 'unit_sign', 'action', 'film', 'residue_sign', 'observation', or 'barrier'",
            ));
        }
    };
    let index = extract_u64(index, "index")?;
    if domain == EnvironmentDomain::Barrier && index >= (1u64 << 58) {
        return Err(PyValueError::new_err(
            "barrier split_seed index must be < 2^58 to preserve split/domain injectivity",
        ));
    }
    Ok(rust_split_seed(split, domain, index))
}

pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<WorkBudget>()?;
    module.add_class::<WorkUsage>()?;
    module.add_class::<OwnerCounters>()?;
    module.add_class::<BinaryVerdictGrader>()?;
    module.add_class::<ActionGapGrader>()?;
    module.add_class::<BarrierWidthGrader>()?;
    module.add_function(wrap_pyfunction!(split_seed, module)?)?;

    unit_sign_env::register(module)?;
    action_env::register(module)?;
    barrier_env::register(module)?;
    film_env::register(module)?;
    residue_sign_env::register(module)?;
    observation_env::register(module)?;
    Ok(())
}

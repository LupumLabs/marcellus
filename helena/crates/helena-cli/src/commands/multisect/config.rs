use std::collections::HashSet;
use std::num::{NonZeroU64, NonZeroUsize};
use std::path::{Path, PathBuf};

use helena::provenance::Fingerprint;
use helena::{Error, Result};
use serde::Deserialize;

use crate::commands::shared::{parse_config_bytes, resolve_config_relative};

pub(super) const MAX_CONFIG_BYTES: u64 = 1 << 20;
pub(super) const MAX_PLAN_BYTES: u64 = 1 << 20;
const MAX_AUDIO_FILES: usize = 32;
const MAX_CASES: usize = 64;
const MAX_CASE_ID_BYTES: usize = 64;
pub(super) const MAX_STEPS: u64 = 4_096;
pub(super) const MAX_WINDOWS: usize = 256;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct RawMultisectPlan {
    #[serde(rename = "schema_version")]
    _schema_version: u32,
    workload: RawWorkload,
    cases: Vec<RawCase>,
}

#[derive(Clone, Copy, Debug, Deserialize)]
struct RawSchemaHeader {
    schema_version: u32,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
enum RawWorkload {
    TrainVae {
        backend: BackendChoice,
        audio: Vec<RawAudio>,
        windows: usize,
        steps: u64,
        warmup_steps: u64,
    },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAudio {
    path: PathBuf,
    sha256: Fingerprint,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub(super) enum BackendChoice {
    Cpu,
    Wgpu,
}

impl BackendChoice {
    pub(super) const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawCase {
    id: String,
    experiment_config: PathBuf,
    vae_config: PathBuf,
}

#[derive(Clone, Debug)]
pub(super) struct MultisectPlan {
    workload: TrainVaeWorkload,
    cases: Vec<CasePlan>,
}

impl MultisectPlan {
    pub(super) fn parse(path: &Path, bytes: &[u8]) -> Result<Self> {
        let header: RawSchemaHeader =
            parse_config_bytes(path, bytes, "multisect plan schema header")?;
        if header.schema_version != 2 {
            return Err(Error::validation(format!(
                "multisect schema_version must be 2, got {}",
                header.schema_version
            )));
        }
        let raw: RawMultisectPlan = parse_config_bytes(path, bytes, "multisect plan")?;
        if raw.cases.is_empty() || raw.cases.len() > MAX_CASES {
            return Err(Error::validation(format!(
                "multisect cases must contain 1..={MAX_CASES} entries, got {}",
                raw.cases.len()
            )));
        }

        let workload = match raw.workload {
            RawWorkload::TrainVae {
                backend,
                audio,
                windows,
                steps,
                warmup_steps,
            } => TrainVaeWorkload::new(path, backend, audio, windows, steps, warmup_steps)?,
        };

        let mut ids = HashSet::with_capacity(raw.cases.len());
        let mut cases = Vec::with_capacity(raw.cases.len());
        for raw_case in raw.cases {
            let id = CaseId::new(raw_case.id)?;
            if !ids.insert(id.as_str().to_owned()) {
                return Err(Error::validation(format!(
                    "multisect case id {:?} is duplicated",
                    id.as_str()
                )));
            }
            cases.push(CasePlan {
                id,
                experiment_config: resolve_config_relative(path, &raw_case.experiment_config),
                vae_config: resolve_config_relative(path, &raw_case.vae_config),
            });
        }

        Ok(Self { workload, cases })
    }

    pub(super) fn workload(&self) -> &TrainVaeWorkload {
        &self.workload
    }

    pub(super) fn cases(&self) -> &[CasePlan] {
        &self.cases
    }
}

#[derive(Clone, Debug)]
pub(super) struct TrainVaeWorkload {
    backend: BackendChoice,
    audio: Vec<AudioPlan>,
    windows: NonZeroUsize,
    steps: NonZeroU64,
    warmup_steps: NonZeroU64,
}

impl TrainVaeWorkload {
    fn new(
        plan_path: &Path,
        backend: BackendChoice,
        audio: Vec<RawAudio>,
        windows: usize,
        steps: u64,
        warmup_steps: u64,
    ) -> Result<Self> {
        if audio.is_empty() || audio.len() > MAX_AUDIO_FILES {
            return Err(Error::validation(format!(
                "multisect train_vae audio must contain 1..={MAX_AUDIO_FILES} files, got {}",
                audio.len()
            )));
        }
        let audio = audio
            .into_iter()
            .map(|audio| {
                AudioPlan::new(
                    resolve_config_relative(plan_path, &audio.path),
                    audio.sha256,
                )
            })
            .collect::<Vec<_>>();
        if audio
            .iter()
            .map(|audio| &audio.path)
            .collect::<HashSet<_>>()
            .len()
            != audio.len()
        {
            return Err(Error::validation(
                "multisect train_vae audio paths must be unique",
            ));
        }
        let windows = NonZeroUsize::new(windows)
            .ok_or_else(|| Error::validation("multisect train_vae windows must be non-zero"))?;
        if windows.get() > MAX_WINDOWS {
            return Err(Error::validation(format!(
                "multisect train_vae windows must be <= {MAX_WINDOWS}, got {windows}"
            )));
        }
        let steps = NonZeroU64::new(steps)
            .ok_or_else(|| Error::validation("multisect train_vae steps must be non-zero"))?;
        if steps.get() > MAX_STEPS {
            return Err(Error::validation(format!(
                "multisect train_vae steps must be <= {MAX_STEPS}, got {steps}"
            )));
        }
        let warmup_steps = NonZeroU64::new(warmup_steps).ok_or_else(|| {
            Error::validation("multisect train_vae warmup_steps must be non-zero")
        })?;
        if warmup_steps >= steps {
            return Err(Error::validation(format!(
                "multisect train_vae warmup_steps {warmup_steps} must be less than steps {steps}"
            )));
        }
        Ok(Self {
            backend,
            audio,
            windows,
            steps,
            warmup_steps,
        })
    }

    pub(super) fn backend(&self) -> BackendChoice {
        self.backend
    }

    pub(super) fn audio(&self) -> &[AudioPlan] {
        &self.audio
    }

    pub(super) fn windows(&self) -> NonZeroUsize {
        self.windows
    }

    pub(super) fn steps(&self) -> NonZeroU64 {
        self.steps
    }

    pub(super) fn warmup_steps(&self) -> NonZeroU64 {
        self.warmup_steps
    }
}

#[derive(Clone, Debug)]
pub(super) struct AudioPlan {
    path: PathBuf,
    sha256: Fingerprint,
}

impl AudioPlan {
    pub(super) fn new(path: PathBuf, sha256: Fingerprint) -> Self {
        Self { path, sha256 }
    }

    pub(super) fn path(&self) -> &Path {
        &self.path
    }

    pub(super) fn sha256(&self) -> Fingerprint {
        self.sha256
    }
}

#[derive(Clone, Debug)]
pub(super) struct CasePlan {
    id: CaseId,
    experiment_config: PathBuf,
    vae_config: PathBuf,
}

impl CasePlan {
    pub(super) fn id(&self) -> &CaseId {
        &self.id
    }

    pub(super) fn experiment_config(&self) -> &Path {
        &self.experiment_config
    }

    pub(super) fn vae_config(&self) -> &Path {
        &self.vae_config
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct CaseId(String);

impl CaseId {
    fn new(value: String) -> Result<Self> {
        let valid_len = !value.is_empty() && value.len() <= MAX_CASE_ID_BYTES;
        let valid_chars = value
            .bytes()
            .all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_');
        if !valid_len || !valid_chars {
            return Err(Error::validation(format!(
                "multisect case id {value:?} must contain 1..={MAX_CASE_ID_BYTES} lowercase ASCII letters, digits, or underscores"
            )));
        }
        if matches!(value.as_str(), "completed" | "failed") {
            return Err(Error::validation(format!(
                "multisect case id {value:?} is reserved for a lifecycle marker"
            )));
        }
        Ok(Self(value))
    }

    pub(super) fn as_str(&self) -> &str {
        &self.0
    }
}

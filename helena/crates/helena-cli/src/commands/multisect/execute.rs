use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use helena::{Error, Result};
use serde::Deserialize;

use crate::commands::multisect::config::{BackendChoice, MAX_CONFIG_BYTES, MAX_STEPS};
use crate::reports::{AudioInputDigestReport, TrainVaeTimingReport};

const MAX_TRAIN_REPORT_BYTES: u64 = MAX_CONFIG_BYTES + MAX_STEPS * 8 * 1024;

pub(super) struct CaseRequest<'a> {
    pub(super) experiment_config: &'a Path,
    pub(super) vae_config: &'a Path,
    pub(super) audio: &'a [PathBuf],
    pub(super) backend: BackendChoice,
    pub(super) windows: usize,
    pub(super) timing_warmup_steps: u64,
    #[cfg(test)]
    pub(super) expected_config_hash: &'a str,
    #[cfg(test)]
    pub(super) expected_recipe_hash: &'a str,
    #[cfg(test)]
    pub(super) expected_input_audio: &'a [AudioInputDigestReport],
    pub(super) case_dir: &'a Path,
}

pub(super) trait CaseRunner {
    fn run(&self, request: CaseRequest<'_>) -> Result<Duration>;
}

pub(super) struct ProcessCaseRunner {
    binary: PathBuf,
}

impl ProcessCaseRunner {
    pub(super) fn current_executable() -> Result<Self> {
        Ok(Self {
            binary: std::env::current_exe()?,
        })
    }
}

impl CaseRunner for ProcessCaseRunner {
    fn run(&self, request: CaseRequest<'_>) -> Result<Duration> {
        let report_path = request.case_dir.join("train-report.json");
        let log_path = request.case_dir.join("train.log");
        let checkpoint_path = request.case_dir.join("checkpoint");
        let report = File::create(&report_path)?;
        let log = File::create(&log_path)?;

        let mut command = Command::new(&self.binary);
        command
            .arg("train-vae")
            .arg("--config")
            .arg(request.experiment_config)
            .arg("--vae-config")
            .arg(request.vae_config);
        for audio in request.audio {
            command.arg("--audio").arg(audio);
        }
        command
            .arg("--out")
            .arg(&checkpoint_path)
            .arg("--max-windows")
            .arg(request.windows.to_string())
            .arg("--backend")
            .arg(request.backend.as_str())
            .arg("--timing-warmup-steps")
            .arg(request.timing_warmup_steps.to_string());
        constrain_child_environment(&mut command);
        command
            .stdin(Stdio::null())
            .stdout(Stdio::from(report))
            .stderr(Stdio::from(log));

        let started = Instant::now();
        let status = command.status()?;
        let elapsed = started.elapsed();
        if !status.success() {
            return Err(Error::validation(format!(
                "multisect train_vae case failed with {status}; inspect {}",
                log_path.display()
            )));
        }
        Ok(elapsed)
    }
}

pub(super) fn constrain_child_environment(command: &mut Command) {
    command
        .env("HELENA_TRAIN_PROGRESS", "1")
        .env_remove("HELENA_TRAIN_PROGRESS_EVERY")
        .env_remove("HELENA_VAE_COMPONENTS")
        .env_remove("HELENA_VAE_POSTERIOR_STATS")
        .env_remove("HELENA_VAE_GRADIENT_NORM");
}

#[derive(Debug, Deserialize)]
pub(super) struct TrainVaeOutcome {
    pub(super) backend: String,
    pub(super) audio_files: usize,
    pub(super) steps: u64,
    pub(super) max_steps: u64,
    pub(super) windows: usize,
    pub(super) max_windows: Option<usize>,
    pub(super) sample_rate: u32,
    pub(super) channels: usize,
    pub(super) input_audio: Vec<AudioInputDigestReport>,
    pub(super) timing: Option<TrainVaeTimingReport>,
    pub(super) config_hash: String,
    pub(super) recipe_hash: String,
    pub(super) final_loss: f64,
}

pub(super) struct ValidatedTrainVaeOutcome {
    pub(super) channels: usize,
    pub(super) input_audio: Vec<AudioInputDigestReport>,
    pub(super) recipe_hash: String,
    pub(super) final_loss: f64,
    pub(super) timing: TrainVaeTimingReport,
}

impl TrainVaeOutcome {
    pub(super) fn load(path: &Path) -> Result<Self> {
        let bytes = helena_io::read_bounded(path, MAX_TRAIN_REPORT_BYTES).map_err(io_error)?;
        Ok(serde_json::from_slice(&bytes)?)
    }
}

pub(super) fn write_bytes_atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    helena_io::write_atomic(path, |file| file.write_all(bytes)).map_err(io_error)
}

pub(super) fn write_marker(path: &Path, value: &str) -> Result<()> {
    write_bytes_atomic(path, value.as_bytes())
}

pub(super) fn create_fresh_dir(path: &Path, label: &str) -> Result<()> {
    fs::create_dir(path).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "refusing to overwrite existing {label}: {}",
                path.display()
            ))
        } else {
            Error::Io(error)
        }
    })
}

fn io_error(error: helena_io::IoError) -> Error {
    match error {
        helena_io::IoError::Io(error) => Error::Io(error),
        helena_io::IoError::Json(error) => Error::Json(error),
        other => Error::validation(other),
    }
}

use std::fs::OpenOptions;
use std::io::{Read, Write};
use std::num::NonZeroU64;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};

use helena::provenance::sha256_hex;
use helena::{Error, Result};
use sha2::{Digest, Sha256};

use crate::commands::MultisectArgs;
use crate::commands::multisect::config::{
    AudioPlan, MAX_CONFIG_BYTES, MAX_PLAN_BYTES, MultisectPlan,
};
use crate::commands::multisect::execute::{
    CaseRequest, CaseRunner, ProcessCaseRunner, TrainVaeOutcome, ValidatedTrainVaeOutcome,
    create_fresh_dir, write_bytes_atomic, write_marker,
};
use crate::commands::multisect::report::{case_report, workload_report};
use crate::commands::shared::{parse_config_bytes, path_string, write_json, write_json_artifact};
use crate::commands::train_vae::{
    load_vae_run_config_bytes, train_vae_batch_config, vae_recipe_hash_from_reports,
};
use crate::commands::vae_audio_inputs::select_direct_audio_digest_reports;
use crate::reports::{AudioInputDigestReport, MultisectCaseReport, MultisectReport};

mod config;
mod execute;
mod report;

const SUMMARY_FILE: &str = "summary.json";
const COMPLETED_FILE: &str = "completed";
const FAILED_FILE: &str = "failed";
const MAX_AUDIO_FILE_BYTES: u64 = 2 << 30;
const MAX_AUDIO_TOTAL_BYTES: u64 = 8 << 30;

pub(super) fn multisect(args: MultisectArgs, stdout: &mut impl Write) -> Result<()> {
    let runner = ProcessCaseRunner::current_executable()?;
    multisect_with_runner(args, stdout, &runner)
}

fn multisect_with_runner(
    args: MultisectArgs,
    stdout: &mut impl Write,
    runner: &impl CaseRunner,
) -> Result<()> {
    let prepared = PreparedPlan::load(&args.plan)?;
    create_fresh_dir(&args.out, "multisect output directory")?;

    let result = execute_prepared(&args, &prepared, runner).and_then(|report| {
        write_json_artifact(&args.out.join(SUMMARY_FILE), &report)?;
        write_marker(&args.out.join(COMPLETED_FILE), "completed\n")?;
        Ok(report)
    });
    match result {
        Ok(report) => write_json(stdout, &report),
        Err(error) => {
            let marker = format!("{error}\n");
            let _ = write_marker(&args.out.join(FAILED_FILE), &marker);
            Err(error)
        }
    }
}

fn execute_prepared(
    args: &MultisectArgs,
    prepared: &PreparedPlan,
    runner: &impl CaseRunner,
) -> Result<MultisectReport> {
    let workload = prepared.plan.workload();
    let mut reports = Vec::with_capacity(prepared.cases.len());
    let mut case_workload: Option<CaseWorkloadIdentity> = None;
    for case in &prepared.cases {
        let case_dir = args.out.join(&case.id);
        create_fresh_dir(&case_dir, "multisect case directory")?;
        let experiment_config = case_dir.join(
            case.experiment_config
                .materialized_name("experiment-config"),
        );
        let vae_config = case_dir.join(case.vae_config.materialized_name("vae-config"));
        write_bytes_atomic(&experiment_config, &case.experiment_config.bytes)?;
        write_bytes_atomic(&vae_config, &case.vae_config.bytes)?;

        eprintln!("multisect: starting case {}", case.id);

        let process_wall = runner.run(CaseRequest {
            experiment_config: &experiment_config,
            vae_config: &vae_config,
            audio: prepared.audio_snapshot.paths(),
            backend: workload.backend(),
            windows: workload.windows().get(),
            timing_warmup_steps: workload.warmup_steps().get(),
            #[cfg(test)]
            expected_config_hash: &case.expected_config_hash,
            #[cfg(test)]
            expected_recipe_hash: &case.expected_recipe_hash,
            #[cfg(test)]
            expected_input_audio: &prepared.selected_audio,
            case_dir: &case_dir,
        })?;
        eprintln!("multisect: completed case {}", case.id);
        let outcome = TrainVaeOutcome::load(&case_dir.join("train-report.json"))?;
        let outcome = validate_outcome(outcome, prepared, case)?;
        let identity = CaseWorkloadIdentity::from(&outcome);
        if let Some(expected) = &case_workload {
            if &identity != expected {
                return Err(Error::validation(format!(
                    "multisect case {:?} data identity differs from the first case",
                    case.id
                )));
            }
        } else {
            case_workload = Some(identity);
        }
        reports.push(case_report(case, outcome, process_wall));
    }
    add_relative_speedups(&mut reports)?;
    let case_workload = case_workload
        .ok_or_else(|| Error::validation("multisect execution requires at least one case"))?;

    Ok(MultisectReport {
        schema_version: 1,
        plan: path_string(&args.plan),
        plan_hash: prepared.plan_hash.clone(),
        workload: workload_report(
            workload,
            prepared.data_shape,
            prepared.audio_snapshot.sources(),
            case_workload,
        ),
        cases: reports,
    })
}

fn validate_outcome(
    outcome: TrainVaeOutcome,
    prepared: &PreparedPlan,
    case: &PreparedCase,
) -> Result<ValidatedTrainVaeOutcome> {
    let workload = prepared.plan.workload();
    if outcome.backend != workload.backend().as_str() {
        return Err(Error::validation(format!(
            "multisect case backend {:?} does not match planned backend {:?}",
            outcome.backend,
            workload.backend().as_str()
        )));
    }
    if outcome.steps != workload.steps().get()
        || outcome.max_steps != workload.steps().get()
        || outcome.windows != workload.windows().get()
        || outcome.max_windows != Some(workload.windows().get())
    {
        return Err(Error::validation(format!(
            "multisect case denominator steps/max_steps/windows/max_windows {}/{}/{}/{:?} does not match planned {}/{}/{}/{}",
            outcome.steps,
            outcome.max_steps,
            outcome.windows,
            outcome.max_windows,
            workload.steps(),
            workload.steps(),
            workload.windows(),
            workload.windows()
        )));
    }
    if outcome.sample_rate != prepared.data_shape.sample_rate {
        return Err(Error::validation(format!(
            "multisect case sample_rate {} does not match planned {}",
            outcome.sample_rate, prepared.data_shape.sample_rate
        )));
    }
    if outcome.channels == 0 {
        return Err(Error::validation(
            "multisect case channels must be non-zero",
        ));
    }
    if outcome.audio_files != outcome.input_audio.len() || outcome.input_audio.is_empty() {
        return Err(Error::validation(
            "multisect case input_audio must match its non-zero audio_files count",
        ));
    }
    if outcome.input_audio != prepared.selected_audio {
        return Err(Error::validation(
            "multisect case selected input audio does not match the planned capped selection",
        ));
    }
    let input_audio = prepared
        .audio_snapshot
        .normalize_selected(&outcome.input_audio)?;
    let timing = outcome
        .timing
        .ok_or_else(|| Error::validation("multisect case report is missing step timing"))?;
    let steady_steps = workload.steps().get() - workload.warmup_steps().get();
    if timing.warmup_steps != workload.warmup_steps().get()
        || timing.steady_steps != steady_steps
        || !timing.cold_step_seconds.is_finite()
        || timing.cold_step_seconds < 0.0
        || !timing.warmup_seconds.is_finite()
        || timing.warmup_seconds < 0.0
        || !timing.steady_seconds.is_finite()
        || timing.steady_seconds <= 0.0
        || !timing.steady_seconds_per_step.is_finite()
        || timing.steady_seconds_per_step <= 0.0
        || !timing.training_seconds.is_finite()
        || timing.training_seconds <= 0.0
    {
        return Err(Error::validation(
            "multisect case step timing does not match the planned warmup",
        ));
    }
    let expected_steady = timing.steady_seconds / timing.steady_steps as f64;
    let expected_training = timing.warmup_seconds + timing.steady_seconds;
    if !approximately_equal(timing.steady_seconds_per_step, expected_steady)
        || !approximately_equal(timing.training_seconds, expected_training)
    {
        return Err(Error::validation(
            "multisect case step timing summary is internally inconsistent",
        ));
    }
    if !outcome.final_loss.is_finite() {
        return Err(Error::validation(
            "multisect case final_loss must be finite",
        ));
    }
    if outcome.config_hash != case.expected_config_hash {
        return Err(Error::validation(format!(
            "multisect case {:?} config_hash does not match its prepared experiment config",
            case.id
        )));
    }
    if outcome.recipe_hash != case.expected_recipe_hash {
        return Err(Error::validation(format!(
            "multisect case {:?} recipe_hash does not match its prepared training recipe",
            case.id
        )));
    }
    Ok(ValidatedTrainVaeOutcome {
        channels: outcome.channels,
        input_audio,
        recipe_hash: outcome.recipe_hash,
        final_loss: outcome.final_loss,
        timing,
    })
}

fn approximately_equal(left: f64, right: f64) -> bool {
    (left - right).abs() <= f64::EPSILON * left.abs().max(right.abs()).max(1.0) * 4.0
}

fn add_relative_speedups(reports: &mut [MultisectCaseReport]) -> Result<()> {
    let reference = reports
        .first()
        .ok_or_else(|| Error::validation("multisect report requires at least one case"))?
        .steady_seconds_per_step;
    for report in reports {
        let speedup = reference / report.steady_seconds_per_step;
        if !speedup.is_finite() || speedup <= 0.0 {
            return Err(Error::validation(
                "multisect relative speedup must be finite and positive",
            ));
        }
        report.steady_speedup_vs_first_case = speedup;
    }
    Ok(())
}

fn snapshot_audio(audio: &[AudioPlan]) -> Result<AudioSnapshot> {
    let directory = tempfile::tempdir()?;
    let mut total_bytes = 0u64;
    let mut sources = Vec::with_capacity(audio.len());
    let mut staged = Vec::with_capacity(audio.len());
    let mut paths = Vec::with_capacity(audio.len());
    for (index, audio) in audio.iter().enumerate() {
        let source_path = audio.path();
        let mut staged_path = directory.path().join(format!("audio-{index:03}"));
        if let Some(extension) = source_path.extension() {
            staged_path.set_extension(extension);
        }
        let digest = copy_audio_snapshot(source_path, &staged_path, &mut total_bytes)?;
        if digest != audio.sha256().to_string() {
            return Err(Error::validation(format!(
                "multisect audio input {} does not match its pinned SHA-256",
                source_path.display()
            )));
        }
        sources.push(AudioInputDigestReport {
            path: path_string(source_path),
            sha256: digest.clone(),
        });
        staged.push(AudioInputDigestReport {
            path: path_string(&staged_path),
            sha256: digest,
        });
        paths.push(staged_path);
    }
    Ok(AudioSnapshot {
        _directory: directory,
        sources,
        staged,
        paths,
    })
}

fn copy_audio_snapshot(path: &Path, destination: &Path, total_bytes: &mut u64) -> Result<String> {
    let mut source_options = OpenOptions::new();
    source_options.read(true);
    #[cfg(unix)]
    source_options.custom_flags(libc::O_NONBLOCK);
    let mut source = source_options.open(path)?;
    let metadata = source.metadata()?;
    if !metadata.is_file() {
        return Err(Error::validation(format!(
            "multisect audio input is not a regular file: {}",
            path.display()
        )));
    }
    if metadata.len() > MAX_AUDIO_FILE_BYTES {
        return Err(Error::validation(format!(
            "multisect audio input {} exceeds the {} byte per-file limit",
            path.display(),
            MAX_AUDIO_FILE_BYTES
        )));
    }
    let mut staged = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(destination)?;
    let mut hasher = Sha256::new();
    let mut buffer = [0u8; 64 * 1024];
    let mut file_bytes = 0u64;
    loop {
        let read = source.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        file_bytes = file_bytes
            .checked_add(read as u64)
            .ok_or_else(|| Error::validation("multisect audio input size overflowed"))?;
        if file_bytes > MAX_AUDIO_FILE_BYTES {
            return Err(Error::validation(format!(
                "multisect audio input {} exceeds the {} byte per-file limit",
                path.display(),
                MAX_AUDIO_FILE_BYTES
            )));
        }
        let next_total = total_bytes
            .checked_add(read as u64)
            .ok_or_else(|| Error::validation("multisect audio input size total overflowed"))?;
        if next_total > MAX_AUDIO_TOTAL_BYTES {
            return Err(Error::validation(format!(
                "multisect audio inputs exceed the {MAX_AUDIO_TOTAL_BYTES} byte total limit"
            )));
        }
        *total_bytes = next_total;
        staged.write_all(&buffer[..read])?;
        hasher.update(&buffer[..read]);
    }
    staged.sync_all()?;
    let mut permissions = staged.metadata()?.permissions();
    permissions.set_readonly(true);
    staged.set_permissions(permissions)?;
    Ok(format!("sha256:{:x}", hasher.finalize()))
}

struct AudioSnapshot {
    _directory: tempfile::TempDir,
    sources: Vec<AudioInputDigestReport>,
    staged: Vec<AudioInputDigestReport>,
    paths: Vec<PathBuf>,
}

impl AudioSnapshot {
    fn sources(&self) -> &[AudioInputDigestReport] {
        &self.sources
    }

    fn paths(&self) -> &[PathBuf] {
        &self.paths
    }

    fn normalize_selected(
        &self,
        selected: &[AudioInputDigestReport],
    ) -> Result<Vec<AudioInputDigestReport>> {
        let mut entries = self.staged.iter().zip(&self.sources);
        let mut normalized = Vec::with_capacity(selected.len());
        for selected in selected {
            let source = entries
                .by_ref()
                .find_map(|(staged, source)| (staged == selected).then_some(source))
                .ok_or_else(|| {
                    Error::validation(
                        "multisect case input audio does not match the staged audio snapshot",
                    )
                })?;
            normalized.push(source.clone());
        }
        Ok(normalized)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct DataShape {
    sample_rate: u32,
    window_frames: u64,
    overlap_frames: u64,
}

impl DataShape {
    fn from_experiment(experiment: &helena::ExperimentSpec) -> Self {
        let segmentation = experiment.target_audio().segmentation();
        Self {
            sample_rate: experiment.sample_rate().get(),
            window_frames: segmentation.window_frames().get(),
            overlap_frames: segmentation.overlap_frames(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CaseWorkloadIdentity {
    channels: usize,
    input_audio: Vec<AudioInputDigestReport>,
}

impl From<&ValidatedTrainVaeOutcome> for CaseWorkloadIdentity {
    fn from(outcome: &ValidatedTrainVaeOutcome) -> Self {
        Self {
            channels: outcome.channels,
            input_audio: outcome.input_audio.clone(),
        }
    }
}

fn validate_data_shape(
    expected: Option<DataShape>,
    actual: DataShape,
    case_id: &str,
) -> Result<DataShape> {
    if expected.is_some_and(|expected| expected != actual) {
        return Err(Error::validation(format!(
            "multisect case {case_id:?} sample rate or segmentation differs from the first case"
        )));
    }
    Ok(actual)
}

fn require_data_shape(shape: Option<DataShape>) -> Result<DataShape> {
    shape.ok_or_else(|| Error::validation("multisect plan requires at least one case"))
}

fn validate_batch_size(experiment: &helena::ExperimentSpec, case_id: &str) -> Result<()> {
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::validation(format!(
            "multisect case {case_id:?} training.batch_size must be 1"
        )));
    }
    Ok(())
}

fn validate_steps(
    experiment: &helena::ExperimentSpec,
    expected: NonZeroU64,
    case_id: &str,
) -> Result<()> {
    if experiment.training().max_steps() != expected {
        return Err(Error::validation(format!(
            "multisect case {case_id:?} training.max_steps {} does not match planned steps {expected}",
            experiment.training().max_steps()
        )));
    }
    Ok(())
}

fn prepare_cases(
    plan: &MultisectPlan,
    audio_snapshot: &AudioSnapshot,
) -> Result<(Vec<PreparedCase>, DataShape, Vec<AudioInputDigestReport>)> {
    let mut cases = Vec::with_capacity(plan.cases().len());
    let mut data_shape = None;
    let mut selected_audio = None;
    for case in plan.cases() {
        let experiment_config = PreparedInput::load(case.experiment_config())?;
        let experiment: helena::RawExperimentConfig = parse_config_bytes(
            &experiment_config.source,
            &experiment_config.bytes,
            "multisect experiment config",
        )?;
        let experiment = experiment.resolve()?;
        validate_steps(&experiment, plan.workload().steps(), case.id().as_str())?;
        validate_batch_size(&experiment, case.id().as_str())?;
        data_shape = Some(validate_data_shape(
            data_shape,
            DataShape::from_experiment(&experiment),
            case.id().as_str(),
        )?);
        let vae_config = PreparedInput::load(case.vae_config())?;
        let vae_run = load_vae_run_config_bytes(&vae_config.source, &vae_config.bytes)?;
        vae_run.validate_against(&experiment)?;
        let selected_audio = match &selected_audio {
            Some(selected) => selected,
            None => {
                let batch_config = train_vae_batch_config(&experiment, &vae_run)?;
                let selection = select_direct_audio_digest_reports(
                    audio_snapshot.paths(),
                    &batch_config,
                    plan.workload().windows(),
                )?;
                if selection.digests.is_empty() {
                    return Err(Error::validation(
                        "multisect audio inputs produce no complete training windows",
                    ));
                }
                if selection.windows != plan.workload().windows().get() {
                    return Err(Error::validation(format!(
                        "multisect requested {} windows but the selected audio provides only {}",
                        plan.workload().windows(),
                        selection.windows
                    )));
                }
                selected_audio.insert(selection.digests)
            }
        };
        let expected_config_hash = experiment.config_fingerprint()?.to_string();
        let expected_recipe_hash = vae_recipe_hash_from_reports(
            &experiment,
            &vae_run,
            selected_audio,
            Some(plan.workload().windows()),
        )?
        .to_string();
        cases.push(PreparedCase {
            id: case.id().as_str().to_owned(),
            experiment_config,
            vae_config,
            expected_config_hash,
            expected_recipe_hash,
        });
    }
    let selected_audio = selected_audio
        .ok_or_else(|| Error::validation("multisect plan requires at least one case"))?;
    Ok((cases, require_data_shape(data_shape)?, selected_audio))
}

fn read_bounded(path: &Path, max_bytes: u64) -> Result<Vec<u8>> {
    helena_io::read_bounded(path, max_bytes).map_err(|error| match error {
        helena_io::IoError::Io(error) => Error::Io(error),
        helena_io::IoError::Json(error) => Error::Json(error),
        other => Error::validation(other),
    })
}

struct PreparedPlan {
    plan: MultisectPlan,
    plan_hash: String,
    cases: Vec<PreparedCase>,
    data_shape: DataShape,
    audio_snapshot: AudioSnapshot,
    selected_audio: Vec<AudioInputDigestReport>,
}

impl PreparedPlan {
    fn load(path: &Path) -> Result<Self> {
        let bytes = read_bounded(path, MAX_PLAN_BYTES)?;
        let plan = MultisectPlan::parse(path, &bytes)?;
        let audio_snapshot = snapshot_audio(plan.workload().audio())?;
        let (cases, data_shape, selected_audio) = prepare_cases(&plan, &audio_snapshot)?;
        Ok(Self {
            plan,
            plan_hash: sha256_hex(&bytes),
            cases,
            data_shape,
            audio_snapshot,
            selected_audio,
        })
    }
}

struct PreparedCase {
    id: String,
    experiment_config: PreparedInput,
    vae_config: PreparedInput,
    expected_config_hash: String,
    expected_recipe_hash: String,
}

struct PreparedInput {
    source: PathBuf,
    extension: &'static str,
    hash: String,
    bytes: Vec<u8>,
}

impl PreparedInput {
    fn load(path: &Path) -> Result<Self> {
        let extension = match path.extension().and_then(|extension| extension.to_str()) {
            Some("toml") => "toml",
            Some("json") => "json",
            other => {
                return Err(Error::validation(format!(
                    "multisect case config {} must use .toml or .json, got extension {other:?}",
                    path.display()
                )));
            }
        };
        let bytes = read_bounded(path, MAX_CONFIG_BYTES)?;
        Ok(Self {
            source: path.to_owned(),
            extension,
            hash: sha256_hex(&bytes),
            bytes,
        })
    }

    fn materialized_name(&self, stem: &str) -> String {
        format!("{stem}.{}", self.extension)
    }
}

#[cfg(test)]
mod tests;

use std::cell::RefCell;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use super::*;
use crate::commands::multisect::config::MAX_WINDOWS;
use crate::commands::multisect::execute::{CaseRequest, constrain_child_environment};

struct FakeRunner {
    seen: RefCell<Vec<String>>,
    fail_case: Option<String>,
    reported_steps: u64,
    reported_audio_hash: Option<String>,
}

impl FakeRunner {
    fn successful() -> Self {
        Self {
            seen: RefCell::new(Vec::new()),
            fail_case: None,
            reported_steps: 3,
            reported_audio_hash: None,
        }
    }
}

impl CaseRunner for FakeRunner {
    fn run(&self, request: CaseRequest<'_>) -> Result<Duration> {
        let id = request
            .case_dir
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        self.seen.borrow_mut().push(id.clone());
        if self.fail_case.as_deref() == Some(&id) {
            return Err(Error::validation("intentional case failure"));
        }
        assert!(
            fs::read_to_string(request.experiment_config)
                .unwrap()
                .starts_with("project = \"helena\"")
        );
        assert!(
            fs::read_to_string(request.vae_config)
                .unwrap()
                .starts_with("beta = 0.0")
        );
        let mut input_audio = request.expected_input_audio.to_vec();
        if let Some(audio_hash) = &self.reported_audio_hash {
            input_audio[0].sha256.clone_from(audio_hash);
        }
        let report = serde_json::json!({
            "backend": request.backend.as_str(),
            "audio_files": input_audio.len(),
            "steps": self.reported_steps,
            "max_steps": 3,
            "windows": request.windows,
            "max_windows": request.windows,
            "sample_rate": 8,
            "channels": 1,
            "input_audio": input_audio,
            "timing": {
                "warmup_steps": request.timing_warmup_steps,
                "steady_steps": 2,
                "cold_step_seconds": 0.012,
                "warmup_seconds": 0.012,
                "steady_seconds": 0.04,
                "steady_seconds_per_step": 0.02,
                "training_seconds": 0.052,
            },
            "config_hash": request.expected_config_hash,
            "recipe_hash": request.expected_recipe_hash,
            "final_loss": 1.0,
        });
        fs::write(
            request.case_dir.join("train-report.json"),
            serde_json::to_vec(&report).unwrap(),
        )
        .unwrap();
        fs::write(
            request.case_dir.join("train.log"),
            "train-vae: step 1/3 x, elapsed 1.0s\n\
             train-vae: step 2/3 x, elapsed 1.5s\n\
             train-vae: step 3/3 x, elapsed 2.0s\n",
        )
        .unwrap();
        Ok(Duration::from_secs(2))
    }
}

enum SourceMutation {
    Replace(Vec<u8>),
    Append(Vec<u8>),
}

struct MutatingRunner {
    source: PathBuf,
    mutation: SourceMutation,
    inner: FakeRunner,
}

impl CaseRunner for MutatingRunner {
    fn run(&self, request: CaseRequest<'_>) -> Result<Duration> {
        assert_ne!(request.audio[0], self.source);
        match &self.mutation {
            SourceMutation::Replace(bytes) => fs::write(&self.source, bytes).unwrap(),
            SourceMutation::Append(bytes) => {
                std::fs::OpenOptions::new()
                    .append(true)
                    .open(&self.source)
                    .unwrap()
                    .write_all(bytes)
                    .unwrap();
            }
        }
        self.inner.run(request)
    }
}

struct MismatchedIdentityRunner {
    field: &'static str,
    inner: FakeRunner,
}

impl CaseRunner for MismatchedIdentityRunner {
    fn run(&self, request: CaseRequest<'_>) -> Result<Duration> {
        let case_dir = request.case_dir.to_owned();
        let elapsed = self.inner.run(request)?;
        let path = case_dir.join("train-report.json");
        let mut report: serde_json::Value = serde_json::from_slice(&fs::read(&path)?).unwrap();
        report[self.field] = serde_json::Value::String(helena::provenance::sha256_hex(b"wrong"));
        fs::write(path, serde_json::to_vec(&report).unwrap())?;
        Ok(elapsed)
    }
}

fn fixture(case_ids: &[&str]) -> (tempfile::TempDir, MultisectArgs) {
    let dir = tempfile::tempdir().unwrap();
    write_wav(&dir.path().join("audio.wav"), 8);
    let audio_sha256 =
        helena::provenance::sha256_hex(&fs::read(dir.path().join("audio.wav")).unwrap());
    fs::write(
        dir.path().join("experiment.toml"),
        r#"project = "helena"
experiment_name = "multisect-fixture"
sample_rate = 8
clip_duration_seconds = 0.5

[source_data]
type = "tabular"
path = "manifest.json"
alignment = "paired"

[target_audio]
path = "audio"

[target_audio.segmentation]
window_seconds = 0.5
overlap_seconds = 0.0

[data_encoder]
type = "vector"
latent_dim = 2

[audio_codec]
type = "pcm"
latent_type = "continuous"
frame_size = 2
channels = 1

[conditional_generator]
type = "mlp"

[training]
batch_size = 1
learning_rate = 0.001
max_steps = 3
seed = 0

[generation]
temperature = 1.0
guidance_scale = 1.0
num_candidates = 1
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("vae.toml"),
        r#"beta = 0.0

[[reconstruction_resolutions]]
window = 2
hop = 1

[vae.encoder]
latent_dim = 2
in_channels = 1
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.encoder.stages]]
out_channels = 4
ratio = 2

[vae.decoder]
latent_dim = 2
bands = 4
base_channels = 4
dilations = [1]
kernel_size = 3
bias = true

[[vae.decoder.stages]]
out_channels = 4
ratio = 1

[vae.synth]
sample_rate = 8
channels = 1
bands = 4
filter_taps = 3
hop = 2
noise_len = 16
low_hz = 0.5
seed = 1
"#,
    )
    .unwrap();
    let cases = case_ids
        .iter()
        .map(|id| {
            format!(
                "[[cases]]\nid = {id:?}\nexperiment_config = \"experiment.toml\"\nvae_config = \"vae.toml\"\n"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(
        dir.path().join("plan.toml"),
        format!(
            "schema_version = 2\n\n[workload]\ntype = \"train_vae\"\nbackend = \"cpu\"\naudio = [{{ path = \"audio.wav\", sha256 = {audio_sha256:?} }}]\nwindows = 2\nsteps = 3\nwarmup_steps = 1\n\n{cases}"
        ),
    )
    .unwrap();
    let args = MultisectArgs {
        plan: dir.path().join("plan.toml"),
        out: dir.path().join("out"),
    };
    (dir, args)
}

fn write_wav(path: &Path, frames: usize) {
    let mut writer = hound::WavWriter::create(
        path,
        hound::WavSpec {
            channels: 1,
            sample_rate: 8,
            bits_per_sample: 16,
            sample_format: hound::SampleFormat::Int,
        },
    )
    .unwrap();
    for _ in 0..frames {
        writer.write_sample::<i16>(0).unwrap();
    }
    writer.finalize().unwrap();
}

#[test]
fn executes_cases_in_order_and_publishes_after_validation() {
    let (dir, args) = fixture(&["reference", "without_loss"]);
    let output_dir = args.out.clone();
    let runner = FakeRunner::successful();
    let mut stdout = Vec::new();

    multisect_with_runner(args, &mut stdout, &runner).unwrap();

    assert_eq!(runner.seen.into_inner(), ["reference", "without_loss"]);
    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["cases"].as_array().unwrap().len(), 2);
    assert_eq!(report["cases"][0]["steady_speedup_vs_first_case"], 1.0);
    assert!(report["plan_hash"].as_str().unwrap().starts_with("sha256:"));
    let out = report["plan"].as_str().unwrap();
    assert!(out.ends_with("plan.toml"));
    assert_eq!(
        fs::read(dir.path().join("experiment.toml")).unwrap(),
        fs::read(output_dir.join("reference/experiment-config.toml")).unwrap()
    );
}

#[test]
fn repeated_plan_content_has_stable_recipe_identity() {
    let (_first_dir, first_args) = fixture(&["reference"]);
    let (_second_dir, second_args) = fixture(&["reference"]);
    let mut first_stdout = Vec::new();
    let mut second_stdout = Vec::new();

    multisect_with_runner(first_args, &mut first_stdout, &FakeRunner::successful()).unwrap();
    multisect_with_runner(second_args, &mut second_stdout, &FakeRunner::successful()).unwrap();

    let first: serde_json::Value = serde_json::from_slice(&first_stdout).unwrap();
    let second: serde_json::Value = serde_json::from_slice(&second_stdout).unwrap();
    assert_eq!(
        first["cases"][0]["recipe_hash"],
        second["cases"][0]["recipe_hash"]
    );
}

#[test]
fn failed_case_leaves_failure_marker_without_summary() {
    let (_dir, args) = fixture(&["reference", "broken", "unreached"]);
    let out = args.out.clone();
    let runner = FakeRunner {
        seen: RefCell::new(Vec::new()),
        fail_case: Some("broken".to_owned()),
        reported_steps: 3,
        reported_audio_hash: None,
    };

    let error = multisect_with_runner(args, &mut Vec::new(), &runner).unwrap_err();

    assert!(error.to_string().contains("intentional case failure"));
    assert_eq!(runner.seen.into_inner(), ["reference", "broken"]);
    assert!(out.join(FAILED_FILE).is_file());
    assert!(!out.join(SUMMARY_FILE).exists());
    assert!(!out.join(COMPLETED_FILE).exists());
}

#[test]
fn rejects_duplicate_or_unsafe_case_ids_before_claiming_output() {
    for ids in [
        &["same", "same"][..],
        &["../escape"][..],
        &["Upper"][..],
        &["completed"][..],
        &["failed"][..],
    ] {
        let (_dir, args) = fixture(ids);
        let out = args.out.clone();
        let error =
            multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();
        assert!(error.to_string().contains("case id"));
        assert!(!out.exists());
    }
}

#[test]
fn capped_selection_hashes_only_contributing_audio() {
    let (dir, args) = fixture(&["reference"]);
    write_wav(&dir.path().join("other.wav"), 8);
    let other_sha256 =
        helena::provenance::sha256_hex(&fs::read(dir.path().join("other.wav")).unwrap());
    let plan_path = dir.path().join("plan.toml");
    let plan = fs::read_to_string(&plan_path)
        .unwrap()
        .replace(
            "]\nwindows = 2",
            &format!(", {{ path = \"other.wav\", sha256 = {other_sha256:?} }}]\nwindows = 2"),
        )
        .replace("windows = 2", "windows = 1");
    fs::write(&plan_path, plan).unwrap();
    let mut stdout = Vec::new();

    multisect_with_runner(args, &mut stdout, &FakeRunner::successful()).unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(
        report["workload"]["audio_candidates"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        report["workload"]["input_audio"].as_array().unwrap().len(),
        1
    );
    assert!(
        report["workload"]["input_audio"][0]["path"]
            .as_str()
            .unwrap()
            .ends_with("audio.wav")
    );
}

#[test]
fn capped_selection_skips_zero_window_audio() {
    let (dir, args) = fixture(&["reference"]);
    write_wav(&dir.path().join("audio.wav"), 2);
    write_wav(&dir.path().join("other.wav"), 8);
    let audio_sha256 =
        helena::provenance::sha256_hex(&fs::read(dir.path().join("audio.wav")).unwrap());
    let other_sha256 =
        helena::provenance::sha256_hex(&fs::read(dir.path().join("other.wav")).unwrap());
    let plan_path = dir.path().join("plan.toml");
    let plan = fs::read_to_string(&plan_path).unwrap();
    let audio_line = plan
        .lines()
        .find(|line| line.starts_with("audio = "))
        .unwrap()
        .to_owned();
    let plan = plan
        .replace(
            &audio_line,
            &format!("audio = [{{ path = \"audio.wav\", sha256 = {audio_sha256:?} }}, {{ path = \"other.wav\", sha256 = {other_sha256:?} }}]"),
        )
        .replace("windows = 2", "windows = 1");
    fs::write(&plan_path, plan).unwrap();
    let mut stdout = Vec::new();

    multisect_with_runner(args, &mut stdout, &FakeRunner::successful()).unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert!(
        report["workload"]["input_audio"][0]["path"]
            .as_str()
            .unwrap()
            .ends_with("other.wav")
    );
}

#[test]
fn rejects_audio_content_that_does_not_match_plan_before_claiming_output() {
    let (dir, args) = fixture(&["reference"]);
    fs::write(dir.path().join("audio.wav"), b"replacement").unwrap();

    let error =
        multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

    assert!(error.to_string().contains("pinned SHA-256"));
    assert!(!dir.path().join("out").exists());
}

#[test]
fn rejects_unpinned_schema_v1_plan_before_claiming_output() {
    let (dir, args) = fixture(&["reference"]);
    let plan_path = dir.path().join("plan.toml");
    let plan = fs::read_to_string(&plan_path)
        .unwrap()
        .replace("schema_version = 2", "schema_version = 1");
    let audio_line = plan
        .lines()
        .find(|line| line.starts_with("audio = "))
        .unwrap()
        .to_owned();
    let plan = plan.replace(&audio_line, "audio = [\"audio.wav\"]");
    fs::write(&plan_path, plan).unwrap();

    let error =
        multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

    assert!(error.to_string().contains("schema_version must be 2"));
    assert!(!dir.path().join("out").exists());
}

#[test]
fn refuses_existing_output_without_running_a_case() {
    let (_dir, args) = fixture(&["reference"]);
    fs::create_dir(&args.out).unwrap();
    let runner = FakeRunner::successful();

    let error = multisect_with_runner(args, &mut Vec::new(), &runner).unwrap_err();

    assert!(error.to_string().contains("refusing to overwrite"));
    assert!(runner.seen.into_inner().is_empty());
}

#[test]
fn rejects_invalid_step_bounds_and_config_mismatch_before_claiming_output() {
    for replacement in [
        "steps = 0\nwarmup_steps = 1",
        "steps = 3\nwarmup_steps = 3",
        "steps = 4\nwarmup_steps = 1",
    ] {
        let (dir, args) = fixture(&["reference"]);
        let plan_path = dir.path().join("plan.toml");
        let plan = fs::read_to_string(&plan_path)
            .unwrap()
            .replace("steps = 3\nwarmup_steps = 1", replacement);
        fs::write(&plan_path, plan).unwrap();

        let error =
            multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

        assert!(
            error.to_string().contains("steps"),
            "unexpected error: {error}"
        );
        assert!(!dir.path().join("out").exists());
    }
}

#[test]
fn rejects_unbounded_window_count_before_claiming_output() {
    let (dir, args) = fixture(&["reference"]);
    let plan_path = dir.path().join("plan.toml");
    let plan = fs::read_to_string(&plan_path)
        .unwrap()
        .replace("windows = 2", &format!("windows = {}", MAX_WINDOWS + 1));
    fs::write(&plan_path, plan).unwrap();

    let error =
        multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

    assert!(error.to_string().contains("windows must be <="));
    assert!(!dir.path().join("out").exists());
}

#[test]
fn rejects_unattainable_window_denominator_before_claiming_output() {
    let (dir, args) = fixture(&["reference"]);
    let plan_path = dir.path().join("plan.toml");
    let plan = fs::read_to_string(&plan_path)
        .unwrap()
        .replace("windows = 2", "windows = 3");
    fs::write(&plan_path, plan).unwrap();

    let error =
        multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

    assert!(error.to_string().contains("provides only 2"));
    assert!(!dir.path().join("out").exists());
}

#[test]
fn child_environment_removes_ambient_diagnostic_controls() {
    let mut command = std::process::Command::new("helena");

    constrain_child_environment(&mut command);

    let environment = command
        .get_envs()
        .map(|(name, value)| {
            (
                name.to_string_lossy().into_owned(),
                value.map(|value| value.to_string_lossy().into_owned()),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    assert_eq!(
        environment.get("HELENA_TRAIN_PROGRESS"),
        Some(&Some("1".to_owned()))
    );
    for name in [
        "HELENA_TRAIN_PROGRESS_EVERY",
        "HELENA_VAE_COMPONENTS",
        "HELENA_VAE_POSTERIOR_STATS",
        "HELENA_VAE_GRADIENT_NORM",
    ] {
        assert_eq!(environment.get(name), Some(&None));
    }
}

#[cfg(unix)]
#[test]
fn rejects_fifo_audio_without_waiting_for_a_writer() {
    let dir = tempfile::tempdir().unwrap();
    let fifo = dir.path().join("audio.flac");
    assert!(
        std::process::Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .unwrap()
            .success()
    );

    let pinned = AudioPlan::new(
        fifo,
        helena::provenance::sha256_hex(b"unused").parse().unwrap(),
    );
    let error = snapshot_audio(&[pinned])
        .err()
        .expect("FIFO must be rejected");

    assert!(error.to_string().contains("not a regular file"));
}

#[test]
fn materialized_config_retains_validated_wire_format() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("vae.json");
    fs::write(&path, b"{}\n").unwrap();

    let input = PreparedInput::load(&path).unwrap();

    assert_eq!(input.materialized_name("vae-config"), "vae-config.json");
    assert_eq!(input.bytes, b"{}\n");
}

#[test]
fn rejects_mismatched_child_report_without_publishing_summary() {
    let (_dir, args) = fixture(&["reference"]);
    let output_dir = args.out.clone();
    let runner = FakeRunner {
        seen: RefCell::new(Vec::new()),
        fail_case: None,
        reported_steps: 2,
        reported_audio_hash: None,
    };

    let error = multisect_with_runner(args, &mut Vec::new(), &runner).unwrap_err();

    assert!(error.to_string().contains("does not match planned"));
    assert!(output_dir.join(FAILED_FILE).is_file());
    assert!(!output_dir.join(SUMMARY_FILE).exists());
    assert!(!output_dir.join(COMPLETED_FILE).exists());
}

#[test]
fn rejects_mismatched_child_config_and_recipe_identities() {
    for field in ["config_hash", "recipe_hash"] {
        let (_dir, args) = fixture(&["reference"]);
        let output_dir = args.out.clone();
        let runner = MismatchedIdentityRunner {
            field,
            inner: FakeRunner::successful(),
        };

        let error = multisect_with_runner(args, &mut Vec::new(), &runner).unwrap_err();

        assert!(error.to_string().contains(field));
        assert!(output_dir.join(FAILED_FILE).is_file());
        assert!(!output_dir.join(SUMMARY_FILE).exists());
    }
}

#[test]
fn rejects_audio_that_changed_after_the_pre_run_snapshot() {
    let (_dir, args) = fixture(&["reference"]);
    let output_dir = args.out.clone();
    let runner = FakeRunner {
        seen: RefCell::new(Vec::new()),
        fail_case: None,
        reported_steps: 3,
        reported_audio_hash: Some(helena::provenance::sha256_hex(b"changed")),
    };

    let error = multisect_with_runner(args, &mut Vec::new(), &runner).unwrap_err();

    assert!(error.to_string().contains("planned capped selection"));
    assert!(output_dir.join(FAILED_FILE).is_file());
    assert!(!output_dir.join(SUMMARY_FILE).exists());
}

#[test]
fn source_replacement_after_snapshot_cannot_change_case_input() {
    source_mutation_after_snapshot_cannot_change_case_input(SourceMutation::Replace(
        b"replacement".to_vec(),
    ));
}

#[test]
fn source_growth_after_snapshot_cannot_change_case_input() {
    source_mutation_after_snapshot_cannot_change_case_input(SourceMutation::Append(
        b"-growth".to_vec(),
    ));
}

fn source_mutation_after_snapshot_cannot_change_case_input(mutation: SourceMutation) {
    let (dir, args) = fixture(&["reference"]);
    let source = dir.path().join("audio.wav");
    let source_hash = helena::provenance::sha256_hex(&fs::read(&source).unwrap());
    let runner = MutatingRunner {
        source: source.clone(),
        mutation,
        inner: FakeRunner::successful(),
    };
    let mut stdout = Vec::new();

    multisect_with_runner(args, &mut stdout, &runner).unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(
        report["workload"]["audio_candidates"][0]["path"],
        source.display().to_string()
    );
    assert_eq!(
        report["workload"]["audio_candidates"][0]["sha256"],
        source_hash
    );
    assert_eq!(
        report["workload"]["input_audio"],
        report["workload"]["audio_candidates"]
    );
}

#[test]
fn rejects_mismatched_data_shape_before_claiming_output() {
    let (dir, args) = fixture(&["reference", "different_shape"]);
    let source = dir.path().join("experiment.toml");
    let alternate = dir.path().join("alternate.toml");
    fs::write(
        &alternate,
        fs::read_to_string(&source)
            .unwrap()
            .replace("window_seconds = 0.5", "window_seconds = 0.25"),
    )
    .unwrap();
    let plan_path = dir.path().join("plan.toml");
    let mut plan = fs::read_to_string(&plan_path).unwrap();
    let position = plan
        .rfind("experiment_config = \"experiment.toml\"")
        .unwrap();
    plan.replace_range(
        position..position + "experiment_config = \"experiment.toml\"".len(),
        "experiment_config = \"alternate.toml\"",
    );
    fs::write(&plan_path, plan).unwrap();

    let error =
        multisect_with_runner(args, &mut Vec::new(), &FakeRunner::successful()).unwrap_err();

    assert!(error.to_string().contains("segmentation differs"));
    assert!(!dir.path().join("out").exists());
}

#[test]
fn child_report_bound_allows_per_step_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("train-report.json");
    let report = serde_json::json!({
        "backend": "cpu",
        "audio_files": 1,
        "steps": 3,
        "max_steps": 3,
        "windows": 2,
        "max_windows": 2,
        "sample_rate": 8,
        "channels": 1,
        "input_audio": [{
            "path": "audio.flac",
            "sha256": helena::provenance::sha256_hex(b"audio"),
        }],
        "timing": {
            "warmup_steps": 1,
            "steady_steps": 2,
            "cold_step_seconds": 0.01,
            "warmup_seconds": 0.01,
            "steady_seconds": 0.02,
            "steady_seconds_per_step": 0.01,
            "training_seconds": 0.03,
        },
        "config_hash": helena::provenance::sha256_hex(b"config"),
        "recipe_hash": helena::provenance::sha256_hex(b"recipe"),
        "final_loss": 1.0,
        "diagnostic_padding": "x".repeat((MAX_CONFIG_BYTES + 1) as usize),
    });
    fs::write(&path, serde_json::to_vec(&report).unwrap()).unwrap();

    let outcome = TrainVaeOutcome::load(&path).unwrap();

    assert_eq!(outcome.steps, 3);
}

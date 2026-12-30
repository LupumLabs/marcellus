use super::*;

#[test]
fn train_vae_reports_linear_beta_warmup() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.1\n\n[beta_schedule]\ntype = \"linear_warmup\"\nwarmup_steps = 4",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["beta"], 0.1);
    assert_eq!(report["beta_schedule"]["type"], "linear_warmup");
    assert_eq!(report["beta_schedule"]["warmup_steps"], 4);

    let meta: serde_json::Value =
        serde_json::from_slice(&fs::read(out_dir.join(helena_train::VAE_META_FILE)).unwrap())
            .unwrap();
    assert_eq!(meta["meta"]["beta"], 0.1);
    assert_eq!(meta["meta"]["beta_schedule"], report["beta_schedule"]);
}

#[test]
fn train_vae_reports_latent_spread_policy() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.1\n\n[latent_spread]\nmin_std = 0.05\nweight = 0.25",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["latent_spread"]["min_std"], 0.05);
    assert_eq!(report["latent_spread"]["weight"], 0.25);
    assert!(report["latent_spread"].get("covariance_weight").is_none());

    let meta: serde_json::Value =
        serde_json::from_slice(&fs::read(out_dir.join(helena_train::VAE_META_FILE)).unwrap())
            .unwrap();
    assert_eq!(meta["meta"]["latent_spread"], report["latent_spread"]);
}

#[test]
fn train_vae_reports_latent_spread_covariance_weight() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.1\n\n[latent_spread]\nmin_std = 0.3\nweight = 2.0\ncovariance_weight = 1.5",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["latent_spread"]["min_std"], 0.3);
    assert_eq!(report["latent_spread"]["weight"], 2.0);
    assert_eq!(report["latent_spread"]["covariance_weight"], 1.5);

    let meta: serde_json::Value =
        serde_json::from_slice(&fs::read(out_dir.join(helena_train::VAE_META_FILE)).unwrap())
            .unwrap();
    assert_eq!(meta["meta"]["latent_spread"], report["latent_spread"]);
}

#[test]
fn train_vae_legacy_json_config_resumes_pre_change_checkpoint_and_exact_covariance_weight() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let json_vae = |beta: &str, weight: &str, cov_field: &str| {
        format!(
            r#"{{
  "beta": {beta},
  "latent_spread": {{
    "min_std": 0.05,
    "weight": {weight}{cov_field}
  }},
  "reconstruction_resolutions": [{{ "window": 2, "hop": 1 }}],
  "vae": {{
    "encoder": {{
      "latent_dim": 2,
      "in_channels": 1,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{{ "out_channels": 4, "ratio": 2 }}]
    }},
    "decoder": {{
      "latent_dim": 2,
      "bands": 4,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{{ "out_channels": 4, "ratio": 1 }}]
    }},
    "synth": {{
      "sample_rate": 8,
      "channels": 1,
      "bands": 4,
      "filter_taps": 3,
      "hop": 2,
      "noise_len": 16,
      "low_hz": 0.5,
      "seed": 1
    }}
  }}
}}"#
        )
    };

    // Pre-change checkpoint saved with default serde_json parsing (0.9999999999999999 -> 1.0)
    // must still resume from its original precision-sensitive JSON configuration.
    let pre_change_json = dir.path().join("pre-change-saved.json");
    fs::write(&pre_change_json, json_vae("1.0", "1.0", "")).unwrap();
    let legacy_ckpt = dir.path().join("legacy-ckpt");
    let mut legacy_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: pre_change_json,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: legacy_ckpt.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut legacy_out,
    )
    .unwrap();
    let legacy_report: serde_json::Value = serde_json::from_slice(&legacy_out).unwrap();
    let legacy_recipe = legacy_report["recipe_hash"].as_str().unwrap().to_owned();

    let original_json = dir.path().join("legacy-original.json");
    fs::write(
        &original_json,
        json_vae("0.9999999999999999", "0.9999999999999999", ""),
    )
    .unwrap();
    let legacy_resumed_dir = dir.path().join("legacy-resumed");
    let mut legacy_resumed_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: original_json,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: legacy_resumed_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: Some(legacy_ckpt),
                resume_recipe_hash: Some(legacy_recipe),
            }),
        },
        &mut legacy_resumed_out,
    )
    .unwrap();

    // New covariance_weight retains exact IEEE-754 f32 round-trip and exact resume comparison.
    let precise_weight = 1.0_f32.next_down();
    let cov_json = dir.path().join("cov-precise.json");
    fs::write(
        &cov_json,
        json_vae(
            "0.9999999999999999",
            "0.9999999999999999",
            ",\n    \"covariance_weight\": 0.99999994",
        ),
    )
    .unwrap();
    let cov_ckpt = dir.path().join("cov-ckpt");
    let mut cov_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: cov_json.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: cov_ckpt.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut cov_out,
    )
    .unwrap();
    let cov_report: serde_json::Value = serde_json::from_slice(&cov_out).unwrap();
    let cov_recipe = cov_report["recipe_hash"].as_str().unwrap().to_owned();
    let saved_meta = helena_model::VaeCheckpointMeta::load_from_dir(&cov_ckpt).unwrap();
    assert_eq!(saved_meta.beta, 1.0);
    assert_eq!(saved_meta.latent_spread.unwrap().weight(), 1.0);
    assert_eq!(
        saved_meta
            .latent_spread
            .unwrap()
            .covariance_weight()
            .unwrap()
            .to_bits(),
        precise_weight.to_bits()
    );

    let cov_resumed_dir = dir.path().join("cov-resumed");
    let mut cov_resumed_out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: cov_json,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: cov_resumed_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: Some(cov_ckpt.clone()),
                resume_recipe_hash: Some(cov_recipe.clone()),
            }),
        },
        &mut cov_resumed_out,
    )
    .unwrap();

    // Changing covariance_weight by 1 f32 ULP (0.99999994 -> 1.0) must fail closed on resume.
    let cov_changed_json = dir.path().join("cov-changed.json");
    fs::write(
        &cov_changed_json,
        json_vae("1.0", "1.0", ",\n    \"covariance_weight\": 1.0"),
    )
    .unwrap();
    let cov_mismatch_dir = dir.path().join("cov-mismatch");
    let mut cov_mismatch_out = Vec::new();
    let err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config: config.clone(),
                vae_config: cov_changed_json,
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: cov_mismatch_dir.clone(),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: Some(cov_ckpt),
                resume_recipe_hash: Some(cov_recipe),
            }),
        },
        &mut cov_mismatch_out,
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("latent_spread"),
        "expected latent_spread resume mismatch error, got {err}"
    );
    assert!(!cov_mismatch_dir.join(helena_train::VAE_META_FILE).exists());

    // Out-of-range JSON boundary literal must fail closed before audio I/O.
    let bad_boundary_json = dir.path().join("cov-bad-boundary.json");
    fs::write(
        &bad_boundary_json,
        json_vae("0.1", "0.25", ",\n    \"covariance_weight\": 9.999999e-7"),
    )
    .unwrap();
    let mut bad_out = Vec::new();
    let bad_err = run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config: bad_boundary_json,
                manifest: None,
                root: None,
                audio: vec![dir.path().join("missing-audio.wav")],
                out: dir.path().join("cov-bad-out"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut bad_out,
    )
    .unwrap_err();
    assert!(
        bad_err
            .to_string()
            .contains("latent_spread.covariance_weight"),
        "expected covariance_weight boundary error, got {bad_err}"
    );
}

#[test]
fn train_vae_reports_and_gates_synth_excitation_policy() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let shared_vae = write_vae_config(dir.path(), 8);
    let explicit_shared_vae = dir.path().join("vae-explicit-shared.toml");
    fs::write(
        &explicit_shared_vae,
        format!(
            "{}excitation = \"shared\"\n",
            fs::read_to_string(&shared_vae).unwrap()
        ),
    )
    .unwrap();
    let indep_vae = dir.path().join("vae-indep.toml");
    fs::write(
        &indep_vae,
        format!(
            "{}excitation = \"independent_per_band\"\n",
            fs::read_to_string(&shared_vae).unwrap()
        ),
    )
    .unwrap();

    let run_one = |vae_config: PathBuf, out_dir: PathBuf, resume: Option<(PathBuf, String)>| {
        let mut out = Vec::new();
        let (resume_from, resume_recipe_hash) = match resume {
            Some((dir, hash)) => (Some(dir), Some(hash)),
            None => (None, None),
        };
        let res = run(
            Cli {
                command: Command::TrainVae(TrainVaeArgs {
                    config: config.clone(),
                    vae_config,
                    manifest: None,
                    root: None,
                    audio: vec![audio.clone()],
                    out: out_dir,
                    checkpoint_every: None,
                    backend: TrainVaeBackend::Cpu,
                    max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                    timing_warmup_steps: None,
                    resume_from,
                    resume_recipe_hash,
                }),
            },
            &mut out,
        );
        res.map(|()| serde_json::from_slice::<serde_json::Value>(&out).unwrap())
    };

    let r_omitted = run_one(shared_vae, dir.path().join("ckpt-omitted"), None).unwrap();
    let r_explicit = run_one(explicit_shared_vae, dir.path().join("ckpt-explicit"), None).unwrap();
    assert_eq!(r_omitted["vae"]["synth_excitation"], "shared");
    assert_eq!(r_explicit["vae"]["synth_excitation"], "shared");
    assert_eq!(
        r_omitted["recipe_hash"], r_explicit["recipe_hash"],
        "explicit shared excitation must match omitted legacy recipe hash"
    );

    let indep_dir = dir.path().join("ckpt-indep");
    let r_indep = run_one(indep_vae.clone(), indep_dir.clone(), None).unwrap();
    assert_eq!(r_indep["vae"]["synth_excitation"], "independent_per_band");
    assert_ne!(r_indep["recipe_hash"], r_omitted["recipe_hash"]);

    let meta = helena_model::VaeCheckpointMeta::load_from_dir(&indep_dir).unwrap();
    assert_eq!(
        meta.config.synth.excitation,
        helena_model::NoiseBandExcitation::IndependentPerBand
    );

    // Resuming an independent_per_band checkpoint with the same config succeeds,
    // while resuming with shared excitation fails closed before writing.
    let indep_recipe = r_indep["recipe_hash"].as_str().unwrap().to_owned();
    run_one(
        indep_vae,
        dir.path().join("ckpt-indep-resumed"),
        Some((indep_dir.clone(), indep_recipe.clone())),
    )
    .unwrap();
    let mismatch_dir = dir.path().join("ckpt-indep-mismatch");
    let err = run_one(
        write_vae_config(dir.path(), 8),
        mismatch_dir.clone(),
        Some((indep_dir, indep_recipe)),
    )
    .unwrap_err();
    assert!(
        err.to_string().contains("VAE config does not match"),
        "expected resume config mismatch error, got {err}"
    );
    assert!(!mismatch_dir.join(helena_train::VAE_META_FILE).exists());

    // Duplicate conflicting excitation keys in raw JSON config must fail closed before I/O,
    // while a legacy 8-element positional synth array in JSON config still decodes as Shared.
    let dup_json = dir.path().join("vae-dup-excitation.json");
    fs::write(
        &dup_json,
        r#"{
  "beta": 0.0,
  "reconstruction_resolutions": [{ "window": 2, "hop": 1 }],
  "vae": {
    "encoder": {
      "latent_dim": 2,
      "in_channels": 1,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{ "out_channels": 4, "ratio": 2 }]
    },
    "decoder": {
      "latent_dim": 2,
      "bands": 4,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{ "out_channels": 4, "ratio": 1 }]
    },
    "synth": {
      "sample_rate": 8,
      "channels": 1,
      "bands": 4,
      "filter_taps": 3,
      "hop": 2,
      "noise_len": 16,
      "low_hz": 0.5,
      "seed": 1,
      "excitation": "independent_per_band",
      "excitation": "shared"
    }
  }
}"#,
    )
    .unwrap();
    let dup_err = run_one(dup_json, dir.path().join("ckpt-dup"), None).unwrap_err();
    assert!(
        dup_err.to_string().contains("duplicate JSON object key"),
        "expected duplicate JSON object key error, got {dup_err}"
    );

    // Oversized duplicate key with control characters must stay bounded and control-free.
    let long_key = format!("k\\n\\u001b[31m{}", "a".repeat(4_096));
    let long_dup_json = dir.path().join("vae-long-dup.json");
    fs::write(
        &long_dup_json,
        format!("{{\"{long_key}\": 1, \"{long_key}\": 2}}"),
    )
    .unwrap();
    let long_dup_err = run_one(long_dup_json, dir.path().join("ckpt-long-dup"), None)
        .unwrap_err()
        .to_string();
    assert!(
        long_dup_err.len() < 256 && !long_dup_err.chars().any(char::is_control),
        "duplicate-key diagnostic must be bounded and control-free: {long_dup_err:?}"
    );

    let seq_json = dir.path().join("vae-seq-synth.json");
    fs::write(
        &seq_json,
        r#"{
  "beta": 0.0,
  "reconstruction_resolutions": [{ "window": 2, "hop": 1 }],
  "vae": {
    "encoder": {
      "latent_dim": 2,
      "in_channels": 1,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{ "out_channels": 4, "ratio": 2 }]
    },
    "decoder": {
      "latent_dim": 2,
      "bands": 4,
      "base_channels": 4,
      "dilations": [1],
      "kernel_size": 3,
      "bias": true,
      "stages": [{ "out_channels": 4, "ratio": 1 }]
    },
    "synth": [8, 1, 4, 3, 2, 16, 0.5, 1]
  }
}"#,
    )
    .unwrap();
    let r_seq = run_one(seq_json, dir.path().join("ckpt-seq"), None).unwrap();
    assert_eq!(r_seq["vae"]["synth_excitation"], "shared");
}

#[test]
fn train_vae_reports_and_validates_lr_schedule_and_logvar_clamp() {
    let dir = tempfile::tempdir().unwrap();
    let audio = dir.path().join("audio/clip.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.2, -0.1, 0.3, -0.2, 0.1, 0.0, -0.15, 0.25]);
    let exp = dir.path().join("experiment.toml");
    fs::write(
        &exp,
        r#"
project = "helena"
experiment_name = "lr-clamp-test"
sample_rate = 8
clip_duration_seconds = 1.0

[source_data]
type = "tabular"
path = "unused.json"
alignment = "paired"

[target_audio]
path = "unused"

[target_audio.segmentation]
window_seconds = 1.0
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
seed = 7

[generation]
temperature = 1.0
guidance_scale = 1.0
num_candidates = 1
"#,
    )
    .unwrap();

    let base_body = r#"
beta = 0.01
reconstruction_resolutions = [{ window = 2, hop = 1 }]

[diagnostics]
objective_components = { every_steps = 1 }
posterior_stats = { every_steps = 1 }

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
"#;

    let run_one = |vae_path: PathBuf,
                   out_dir: PathBuf,
                   resume: Option<(PathBuf, String)>|
     -> Result<serde_json::Value, String> {
        let mut out = Vec::new();
        let (resume_from, resume_recipe_hash) = match resume {
            Some((dir, hash)) => (Some(dir), Some(hash)),
            None => (None, None),
        };
        run(
            Cli {
                command: Command::TrainVae(TrainVaeArgs {
                    config: exp.clone(),
                    vae_config: vae_path,
                    manifest: None,
                    root: None,
                    audio: vec![audio.clone()],
                    out: out_dir,
                    backend: TrainVaeBackend::Cpu,
                    max_windows: None,
                    checkpoint_every: None,
                    resume_from,
                    resume_recipe_hash,
                    timing_warmup_steps: None,
                }),
            },
            &mut out,
        )
        .map_err(|e| e.to_string())?;
        Ok(serde_json::from_slice(&out).unwrap())
    };

    let base_toml = dir.path().join("vae-base.toml");
    fs::write(&base_toml, base_body).unwrap();
    let r_base = run_one(base_toml.clone(), dir.path().join("ckpt-base"), None).unwrap();
    assert!(r_base.get("lr_schedule").is_none());
    assert!(r_base.get("logvar_clamp").is_none());

    let tuned_toml = dir.path().join("vae-tuned.toml");
    fs::write(
        &tuned_toml,
        format!(
            "{base_body}\n[lr_schedule]\ntype = \"cosine_decay\"\ndecay_steps = 4\nmin_learning_rate = 0.0002\n\n[logvar_clamp]\nmin = -2.0\nmax = -1.0\n"
        ),
    )
    .unwrap();
    let ckpt_tuned = dir.path().join("ckpt-tuned");
    let r_tuned = run_one(tuned_toml.clone(), ckpt_tuned.clone(), None).unwrap();
    assert_ne!(r_base["recipe_hash"], r_tuned["recipe_hash"]);
    assert_eq!(r_tuned["lr_schedule"]["type"], "cosine_decay");
    assert_eq!(r_tuned["logvar_clamp"]["min"], -2.0);
    assert_eq!(r_tuned["logvar_clamp"]["max"], -1.0);
    let samples = r_tuned["loss_samples"].as_array().unwrap();
    assert_eq!(samples.len(), 3);
    let lr0 = samples[0]["scalars"]["vae.learning_rate"].as_f64().unwrap();
    let lr2 = samples[2]["scalars"]["vae.learning_rate"].as_f64().unwrap();
    assert!((lr0 - 0.001).abs() < 1e-12);
    assert!((lr2 - 0.0006).abs() < 1e-12);
    for sample in samples {
        let lv_min = sample["scalars"]["vae.logvar_min"].as_f64().unwrap();
        let lv_max = sample["scalars"]["vae.logvar_max"].as_f64().unwrap();
        assert!(lv_min >= -2.0 - 1e-6 && lv_max <= -1.0 + 1e-6);
    }

    // Resuming from step 3 on a decay_steps=4 schedule continues at step 3's LR (not step 0),
    // and mismatched or omitted logvar_clamp fails closed before loading weights.
    let tuned_recipe = r_tuned["recipe_hash"].as_str().unwrap().to_owned();
    let r_resumed = run_one(
        tuned_toml,
        dir.path().join("ckpt-resumed"),
        Some((ckpt_tuned.clone(), tuned_recipe.clone())),
    )
    .unwrap();
    let resumed_lr0 = r_resumed["loss_samples"][0]["scalars"]["vae.learning_rate"]
        .as_f64()
        .unwrap();
    assert!(
        resumed_lr0 < 0.0006 && resumed_lr0 > 0.0002,
        "resumed step 3 LR must continue cosine decay below step-2 midpoint 0.0006, got {resumed_lr0}"
    );
    let resumed_lr1 = r_resumed["loss_samples"][1]["scalars"]["vae.learning_rate"]
        .as_f64()
        .unwrap();
    assert!(
        (resumed_lr1 - 0.0002).abs() < 1e-12,
        "resumed step 4 LR must reach cosine floor 0.0002, got {resumed_lr1}"
    );

    let mismatch_dir = dir.path().join("ckpt-clamp-mismatch");
    let mismatch_err = run_one(
        base_toml,
        mismatch_dir.clone(),
        Some((ckpt_tuned, tuned_recipe)),
    )
    .unwrap_err();
    assert!(
        mismatch_err.contains("logvar_clamp"),
        "resuming clamped checkpoint without matching logvar_clamp must fail closed, got: {mismatch_err}"
    );
    assert!(!mismatch_dir.join(helena_train::VAE_META_FILE).exists());

    // Reject malformed top-level non-finite TOML declaration (logvar_clamp = nan) and explicit JSON null.
    let nan_toml = dir.path().join("vae-nan-clamp.toml");
    fs::write(&nan_toml, format!("logvar_clamp = nan\n{base_body}")).unwrap();
    let nan_err = run_one(nan_toml, dir.path().join("ckpt-nan"), None).unwrap_err();
    assert!(
        nan_err.contains("VaeLogvarClamp") || nan_err.contains("invalid type: null"),
        "top-level TOML logvar_clamp = nan must fail typed clamp deserialization, got: {nan_err}"
    );
    let null_json = dir.path().join("vae-null-clamp.json");
    fs::write(
        &null_json,
        r#"{
  "beta": 0.01,
  "logvar_clamp": null,
  "reconstruction_resolutions": [{ "window": 2, "hop": 1 }],
  "vae": {
    "encoder": { "latent_dim": 2, "in_channels": 1, "base_channels": 4, "dilations": [1], "kernel_size": 3, "bias": true, "stages": [{ "out_channels": 4, "ratio": 2 }] },
    "decoder": { "latent_dim": 2, "bands": 4, "base_channels": 4, "dilations": [1], "kernel_size": 3, "bias": true, "stages": [{ "out_channels": 4, "ratio": 1 }] },
    "synth": { "sample_rate": 8, "channels": 1, "bands": 4, "filter_taps": 3, "hop": 2, "noise_len": 16, "low_hz": 0.5, "seed": 1 }
  }
}"#,
    )
    .unwrap();
    let null_err = run_one(null_json, dir.path().join("ckpt-null"), None).unwrap_err();
    assert!(
        null_err.contains("VaeLogvarClamp") || null_err.contains("invalid type: null"),
        "explicit JSON logvar_clamp: null must fail typed clamp deserialization, got: {null_err}"
    );

    // Reject min_learning_rate exceeding base training.learning_rate before training starts.
    let bad_toml = dir.path().join("vae-bad-lr.toml");
    fs::write(
        &bad_toml,
        format!(
            "{base_body}\n[lr_schedule]\ntype = \"cosine_decay\"\ndecay_steps = 2\nmin_learning_rate = 0.01\n"
        ),
    )
    .unwrap();
    let err = run_one(bad_toml, dir.path().join("ckpt-bad"), None).unwrap_err();
    assert!(
        err.contains("min_learning_rate"),
        "expected min_learning_rate validation error, got: {err}"
    );
}

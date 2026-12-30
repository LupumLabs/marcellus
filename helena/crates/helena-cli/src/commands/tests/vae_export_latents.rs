use super::*;
use crate::commands::tests::vae_reconstruct::fixture::train_tiny_vae;

fn args(
    config: PathBuf,
    checkpoint: PathBuf,
    recipe_hash: String,
    plan: PathBuf,
    audio_root: PathBuf,
    codec_evidence: PathBuf,
    out: PathBuf,
) -> VaeExportLatentsArgs {
    VaeExportLatentsArgs {
        config,
        checkpoint,
        recipe_hash,
        plan,
        audio_root,
        codec_evidence,
        out,
        backend: VaeDecodeBackend::Cpu,
    }
}

fn write_export_inputs(directory: &Path) -> (PathBuf, PathBuf, Vec<u8>) {
    let audio_root = directory.join("profile-audio");
    fs::create_dir(&audio_root).unwrap();
    let training = (0..132)
        .map(|index| ((index as f32 * 0.17).sin() * 0.5) + index as f32 / 1_000.0)
        .collect::<Vec<_>>();
    let held_out = (0..132)
        .map(|index| ((index as f32 * 0.11).cos() * 0.4) - index as f32 / 2_000.0)
        .collect::<Vec<_>>();
    write_wav(&audio_root.join("training.wav"), &training);
    write_wav(&audio_root.join("held.wav"), &held_out);

    let plan = serde_json::json!({
        "schema_version": 1,
        "sequences": [
            {"id":"train-0","source":"source-a","session":"session-train","population":"training","audio_path":"training.wav","start_frame":0,"frames":66},
            {"id":"train-1","source":"source-a","session":"session-train","population":"training","audio_path":"training.wav","start_frame":66,"frames":66},
            {"id":"held-0","source":"source-b","session":"session-held","population":"held_out","audio_path":"held.wav","start_frame":0,"frames":66},
            {"id":"held-1","source":"source-b","session":"session-held","population":"held_out","audio_path":"held.wav","start_frame":66,"frames":66}
        ]
    });
    let plan_bytes = serde_json::to_vec_pretty(&plan).unwrap();
    let plan_path = directory.join("latent-export-plan.json");
    fs::write(&plan_path, &plan_bytes).unwrap();
    (audio_root, plan_path, plan_bytes)
}

#[test]
fn parses_latent_export_arguments() {
    let cli = Cli::parse_from([
        "helena",
        "vae-export-latents",
        "--config",
        "experiment.toml",
        "--checkpoint",
        "checkpoint",
        "--recipe-hash",
        "sha256:abc",
        "--plan",
        "plan.json",
        "--audio-root",
        "audio",
        "--codec-evidence",
        "evidence.json",
        "--out",
        "export",
        "--backend",
        "wgpu",
    ]);

    let Command::VaeExportLatents(args) = cli.command else {
        panic!("expected vae-export-latents command");
    };
    assert_eq!(args.config, PathBuf::from("experiment.toml"));
    assert_eq!(args.checkpoint, PathBuf::from("checkpoint"));
    assert_eq!(args.recipe_hash, "sha256:abc");
    assert_eq!(args.plan, PathBuf::from("plan.json"));
    assert_eq!(args.audio_root, PathBuf::from("audio"));
    assert_eq!(args.codec_evidence, PathBuf::from("evidence.json"));
    assert_eq!(args.out, PathBuf::from("export"));
    assert_eq!(args.backend, VaeDecodeBackend::Wgpu);
}

#[test]
fn exports_auditable_profile_sidecars_and_publishes_completion_last() {
    let directory = tempfile::tempdir_in(".").unwrap();
    let relative_directory = PathBuf::from(directory.path().file_name().unwrap());
    let (config, checkpoint, recipe_hash, _) = train_tiny_vae(&relative_directory);
    let checkpoint_meta = helena_model::VaeCheckpointMeta::load_from_dir(&checkpoint).unwrap();
    let metadata_fingerprint = helena::Fingerprint::of(&checkpoint_meta).unwrap();
    let weights_path = checkpoint_meta
        .provenance
        .resolve_weights(&checkpoint)
        .unwrap();
    let weights_fingerprint: helena::Fingerprint =
        helena::provenance::sha256_hex(&fs::read(weights_path).unwrap())
            .parse()
            .unwrap();
    let codec_fingerprint =
        helena::Fingerprint::combine(&[metadata_fingerprint, weights_fingerprint]);
    let (audio_root, plan, plan_bytes) = write_export_inputs(&relative_directory);
    let evidence = relative_directory.join("codec-evidence.json");
    let evidence_bytes = b"{\"codec_ready\":\"accepted_by_caller\"}\n";
    fs::write(&evidence, evidence_bytes).unwrap();
    let out = relative_directory.join("latent-export");
    let mut stdout = Vec::new();

    run(
        Cli {
            command: Command::VaeExportLatents(args(
                config,
                checkpoint,
                recipe_hash,
                plan,
                audio_root.clone(),
                evidence,
                out.clone(),
            )),
        },
        &mut stdout,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&stdout).unwrap();
    assert_eq!(report["method"], "vae_continuous_latent_export_v1");
    assert_eq!(report["codec_evidence_assessment"], "not_performed");
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["audio_frames_per_sequence"], 66);
    assert_eq!(report["latent_frames_per_sequence"], 33);
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["latent_stride"], 2);
    for field in [
        "checkpoint",
        "codec_evidence",
        "config",
        "plan",
        "audio_root",
        "output_directory",
        "manifest",
        "export_report",
        "completed_marker",
    ] {
        assert!(
            Path::new(report[field].as_str().unwrap()).is_absolute(),
            "{field} must be absolute"
        );
    }
    let absolute_out = std::path::absolute(&out).unwrap();
    assert_eq!(report["output_directory"], absolute_out.to_str().unwrap());
    assert_eq!(
        report["manifest"],
        absolute_out
            .join("latent-history-manifest.json")
            .to_str()
            .unwrap()
    );
    assert_eq!(report["sequences"].as_array().unwrap().len(), 4);
    assert_eq!(
        report["plan_fingerprint"],
        helena::provenance::sha256_hex(&plan_bytes)
    );
    assert_eq!(
        report["codec_evidence_fingerprint"],
        helena::provenance::sha256_hex(evidence_bytes)
    );
    assert_eq!(
        report["checkpoint_metadata_fingerprint"],
        metadata_fingerprint.to_string()
    );
    assert_eq!(
        report["weights_fingerprint"],
        weights_fingerprint.to_string()
    );
    assert_eq!(
        report["codec_artifact_fingerprint"],
        codec_fingerprint.to_string()
    );
    for audio in report["input_audio"].as_array().unwrap() {
        let relative = audio["path"].as_str().unwrap();
        assert_eq!(
            audio["fingerprint"],
            helena::provenance::sha256_hex(&fs::read(audio_root.join(relative)).unwrap())
        );
        let normalized_fingerprint = audio["normalized_fingerprint"].as_str().unwrap();
        assert!(normalized_fingerprint.starts_with("sha256:"));
        assert_eq!(normalized_fingerprint.len(), "sha256:".len() + 64);
    }

    let manifest_path = out.join("latent-history-manifest.json");
    let manifest_bytes = fs::read(&manifest_path).unwrap();
    let manifest: serde_json::Value = serde_json::from_slice(&manifest_bytes).unwrap();
    assert_eq!(manifest["schema_version"], 1);
    assert_eq!(
        manifest["codec_evidence_sha256"],
        bare_sha256(evidence_bytes)
    );
    assert_eq!(
        manifest["codec_artifact_sha256"],
        bare_fingerprint(codec_fingerprint)
    );
    assert_eq!(
        report["manifest_fingerprint"],
        helena::provenance::sha256_hex(&manifest_bytes)
    );
    assert_eq!(
        fs::read(out.join("latent-export-report.json")).unwrap(),
        stdout
    );
    let report_bytes = fs::read(out.join("latent-export-report.json")).unwrap();
    let completion: serde_json::Value =
        serde_json::from_slice(&fs::read(out.join("completed")).unwrap()).unwrap();
    assert_eq!(completion["schema_version"], 1);
    assert_eq!(completion["manifest"], "latent-history-manifest.json");
    assert_eq!(completion["manifest_sha256"], bare_sha256(&manifest_bytes));
    assert_eq!(completion["report"], "latent-export-report.json");
    assert_eq!(completion["report_sha256"], bare_sha256(&report_bytes));

    for sequence in manifest["sequences"].as_array().unwrap() {
        let relative = sequence["path"].as_str().unwrap();
        let sidecar_path = out.join(relative);
        let bytes = fs::read(&sidecar_path).unwrap();
        assert_eq!(sequence["sha256"], bare_sha256(&bytes));
        let latent = helena_infer::read_latent(sidecar_path).unwrap();
        let helena::AnyLatent::Continuous(latent) = latent else {
            panic!("exported latent must be continuous");
        };
        assert_eq!(latent.repr().frames(), 33);
        assert_eq!(latent.repr().dim(), 2);
        assert_eq!(latent.time_base().sample_rate().get(), 8);
        assert_eq!(latent.time_base().stride().get(), 2);
    }
    assert_eq!(fs::read_dir(out.join("sequences")).unwrap().count(), 4);
    assert_eq!(fs::read_dir(&out).unwrap().count(), 4);
}

#[test]
fn refuses_an_existing_output_without_touching_it() {
    let directory = tempfile::tempdir().unwrap();
    let out = directory.path().join("existing");
    fs::create_dir(&out).unwrap();
    fs::write(out.join("sentinel"), b"preserve").unwrap();
    let mut stdout = Vec::new();

    let error = run(
        Cli {
            command: Command::VaeExportLatents(args(
                PathBuf::from("missing-config"),
                PathBuf::from("missing-checkpoint"),
                "invalid".to_owned(),
                PathBuf::from("missing-plan"),
                PathBuf::from("missing-audio"),
                PathBuf::from("missing-evidence"),
                out.clone(),
            )),
        },
        &mut stdout,
    )
    .unwrap_err();

    assert!(error.to_string().contains("refusing to overwrite existing"));
    assert_eq!(fs::read(out.join("sentinel")).unwrap(), b"preserve");
    assert_eq!(fs::read_dir(out).unwrap().count(), 1);
    assert!(stdout.is_empty());
}

#[test]
fn rejects_parent_components_before_accessing_inputs() {
    let mut stdout = Vec::new();

    let error = run(
        Cli {
            command: Command::VaeExportLatents(args(
                PathBuf::from("missing-config"),
                PathBuf::from("missing-checkpoint"),
                "invalid".to_owned(),
                PathBuf::from("missing-plan"),
                PathBuf::from("missing-audio"),
                PathBuf::from("missing-evidence"),
                PathBuf::from("staging/../export"),
            )),
        },
        &mut stdout,
    )
    .unwrap_err();

    assert!(
        error
            .to_string()
            .contains("--out path must not contain `..`")
    );
    assert!(stdout.is_empty());
}

fn bare_sha256(bytes: &[u8]) -> String {
    helena::provenance::sha256_hex(bytes)
        .strip_prefix("sha256:")
        .unwrap()
        .to_owned()
}

fn bare_fingerprint(fingerprint: helena::Fingerprint) -> String {
    fingerprint
        .to_string()
        .strip_prefix("sha256:")
        .unwrap()
        .to_owned()
}

use super::*;

#[test]
fn vae_preview_exports_a_center_wav_and_report() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = fixture::train_tiny_vae(dir.path());
    let active_rank = fixture::write_active_rank_with_recipe(dir.path(), &recipe_hash);
    let out_dir = dir.path().join("previews");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaePreview(VaePreviewArgs {
                checkpoint: checkpoint.clone(),
                recipe_hash: recipe_hash.clone(),
                active_rank: active_rank.clone(),
                out: out_dir.clone(),
                duration_seconds: 1.0,
                path: VaePreviewPath::Center,
                axis: None,
                amplitude: 1.0,
                max_latent_frames: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["checkpoint"], checkpoint.display().to_string());
    assert_eq!(report["recipe_hash"], recipe_hash);
    assert_eq!(report["active_rank"], active_rank.display().to_string());
    assert_eq!(report["sample_rate"], 8);
    assert_eq!(report["channels"], 1);
    assert_eq!(report["backend"], "cpu");
    assert_eq!(report["batch_size"], 1);
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["control_dim"], 1);
    assert_eq!(report["path"], "center");
    assert!(report["axis"].is_null());
    assert_eq!(report["latent_frames"], 4);
    assert_eq!(report["max_latent_frames"], 65_536);
    assert!((report["actual_duration_seconds"].as_f64().unwrap() - 1.0).abs() < f64::EPSILON);
    let wav = PathBuf::from(report["wavs"][0].as_str().unwrap());
    assert_eq!(wav, out_dir.join("center.wav"));
    let reader = hound::WavReader::open(&wav).unwrap();
    assert_eq!(reader.spec().sample_rate, 8);
    assert_eq!(reader.spec().channels, 1);
    assert_eq!(reader.len(), 8);
}

#[test]
fn vae_preview_exports_axis_sweep() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = fixture::train_tiny_vae(dir.path());
    let active_rank = fixture::write_active_rank_with_recipe(dir.path(), &recipe_hash);

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::VaePreview(VaePreviewArgs {
                checkpoint,
                recipe_hash,
                active_rank,
                out: dir.path().join("previews"),
                duration_seconds: 0.5,
                path: VaePreviewPath::SweepAxis,
                axis: Some(0),
                amplitude: 0.25,
                max_latent_frames: Some(std::num::NonZeroUsize::new(4).unwrap()),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["path"], "sweep-axis");
    assert_eq!(report["axis"], 0);
    assert_eq!(report["control_amplitude"], 0.25);
    assert_eq!(report["batch_size"], 2);
    assert_eq!(report["latent_frames"], 2);
    assert!(
        report["wavs"][0]
            .as_str()
            .unwrap()
            .ends_with("sweep-axis-000000.wav")
    );
}

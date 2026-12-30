use super::*;

#[test]
fn evaluate_scores_the_spectral_arm_on_long_enough_clips() {
    let dir = tempfile::tempdir().unwrap();
    let config = spectral_fixture(dir.path());
    let checkpoint = train_mlp(dir.path(), &config);

    let report = run_evaluate(&config, checkpoint);
    assert_eq!(report["items"], 2);

    let spectral = &report["outputs"][0]["spectral"];
    assert!(
        !spectral.is_null(),
        "spectral arm should score the long clip"
    );
    assert_eq!(spectral["windows"], serde_json::json!([512, 1024]));
    assert!(spectral["total"].as_f64().unwrap() >= 0.0);

    let aggregate = &report["aggregate"]["spectral"];
    assert_eq!(aggregate["items_scored"], 2);
    for component in ["total", "spectral_convergence", "log_magnitude"] {
        let ci = &aggregate[component];
        let (lo, point, hi) = (
            ci["lo"].as_f64().unwrap(),
            ci["point"].as_f64().unwrap(),
            ci["hi"].as_f64().unwrap(),
        );
        assert!(point >= 0.0, "{component} point {point} negative");
        assert!(
            lo <= point && point <= hi,
            "{component} {lo} <= {point} <= {hi}"
        );
    }
}

fn spectral_fixture(dir: &Path) -> PathBuf {
    let config = dir.join("config.toml");
    fs::write(
        &config,
        r#"project = "helena"
experiment_name = "fixture"
sample_rate = 1024
clip_duration_seconds = 1.0

[source_data]
type = "tabular"
path = "manifest.json"
alignment = "paired"

[target_audio]
path = "audio"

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
max_steps = 1
seed = 0

[generation]
temperature = 1.0
guidance_scale = 1.0
num_candidates = 1
"#,
    )
    .unwrap();

    fs::create_dir_all(dir.join("source")).unwrap();
    fs::create_dir_all(dir.join("audio")).unwrap();
    fs::write(dir.join("source/a.json"), b"[1.0, 2.0]").unwrap();
    fs::write(dir.join("source/b.json"), b"[3.0, 4.0]").unwrap();
    fs::write(
        dir.join("manifest.json"),
        r#"{
  "dataset_id": "fixture",
  "version": "0.1.0",
  "source_type": "tabular",
  "paired_audio": true,
  "sample_rate": 1024,
  "items": [
    { "id": "a", "source_path": "source/a.json", "audio_path": "audio/a.wav", "duration_seconds": 1.0 },
    { "id": "b", "source_path": "source/b.json", "audio_path": "audio/b.wav", "duration_seconds": 1.0 }
  ]
}"#,
    )
    .unwrap();
    let ramp: Vec<f32> = (0..1024).map(|i| (i as f32 / 1024.0) - 0.5).collect();
    write_wav_at(&dir.join("audio/a.wav"), 1024, &ramp);
    write_wav_at(&dir.join("audio/b.wav"), 1024, &ramp);
    config
}

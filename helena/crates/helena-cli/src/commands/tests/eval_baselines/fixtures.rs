use super::*;

pub(super) fn single_item_baseline_fixture(dir: &Path) -> PathBuf {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, "mlp");
    fs::create_dir_all(dir.join("source")).unwrap();
    fs::create_dir_all(dir.join("audio")).unwrap();
    fs::write(dir.join("source/a.json"), b"[1.0, 2.0]").unwrap();
    write_wav(&dir.join("audio/a.wav"), &[0.0, 0.1, 0.2, 0.3]);
    fs::write(
        dir.join("manifest.json"),
        r#"{
  "dataset_id": "fixture",
  "version": "0.1.0",
  "source_type": "tabular",
  "paired_audio": true,
  "sample_rate": 8,
  "items": [
    { "id": "a", "source_path": "source/a.json", "audio_path": "audio/a.wav", "duration_seconds": 1.0 }
  ]
}"#,
    )
    .unwrap();
    config
}

pub(super) fn nearest_neighbor_fixture(dir: &Path) -> PathBuf {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, "mlp");
    fs::create_dir_all(dir.join("source")).unwrap();
    fs::create_dir_all(dir.join("audio")).unwrap();
    fs::write(dir.join("source/a.json"), b"[0.0, 0.0]").unwrap();
    fs::write(dir.join("source/b.json"), b"[10.0, 0.0]").unwrap();
    fs::write(dir.join("source/c.json"), b"[1.0, 0.0]").unwrap();
    write_wav(&dir.join("audio/a.wav"), &[0.0, 0.1, 0.2, 0.3]);
    write_wav(&dir.join("audio/b.wav"), &[0.4, 0.5, 0.6, 0.7]);
    write_wav(&dir.join("audio/c.wav"), &[0.8, 0.9, 1.0, 1.1]);
    fs::write(
        dir.join("manifest.json"),
        r#"{
  "dataset_id": "fixture",
  "version": "0.1.0",
  "source_type": "tabular",
  "paired_audio": true,
  "sample_rate": 8,
  "items": [
    { "id": "a", "source_path": "source/a.json", "audio_path": "audio/a.wav", "duration_seconds": 1.0 },
    { "id": "b", "source_path": "source/b.json", "audio_path": "audio/b.wav", "duration_seconds": 1.0 },
    { "id": "c", "source_path": "source/c.json", "audio_path": "audio/c.wav", "duration_seconds": 1.0 }
  ]
}"#,
    )
    .unwrap();
    config
}

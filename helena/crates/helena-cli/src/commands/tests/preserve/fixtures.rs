use super::*;

pub(super) fn preserve_fixture(dir: &Path) -> PathBuf {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, "diffusion_mlp");
    fs::create_dir_all(dir.join("source")).unwrap();
    fs::create_dir_all(dir.join("audio")).unwrap();
    fs::write(dir.join("source/a.json"), b"[1.0, 2.0]").unwrap();
    fs::write(dir.join("source/b.json"), b"[3.0, 4.0]").unwrap();
    fs::write(dir.join("source/c.json"), b"[5.0, 1.0]").unwrap();
    fs::write(dir.join("source/d.json"), b"[2.0, 6.0]").unwrap();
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
    { "id": "c", "source_path": "source/c.json", "audio_path": "audio/c.wav", "duration_seconds": 1.0 },
    { "id": "d", "source_path": "source/d.json", "audio_path": "audio/d.wav", "duration_seconds": 1.0 }
  ]
}"#,
    )
    .unwrap();
    let clip = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7];
    for id in ["a", "b", "c", "d"] {
        write_wav(&dir.join(format!("audio/{id}.wav")), &clip);
    }
    config
}

pub(super) fn single_item_fixture(dir: &Path) -> PathBuf {
    let config = write_fixture_config_with_generator(dir, "tabular", "vector", 2, "diffusion_mlp");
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

use super::*;

#[test]
fn encode_audio_writes_latent_sidecars() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    write_wav(
        &dir.path().join("audio/a.wav"),
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7],
    );
    write_wav(&dir.path().join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    let out_dir = dir.path().join("latents");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::EncodeAudio(EncodeAudioArgs {
                config,
                manifest: None,
                root: None,
                out: out_dir.clone(),
            }),
        },
        &mut out,
    )
    .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["files"].as_array().unwrap().len(), 3);
    // Sidecars are named by their `SidecarKey` `Display` (`item{i}_win{j}`) now, not
    // the old zero-padded `{item:06}_{window:04}`.
    assert!(out_dir.join("item0_win0.latent.json").is_file());
    assert!(out_dir.join("item0_win1.latent.json").is_file());
    assert!(out_dir.join("item1_win0.latent.json").is_file());
}

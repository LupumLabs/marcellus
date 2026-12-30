use super::*;

#[test]
fn synth_acceptance_can_export_runtime_preview_wavs() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config(dir.path(), &active_rank, "audio/a.wav");
    let preview_out = dir.path().join("previews");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: Some(preview_out.clone()),
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(2).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let previews = report["preview_wavs"].as_array().unwrap();
    assert_eq!(previews.len(), 2);
    for value in previews {
        let wav = PathBuf::from(value.as_str().unwrap());
        assert!(wav.is_file(), "missing preview WAV {}", wav.display());
        assert!(wav.starts_with(&preview_out));
        let reader = hound::WavReader::open(&wav).unwrap();
        assert_eq!(reader.spec().sample_rate, 8);
        assert_eq!(reader.spec().channels, 1);
        assert!(reader.len() > 0);
    }
}

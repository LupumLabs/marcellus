use super::*;

#[test]
fn waveform_overfit_normalizes_training_target_rms() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.01, -0.01, 0.01, -0.01]);
    let out_dir = dir.path().join("waveform-overfit");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                heldout_windows: None,
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: Some(0.25),
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::Global,
                fourier_bands: 4,
                global_fourier_bands: 2,
                auto_decoder_latent_dim: None,
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: None,
                train_latent_fit_steps: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["target_normalization"]["mode"], "rms");
    assert!(
        (report["target_normalization"]["requested_rms"]
            .as_f64()
            .unwrap()
            - 0.25)
            .abs()
            < 1.0e-6
    );
    assert!(
        (report["target_normalization"]["training_rms_before"]
            .as_f64()
            .unwrap()
            - 0.01)
            .abs()
            < 1.0e-6
    );
    assert!((report["target_normalization"]["gain"].as_f64().unwrap() - 25.0).abs() < 1.0e-4);
    assert!((report["target"]["rms"].as_f64().unwrap() - 0.25).abs() < 1.0e-6);

    let mut reader = hound::WavReader::open(out_dir.join("target.wav")).unwrap();
    let samples = reader
        .samples::<i16>()
        .map(|sample| sample.map(|sample| f32::from(sample) / f32::from(i16::MAX)))
        .collect::<std::result::Result<Vec<_>, _>>()
        .unwrap();
    for (actual, expected) in samples.iter().zip([0.25, -0.25, 0.25, -0.25]) {
        assert!((actual - expected).abs() < 4.0e-5);
    }
}

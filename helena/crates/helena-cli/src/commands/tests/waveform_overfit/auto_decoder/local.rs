use super::*;

#[test]
fn waveform_overfit_auto_decoder_local_mode_reports_audits() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.2, 0.0, -0.2, 0.4, 0.0, -0.4, 0.0]);
    let out_dir = dir.path().join("waveform-auto-decoder-local");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir.clone(),
                max_windows: Some(std::num::NonZeroUsize::new(2).unwrap()),
                heldout_windows: None,
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::Local,
                fourier_bands: 4,
                global_fourier_bands: 2,
                auto_decoder_latent_dim: Some(std::num::NonZeroUsize::new(2).unwrap()),
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: None,
                train_latent_fit_steps: Some(std::num::NonZeroU64::new(1).unwrap()),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["model"]["coordinate_mode"], "local");
    assert_eq!(report["model"]["global_fourier_bands"], 0);
    assert_eq!(report["model"]["auto_decoder"]["latent_dim"], 2);
    assert_eq!(report["model"]["auto_decoder"]["train_latents"], 2);
    assert_eq!(report["model"]["auto_decoder"]["train_latent_fit_steps"], 1);
    let audits = report["auto_decoder_audits"].as_array().unwrap();
    let labels = audits
        .iter()
        .map(|audit| audit["label"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        labels,
        vec!["zero_latents", "permuted_latents", "train_latent_refit"]
    );
    assert_eq!(audits[2]["latent_fit"]["steps"], 1);
    assert!(out_dir.join("zero_latents_reconstruction.wav").is_file());
    assert!(
        out_dir
            .join("permuted_latents_reconstruction.wav")
            .is_file()
    );
    assert!(
        out_dir
            .join("train_latent_refit_reconstruction.wav")
            .is_file()
    );
}

#[test]
fn waveform_overfit_auto_decoder_local_mode_fits_heldout_latents() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.2, 0.0, -0.2, 0.4, 0.0, -0.4, 0.0]);
    let out_dir = dir.path().join("waveform-auto-decoder-local-heldout");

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
                heldout_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::Local,
                fourier_bands: 4,
                global_fourier_bands: 2,
                auto_decoder_latent_dim: Some(std::num::NonZeroUsize::new(2).unwrap()),
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: Some(std::num::NonZeroU64::new(1).unwrap()),
                train_latent_fit_steps: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["model"]["coordinate_mode"], "local");
    assert_eq!(report["model"]["global_fourier_bands"], 0);
    assert_eq!(report["windows"], 1);
    assert_eq!(report["heldout_windows"], 1);
    assert_eq!(report["evaluations"].as_array().unwrap().len(), 1);
    let audits = report["auto_decoder_audits"].as_array().unwrap();
    assert_eq!(audits.len(), 1);
    assert_eq!(audits[0]["label"], "zero_latents");
    assert!(out_dir.join("heldout_reconstruction.wav").is_file());
}

use super::super::*;

#[test]
fn waveform_overfit_rejects_heldout_without_typed_source_split() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let err = run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config: config.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: dir.path().join("global-heldout"),
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                heldout_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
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
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(
        err.to_string()
            .contains("held-out evaluation requires --coordinate-mode local or local-global"),
        "got {err:?}"
    );

    let err = run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("missing-split"),
                max_windows: None,
                heldout_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                train_frames_per_step: Some(std::num::NonZeroUsize::new(2).unwrap()),
                normalize_target_rms: None,
                backend: WaveformOverfitBackend::Cpu,
                hidden_dim: 16,
                hidden_layers: 1,
                coordinate_mode: WaveformOverfitCoordinateMode::LocalGlobal,
                fourier_bands: 4,
                global_fourier_bands: 2,
                auto_decoder_latent_dim: None,
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: None,
                train_latent_fit_steps: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(
        err.to_string()
            .contains("--heldout-windows requires --max-windows"),
        "got {err:?}"
    );
}

#[test]
fn waveform_overfit_local_mode_requires_auto_decoder() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let err = run(
        Cli {
            command: Command::WaveformOverfit(WaveformOverfitArgs {
                config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("local-no-latent"),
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
                auto_decoder_latent_dim: None,
                auto_decoder_latent_init_scale: 0.01,
                heldout_latent_fit_steps: None,
                train_latent_fit_steps: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(
        err.to_string()
            .contains("local coordinate mode requires --auto-decoder-latent-dim"),
        "got {err:?}"
    );
}

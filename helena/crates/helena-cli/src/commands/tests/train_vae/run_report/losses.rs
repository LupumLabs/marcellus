use super::*;

#[test]
fn train_vae_reports_time_domain_loss_and_component_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[time_domain_loss]\nwaveform_l1_weight = 0.5\n\n[diagnostics]\nobjective_components = \"every_step\"",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["time_domain_loss"]["waveform_l1_weight"], 0.5);
    let scalars = &report["loss_samples"][0]["scalars"];
    let waveform_l1 = scalars["vae.waveform_l1_loss"].as_f64().unwrap();
    assert!(
        waveform_l1.is_finite() && waveform_l1 > 0.0,
        "enabled waveform L1 scalar should contribute, got {waveform_l1}"
    );
}

#[test]
fn train_vae_reports_phase_loss_and_component_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[phase_loss]\ncomplex_stft_weight = 0.5\n\n[diagnostics]\nobjective_components = \"every_step\"",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["phase_loss"]["complex_stft_weight"], 0.5);
    let scalars = &report["loss_samples"][0]["scalars"];
    let complex_stft = scalars["vae.complex_stft_loss"].as_f64().unwrap();
    assert!(
        complex_stft.is_finite() && complex_stft > 0.0,
        "enabled complex-STFT scalar should contribute, got {complex_stft}"
    );
}

#[test]
fn train_vae_reports_frame_energy_variation_loss_and_component_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "beta = 0.0",
            "beta = 0.0\n\n[frame_energy_variation_loss]\nweight = 0.5\nrms_floor = 0.0002\n\n[diagnostics]\nobjective_components = \"every_step\"",
        ),
    )
    .unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.3, 0.2, 0.6, 0.5, 0.2, 0.1]);

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["frame_energy_variation_loss"]["weight"], 0.5);
    assert_eq!(report["frame_energy_variation_loss"]["rms_floor"], 0.0002);
    let value = report["loss_samples"][0]["scalars"]["vae.frame_energy_variation_loss"]
        .as_f64()
        .unwrap();
    assert!(value.is_finite() && value > 0.0);
    assert_eq!(
        report["loss_component_summary"]["frame_energy_variation_loss"]["first"],
        value
    );
}

#[test]
fn train_vae_reports_fine_detail_loss_and_component_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nwaveform_l1_weight = 0.5\n\n[diagnostics]\nobjective_components = \"every_step\"",
        )
        .replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.5\n\n[[vae.decoder.stages]]",
        );
    fs::write(&vae_config, text).unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);
    let out_dir = dir.path().join("vae-ckpt");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: out_dir,
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["fine_detail_loss"]["waveform_l1_weight"], 0.5);
    let scalars = &report["loss_samples"][0]["scalars"];
    let fine_detail = scalars["vae.fine_detail_waveform_l1_loss"]
        .as_f64()
        .unwrap();
    assert!(
        fine_detail.is_finite() && fine_detail > 0.0,
        "enabled fine-detail L1 scalar should contribute, got {fine_detail}"
    );
    let summary = &report["loss_component_summary"];
    assert_eq!(summary["samples"], 1);
    let fine_detail_summary = &summary["fine_detail_waveform_l1_loss"];
    assert_eq!(fine_detail_summary["samples"], 1);
    assert_eq!(fine_detail_summary["first"], fine_detail);
    assert_eq!(fine_detail_summary["last"], fine_detail);
}

#[test]
fn train_vae_reports_latent_skip_correction_loss_and_component_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nwaveform_l1_weight = 0.5\nlatent_skip_correction_l1_weight = 0.75\n\n[diagnostics]\nobjective_components = \"every_step\"",
        )
        .replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.5\n\n[vae.decoder.fine_detail_head]\ntype = \"bounded_latent_skip_mlp\"\nhidden = [8]\nmax_gain = 0.25\n\n[[vae.decoder.stages]]",
        );
    fs::write(&vae_config, text).unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(
        report["fine_detail_loss"]["latent_skip_correction_l1_weight"],
        0.75
    );
    let correction =
        report["loss_samples"][0]["scalars"]["vae.fine_detail_latent_skip_correction_l1_loss"]
            .as_f64()
            .unwrap();
    assert!(correction.is_finite() && correction > 0.0);
    assert_eq!(
        report["loss_component_summary"]["fine_detail_latent_skip_correction_l1_loss"]["first"],
        correction
    );
}

#[test]
fn train_vae_reports_frame_centered_latent_skip_correction() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace(
            "beta = 0.0",
            "beta = 0.0\n\n[fine_detail_loss]\nwaveform_l1_weight = 0.5\nlatent_skip_frame_centered_correction_l1_weight = 0.75\n\n[diagnostics]\nobjective_components = \"every_step\"",
        )
        .replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.5\n\n[vae.decoder.fine_detail_head]\ntype = \"bounded_latent_skip_mlp\"\nhidden = [8]\nmax_gain = 0.25\n\n[[vae.decoder.stages]]",
        );
    fs::write(&vae_config, text).unwrap();
    let audio = dir.path().join("audio/a.wav");
    fs::create_dir_all(audio.parent().unwrap()).unwrap();
    write_wav(&audio, &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7]);

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: dir.path().join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(
        report["fine_detail_loss"]["latent_skip_correction_l1_weight"],
        0.0
    );
    assert_eq!(
        report["fine_detail_loss"]["latent_skip_frame_centered_correction_l1_weight"],
        0.75
    );
    let centered = report["loss_samples"][0]["scalars"]
        ["vae.fine_detail_frame_centered_latent_skip_correction_l1_loss"]
        .as_f64()
        .unwrap();
    assert!(centered.is_finite() && centered > 0.0);
    assert_eq!(
        report["loss_component_summary"]["fine_detail_frame_centered_latent_skip_correction_l1_loss"]
            ["first"],
        centered
    );
}

use super::*;

#[test]
fn train_vae_reports_direct_waveform_fine_detail() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.25\n\n[[vae.decoder.stages]]",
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
    assert_eq!(
        report["vae"]["decoder_fine_detail"]["type"],
        "direct_waveform"
    );
    assert_eq!(report["vae"]["decoder_fine_detail"]["channels"], 1);
    assert_eq!(report["vae"]["decoder_fine_detail"]["samples_per_frame"], 2);
    assert_eq!(report["vae"]["decoder_fine_detail"]["max_abs"], 0.25);
}

#[test]
fn train_vae_reports_body_fine_detail_head() {
    let report = train_vae_fine_detail_head_report("body_mlp");
    assert_eq!(
        report["vae"]["decoder_fine_detail"]["type"],
        "direct_waveform"
    );
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "body_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
}

#[test]
fn train_vae_reports_latent_skip_fine_detail_head() {
    let report = train_vae_fine_detail_head_report("latent_skip_mlp");
    assert_eq!(
        report["vae"]["decoder_fine_detail"]["type"],
        "direct_waveform"
    );
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "latent_skip_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
}

#[test]
fn train_vae_reports_identity_latent_skip_fine_detail_head() {
    let report = train_vae_fine_detail_head_report("identity_latent_skip_mlp");
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "identity_latent_skip_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
}

#[test]
fn train_vae_reports_bounded_latent_skip_fine_detail_head() {
    let report = train_vae_fine_detail_head_report_with_gain("bounded_latent_skip_mlp", Some(0.25));
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "bounded_latent_skip_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["max_gain"], 0.25);
}

#[test]
fn train_vae_reports_bias_free_bounded_latent_skip_fine_detail_head() {
    let report = train_vae_fine_detail_head_report_with_gain(
        "bias_free_bounded_latent_skip_mlp",
        Some(0.25),
    );
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "bias_free_bounded_latent_skip_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["max_gain"], 0.25);
}

#[test]
fn train_vae_reports_phase_expanded_bounded_latent_skip_fine_detail_head() {
    let report = train_vae_fine_detail_head_report_with_gain(
        "phase_expanded_bounded_latent_skip_mlp",
        Some(0.25),
    );
    assert_eq!(
        report["vae"]["decoder_fine_detail_head"]["type"],
        "phase_expanded_bounded_latent_skip_mlp"
    );
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["hidden"][0], 8);
    assert_eq!(report["vae"]["decoder_fine_detail_head"]["max_gain"], 0.25);
}

fn train_vae_fine_detail_head_report(head_type: &str) -> serde_json::Value {
    train_vae_fine_detail_head_report_with_gain(head_type, None)
}

fn train_vae_fine_detail_head_report_with_gain(
    head_type: &str,
    max_gain: Option<f64>,
) -> serde_json::Value {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let max_gain = max_gain.map_or_else(String::new, |value| format!("max_gain = {value}\n"));
    let head = format!(
        "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 2\nmax_abs = 0.25\n\n[vae.decoder.fine_detail_head]\ntype = \"{head_type}\"\nhidden = [8]\n{max_gain}\n[[vae.decoder.stages]]"
    );
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config)
            .unwrap()
            .replace("\n[[vae.decoder.stages]]", &head),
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

    serde_json::from_slice(&out).unwrap()
}

#[test]
fn train_vae_reports_harmonic_source_fine_detail() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"harmonic_source\"\nchannels = 1\npartials = 2\nsamples_per_frame = 2\nfundamental_hz = 1.0\nstretch = 1.0\nmax_abs = 0.2\n\n[[vae.decoder.stages]]",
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
    assert_eq!(
        report["vae"]["decoder_fine_detail"]["type"],
        "harmonic_source"
    );
    assert_eq!(report["vae"]["decoder_fine_detail"]["channels"], 1);
    assert_eq!(report["vae"]["decoder_fine_detail"]["partials"], 2);
    assert_eq!(report["vae"]["decoder_fine_detail"]["samples_per_frame"], 2);
    assert_eq!(report["vae"]["decoder_fine_detail"]["fundamental_hz"], 1.0);
    assert_eq!(report["vae"]["decoder_fine_detail"]["stretch"], 1.0);
    assert_eq!(report["vae"]["decoder_fine_detail"]["max_abs"], 0.2);
}

#[test]
fn train_vae_reports_energy_envelope() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.energy_envelope]\ntype = \"per_channel\"\nchannels = 1\nmax_gain = 4.0\n\n[[vae.decoder.stages]]",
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
    assert_eq!(
        report["vae"]["decoder_energy_envelope"]["type"],
        "per_channel"
    );
    assert_eq!(report["vae"]["decoder_energy_envelope"]["channels"], 1);
    assert_eq!(report["vae"]["decoder_energy_envelope"]["max_gain"], 4.0);
}

#[test]
fn train_vae_reports_frame_energy_conditioning() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace("latent_dim = 2\nbands = 4", "latent_dim = 3\nbands = 4")
        .replace(
            "\n[vae.synth]",
            "\n[vae.conditioning]\ntype = \"frame_energy\"\nchannels = 1\n\n[vae.synth]",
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
    assert_eq!(report["vae"]["conditioning"]["type"], "frame_energy");
    assert_eq!(report["vae"]["conditioning"]["channels"], 1);
    assert_eq!(report["vae"]["latent_dim"], 2);
}

#[test]
fn train_vae_reports_frame_energy_film_conditioning() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config).unwrap().replace(
        "\n[vae.synth]",
        "\n[vae.conditioning]\ntype = \"frame_energy_film\"\nchannels = 1\n\n[vae.synth]",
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
    assert_eq!(report["vae"]["conditioning"]["type"], "frame_energy_film");
    assert_eq!(report["vae"]["conditioning"]["channels"], 1);
    assert_eq!(report["vae"]["latent_dim"], 2);
}

#[test]
fn train_vae_reports_frame_energy_body_film_conditioning() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config).unwrap().replace(
        "\n[vae.synth]",
        "\n[vae.conditioning]\ntype = \"frame_energy_body_film\"\nchannels = 1\n\n[vae.synth]",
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
    assert_eq!(
        report["vae"]["conditioning"]["type"],
        "frame_energy_body_film"
    );
    assert_eq!(report["vae"]["conditioning"]["channels"], 1);
    assert_eq!(report["vae"]["latent_dim"], 2);
}

use super::*;

#[test]
fn train_vae_rejects_mismatched_direct_waveform_fine_detail_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"direct_waveform\"\nchannels = 1\nsamples_per_frame = 4\nmax_abs = 0.25\n\n[[vae.decoder.stages]]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_vae_rejects_aliasing_harmonic_source_fine_detail_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.fine_detail]\ntype = \"harmonic_source\"\nchannels = 1\npartials = 8\nsamples_per_frame = 2\nfundamental_hz = 1.0\nstretch = 1.0\nmax_abs = 0.2\n\n[[vae.decoder.stages]]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_vae_rejects_mismatched_energy_envelope_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.energy_envelope]\ntype = \"per_channel\"\nchannels = 2\nmax_gain = 4.0\n\n[[vae.decoder.stages]]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_vae_rejects_mismatched_shape_and_level_channels_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[[vae.decoder.stages]]",
            "\n[vae.decoder.carrier]\ntype = \"shape_and_level\"\nchannels = 2\nmax_level = 0.25\n\n[[vae.decoder.stages]]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
    assert!(
        err.to_string()
            .contains("shape_and_level carrier channels 2 must equal synth channels 1")
    );
}

#[test]
fn train_vae_rejects_frame_energy_decoder_width_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "\n[vae.synth]",
            "\n[vae.conditioning]\ntype = \"frame_energy\"\nchannels = 1\n\n[vae.synth]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_vae_rejects_frame_energy_channel_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let text = fs::read_to_string(&vae_config)
        .unwrap()
        .replace("latent_dim = 2\nbands = 4", "latent_dim = 4\nbands = 4")
        .replace(
            "\n[vae.synth]",
            "\n[vae.conditioning]\ntype = \"frame_energy\"\nchannels = 2\n\n[vae.synth]",
        );
    fs::write(&vae_config, text).unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

use super::*;
use clap::Parser;

#[test]
fn train_vae_parses_wgpu_backend() {
    let cli = Cli::try_parse_from([
        "helena",
        "train-vae",
        "--config",
        "config.toml",
        "--vae-config",
        "vae.toml",
        "--audio",
        "audio.flac",
        "--out",
        "ckpt",
        "--backend",
        "wgpu",
    ])
    .unwrap();

    let Command::TrainVae(args) = cli.command else {
        panic!("expected train-vae command");
    };
    assert_eq!(args.backend, TrainVaeBackend::Wgpu);
}

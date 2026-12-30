use super::*;

#[test]
fn active_rank_parses_wgpu_backend_and_batch_size() {
    let cli = Cli::try_parse_from([
        "helena",
        "active-rank",
        "--config",
        "config.toml",
        "--checkpoint",
        "ckpt",
        "--recipe-hash",
        "sha256:test",
        "--audio",
        "audio.flac",
        "--out",
        "active-rank.json",
        "--backend",
        "wgpu",
        "--batch-size",
        "8",
    ])
    .unwrap();

    let Command::ActiveRank(args) = cli.command else {
        panic!("expected active-rank command");
    };
    assert_eq!(args.backend, ActiveRankBackend::Wgpu);
    assert_eq!(args.batch_size.get(), 8);
}

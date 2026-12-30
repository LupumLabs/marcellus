use super::*;
use clap::Parser;

#[test]
fn synth_acceptance_parses_wgpu_backend_and_batch_size() {
    let cli = Cli::try_parse_from([
        "helena",
        "synth-acceptance",
        "--checkpoint",
        "ckpt",
        "--recipe-hash",
        "sha256:test",
        "--acceptance-config",
        "acceptance.toml",
        "--preview-out",
        "previews",
        "--backend",
        "wgpu",
        "--batch-size",
        "8",
    ])
    .unwrap();

    let Command::SynthAcceptance(args) = cli.command else {
        panic!("expected synth-acceptance command");
    };
    assert_eq!(args.backend, VaeDecodeBackend::Wgpu);
    assert_eq!(args.batch_size.get(), 8);
    assert_eq!(args.preview_out, Some(PathBuf::from("previews")));
}

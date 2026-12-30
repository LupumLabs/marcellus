use helena::{AnyLatent, Latent, TokenGrid};

use super::*;

#[test]
fn invalid_eps_is_rejected_before_scanning() {
    let dir = tempfile::tempdir().unwrap();
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();
    fs::write(latents.join("item0_win0.latent.json"), b"not json").unwrap();

    let mut buf = Vec::new();
    let err = run(
        Cli {
            command: Command::FitStats(FitStatsArgs {
                latents,
                out: dir.path().join("normalization.json"),
                eps: Some(0.0),
            }),
        },
        &mut buf,
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)));
}

#[test]
fn empty_directory_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();

    let err = run_fit_stats(latents, dir.path().join("normalization.json")).unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)));
}

#[test]
fn token_sidecar_is_rejected_as_kind_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();
    let tokens = AnyLatent::from(Latent::<helena::Tokens>::new(
        TokenGrid::new(vec![vec![0u32, 1, 2]]).unwrap(),
        clock(),
    ));
    write_latent(&tokens, latents.join("item0_win0.latent.json")).unwrap();

    let err = run_fit_stats(latents, dir.path().join("normalization.json")).unwrap_err();
    assert!(matches!(err, helena::Error::KindMismatch { .. }));
}

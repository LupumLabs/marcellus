use helena::LatentNorm;

use super::*;

#[test]
fn fits_normalization_over_sidecars_and_persists_artifact() {
    let dir = tempfile::tempdir().unwrap();
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();
    write_continuous_sidecar(
        &latents,
        "item0_win0.latent.json",
        [2, 2],
        vec![0.0, 0.0, 2.0, 2.0],
    );
    write_continuous_sidecar(&latents, "item1_win0.latent.json", [1, 2], vec![4.0, 4.0]);
    fs::write(latents.join("notes.txt"), b"ignore me").unwrap();
    let out = dir.path().join("normalization.json");

    let report = run_fit_stats(latents.clone(), out.clone()).unwrap();
    assert_eq!(report["latent_dim"], 2);
    assert_eq!(report["sidecars"], 2);

    let norm: LatentNorm = serde_json::from_str(&fs::read_to_string(&out).unwrap()).unwrap();
    assert_eq!(norm.dim(), 2);
    assert_eq!(norm.mean(), &[2.0, 2.0]);
}

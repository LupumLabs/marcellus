use super::*;

// The seven `legacy_sidecar_without_*` back-fill tests are deleted. They exercised the
// old unversioned JSON walk: remove a field, then expect a serde default. Under the
// refoundation, VAE sidecars travel in a versioned `SidecarEnvelope`
// (`VAE_SIDECAR_SCHEMA`), and a pre-refoundation sidecar is explicitly not loadable.
// Additive schema-2 field migrations live at the `helena-model` sidecar boundary.

#[test]
fn save_vae_params_rejects_invalid_provenance() {
    // The public save helper fails closed at the write boundary rather than persisting a
    // sidecar a direct caller (not the already-validated trainer path) could corrupt.
    let device = helena_model::cpu_device();
    let (encoder, decoder, _) = tiny_config().try_init(&device).unwrap().into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let dir = tempfile::tempdir().unwrap();
    let r = recipe("a");

    let save = |config: &VaeConfig, beta: f64| {
        save_vae_params(
            dir.path(),
            &params,
            VaeCheckpointSaveSpec {
                config,
                beta,
                beta_schedule: VaeBetaSchedule::Constant,
                latent_spread: None,
                free_bits: None,
                logvar_clamp: None,
                run_id: "run",
                step: 0,
                recipe: &r,
            },
        )
    };
    assert!(
        save(&tiny_config(), f64::NAN).is_err(),
        "non-finite beta rejected"
    );
    assert!(
        save(&tiny_config(), -0.1).is_err(),
        "negative beta rejected"
    );
    let mut broken = tiny_config();
    broken.synth.hop = 4; // breaks the round-trip rate match
    assert!(
        save(&broken, 0.1).is_err(),
        "invariant-violating config rejected"
    );
    assert!(
        save(&tiny_config(), 0.1).is_ok(),
        "validated provenance accepted"
    );
}

#[test]
fn load_vae_rejects_recipe_mismatch() {
    let device = helena_model::cpu_device();
    let (trainer, _) = trained(0.0);
    let dir = tempfile::tempdir().unwrap();
    trainer
        .save_checkpoint(dir.path(), "run-5c", 20, &recipe("a"))
        .unwrap();
    // A checkpoint from a different recipe must fail closed before any weights load.
    assert!(load_vae(dir.path(), &recipe("b"), &device).is_err());
    assert!(load_vae(dir.path(), &recipe("a"), &device).is_ok());
}

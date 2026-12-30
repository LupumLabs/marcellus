use helena_model::VaeConfig;

use super::VaeConfigModel;

#[test]
fn reject_unknown_vae_keys_flags_a_typo() {
    let vae = serde_json::json!({
        "encoder": { "latent_dim": 2, "stages": [], "typo_field": 3 },
        "decoder": { "latent_dim": 2, "stages": [], "bands": 4 },
        "synth": { "sample_rate": 8 }
    });
    let err = VaeConfigModel::reference()
        .unwrap()
        .reject_unknown_keys(&vae)
        .unwrap_err();
    assert!(err.to_string().contains("typo_field"), "{err}");
}

#[test]
fn reject_unknown_vae_keys_flags_stage_typo() {
    let vae = serde_json::json!({
        "encoder": {
            "latent_dim": 2,
            "stages": [{ "out_channels": 4, "ratio": 2, "stride_typo": 2 }]
        },
        "decoder": { "latent_dim": 2, "stages": [], "bands": 4 },
        "synth": { "sample_rate": 8 }
    });
    let err = VaeConfigModel::reference()
        .unwrap()
        .reject_unknown_keys(&vae)
        .unwrap_err();

    assert!(err.to_string().contains("vae.encoder.stages[0]"), "{err}");
    assert!(err.to_string().contains("stride_typo"), "{err}");
}

#[test]
fn reject_unknown_vae_keys_accepts_known_fields() {
    let vae = serde_json::json!({
        "encoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 2 }] },
        "decoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 1 }], "bands": 4 },
        "synth": { "sample_rate": 8 }
    });
    VaeConfigModel::reference()
        .unwrap()
        .reject_unknown_keys(&vae)
        .expect("known fields pass");
}

#[test]
fn fill_defaults_supplies_omitted_optional_fields_but_not_required() {
    let mut vae = serde_json::json!({
        "encoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 2 }] },
        "decoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 1 }], "bands": 4 },
        "synth": { "sample_rate": 8 }
    });
    let model = VaeConfigModel::reference().unwrap();
    model.fill_defaults(&mut vae);

    assert!(
        vae["encoder"]["weight_normalization"].is_string()
            || vae["encoder"]["weight_normalization"].is_object()
    );
    assert!(vae["encoder"].get("base_channels").is_some());
    assert!(
        vae["encoder"]["stages"][0]
            .get("downsample_kernel_size")
            .is_some()
    );
    let config: VaeConfig = serde_json::from_value(vae).unwrap();
    assert_eq!(config.encoder.latent_dim, 2);
    assert_eq!(
        config.synth.excitation,
        helena_model::NoiseBandExcitation::Shared
    );
}

#[test]
fn synth_excitation_is_accepted_and_omitted_when_default() {
    let model = VaeConfigModel::reference().unwrap();
    let mut vae = serde_json::json!({
        "encoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 2 }] },
        "decoder": { "latent_dim": 2, "stages": [{ "out_channels": 4, "ratio": 1 }], "bands": 4 },
        "synth": { "sample_rate": 8, "excitation": "independent_per_band" }
    });
    model
        .reject_unknown_keys(&vae)
        .expect("excitation is a known synth field");
    model.fill_defaults(&mut vae);
    let cfg: VaeConfig = serde_json::from_value(vae).unwrap();
    assert_eq!(
        cfg.synth.excitation,
        helena_model::NoiseBandExcitation::IndependentPerBand
    );
}

use serde_json::json;

use super::from_config_via_spec;
use helena::Error;

#[test]
fn rejects_reserved_upstream_keys() {
    // These fields are resolved upstream and fixed last, so accepting them in
    // generator extras would mean accepting silently overwritten input.
    for key in ["latent_dim", "cond_dim", "learning_rate", "seed"] {
        let err =
            from_config_via_spec("diffusion_mlp", &[(key, json!(999))], 6, 3, 1e-3, 0).unwrap_err();
        assert!(matches!(err, Error::Validation(_)), "{key}: {err:?}");
        assert!(err.to_string().contains(key), "{key}: {err}");
    }
}

#[test]
fn unknown_kind_is_unsupported() {
    let err = from_config_via_spec("flow", &[], 4, 2, 1e-3, 0).unwrap_err();
    let msg = err.to_string();
    assert!(msg.contains("flow"), "{msg}");
    assert!(msg.contains("mlp") && msg.contains("diffusion"), "{msg}");
}

#[test]
fn malformed_hyperparam_is_validation_error() {
    let err =
        from_config_via_spec("mlp", &[("hidden_dim", json!("wide"))], 6, 3, 1e-3, 0).unwrap_err();
    assert!(
        matches!(err, Error::Validation(_)),
        "expected Validation, got {err:?}"
    );
}

#[test]
fn diffusion_rejects_semantically_invalid_unet() {
    let err = from_config_via_spec("diffusion", &[("channel_mults", json!([]))], 8, 4, 1e-3, 0)
        .unwrap_err();
    assert!(
        matches!(err, Error::Validation(_)),
        "expected Validation, got {err:?}"
    );
    assert!(err.to_string().contains("channel_mults"), "{err}");
}

#[test]
fn rejects_unknown_extra_key() {
    for kind in ["mlp", "diffusion", "diffusion_mlp"] {
        let err =
            from_config_via_spec(kind, &[("hidden_dmi", json!(512))], 6, 3, 1e-3, 0).unwrap_err();
        assert!(matches!(err, Error::Validation(_)), "{kind}: {err:?}");
        assert!(err.to_string().contains("hidden_dmi"), "{kind}: {err}");
    }
}

#[test]
fn diffusion_rejects_inert_hidden_dim() {
    let err = from_config_via_spec("diffusion", &[("hidden_dim", json!(512))], 8, 4, 1e-3, 0)
        .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "{err:?}");
    assert!(err.to_string().contains("hidden_dim"), "{err}");

    for kind in ["mlp", "diffusion_mlp"] {
        assert!(
            from_config_via_spec(kind, &[("hidden_dim", json!(512))], 8, 4, 1e-3, 0).is_ok(),
            "{kind} should accept hidden_dim"
        );
    }
}

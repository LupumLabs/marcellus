use super::*;

#[test]
fn from_config_resolves_every_baseline_kind() {
    use serde_json::json;
    let cases = [
        (json!({"type": "vector", "latent_dim": 4}), "vector"),
        (json!({"type": "temporal", "latent_dim": 4}), "temporal"),
        (json!({"type": "scalar", "latent_dim": 1}), "scalar"),
        (
            json!({"type": "categorical", "latent_dim": 3, "num_classes": 3}),
            "categorical",
        ),
    ];
    for (value, kind) in cases {
        let enc = BuiltinEncoder::from_config(&encoder_spec(value)).unwrap();
        assert_eq!(enc.kind(), kind);
    }
}

#[test]
fn from_config_dispatches_encode() {
    let spec = encoder_spec(serde_json::json!({"type": "vector", "latent_dim": 2}));
    let enc = BuiltinEncoder::from_config(&spec).unwrap();
    let batch = SourceBatch::new(vec![Tensor::vector([1.0, 2.0]), Tensor::vector([3.0, 4.0])]);
    let g = enc.encode(&batch).unwrap();
    let g = g.global().unwrap();
    assert_eq!(g.tensor().shape(), &[2, 2]);
    assert_eq!(g.tensor().data(), &[1.0, 2.0, 3.0, 4.0]);
}

#[test]
fn categorical_requires_positive_num_classes() {
    let missing = encoder_spec(serde_json::json!({"type": "categorical", "latent_dim": 1}));
    assert!(BuiltinEncoder::from_config(&missing).is_err());
    let zero =
        encoder_spec(serde_json::json!({"type": "categorical", "latent_dim": 1, "num_classes": 0}));
    assert!(BuiltinEncoder::from_config(&zero).is_err());
}

#[test]
fn scalar_defaults_stats_and_rejects_zero_std() {
    let defaulted = encoder_spec(serde_json::json!({"type": "scalar", "latent_dim": 1}));
    let BuiltinEncoder::Scalar(s) = BuiltinEncoder::from_config(&defaulted).unwrap() else {
        panic!("expected scalar");
    };
    assert_eq!((s.mean(), s.std()), (0.0, 1.0));

    let zero_std = encoder_spec(serde_json::json!({"type": "scalar", "latent_dim": 1, "std": 0.0}));
    assert!(BuiltinEncoder::from_config(&zero_std).is_err());
}

#[test]
fn scalar_rejects_non_finite_and_mismatched_width() {
    let inf =
        encoder_spec(serde_json::json!({"type": "scalar", "latent_dim": 1, "mean": 1e39_f64}));
    assert!(BuiltinEncoder::from_config(&inf).is_err());

    let wide = encoder_spec(serde_json::json!({"type": "scalar", "latent_dim": 8}));
    assert!(BuiltinEncoder::from_config(&wide).is_err());
}

#[test]
fn categorical_rejects_latent_dim_mismatch() {
    let spec =
        encoder_spec(serde_json::json!({"type": "categorical", "latent_dim": 2, "num_classes": 3}));
    assert!(BuiltinEncoder::from_config(&spec).is_err());
}

#[test]
fn from_config_rejects_unknown_kind() {
    let spec = encoder_spec(serde_json::json!({"type": "temporal_transformer", "latent_dim": 8}));
    assert!(matches!(
        BuiltinEncoder::from_config(&spec),
        Err(Error::Unsupported(_))
    ));
}

#[test]
fn from_config_rejects_unknown_extra_key() {
    // A typo (`meam` for `mean`) must fail closed, not silently default.
    let typo = encoder_spec(serde_json::json!({"type": "scalar", "latent_dim": 1, "meam": 2.0}));
    let err = BuiltinEncoder::from_config(&typo).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "{err:?}");
    assert!(err.to_string().contains("meam"), "{err}");

    // The settingless encoders accept no `extra` at all.
    let stray = encoder_spec(serde_json::json!({"type": "vector", "latent_dim": 2, "depth": 3}));
    assert!(matches!(
        BuiltinEncoder::from_config(&stray),
        Err(Error::Validation(_))
    ));
}

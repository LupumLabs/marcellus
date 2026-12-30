use serde_json::json;

use super::from_config_via_spec;
use crate::BuiltinGenerator;

use super::super::{DEFAULT_HIDDEN_DIM, DEFAULT_TIME_DIM};

#[test]
fn mlp_resolves_with_injected_dims_and_default_hidden() {
    let g = from_config_via_spec("mlp", &[], 6, 3, 2e-3, 0).unwrap();
    let BuiltinGenerator::Mlp(t) = g else {
        panic!("expected Mlp, got {g:?}");
    };
    assert_eq!(t.latent_dim, 6);
    assert_eq!(t.cond_dim, 3);
    assert_eq!(t.hidden_dim, DEFAULT_HIDDEN_DIM);
    assert_eq!(t.learning_rate, 2e-3);
}

#[test]
fn mlp_honours_configured_hidden_dim() {
    let g = from_config_via_spec("mlp", &[("hidden_dim", json!(512))], 6, 3, 1e-3, 0).unwrap();
    let BuiltinGenerator::Mlp(t) = g else {
        panic!("expected Mlp");
    };
    assert_eq!(t.hidden_dim, 512);
}

#[test]
fn diffusion_resolves_unet_backbone_with_defaults() {
    let g = from_config_via_spec("diffusion", &[], 8, 4, 1e-3, 7).unwrap();
    let BuiltinGenerator::Diffusion { trainer, backbone } = g else {
        panic!("expected Diffusion");
    };

    assert_eq!(backbone.latent_dim, 8);
    assert_eq!(backbone.cond_dim, 4);
    assert_eq!(backbone.time_dim, DEFAULT_TIME_DIM);
    assert_eq!(backbone.base_channels, 32);
    assert_eq!(backbone.channel_mults, vec![1, 2, 4]);

    assert_eq!(trainer.latent_dim, 8);
    assert_eq!(trainer.cond_dim, 4);
    assert_eq!(trainer.time_dim, backbone.time_dim);
    assert_eq!(trainer.seed, 7);
    assert_eq!(trainer.learning_rate, 1e-3);
}

#[test]
fn diffusion_honours_unet_hyperparams_and_propagates_time_dim() {
    let g = from_config_via_spec(
        "diffusion",
        &[
            ("time_dim", json!(64)),
            ("base_channels", json!(48)),
            ("channel_mults", json!([1, 2])),
            ("temporal_dim", json!(16)),
        ],
        8,
        4,
        1e-3,
        0,
    )
    .unwrap();
    let BuiltinGenerator::Diffusion { trainer, backbone } = g else {
        panic!("expected Diffusion");
    };
    assert_eq!(backbone.time_dim, 64);
    assert_eq!(backbone.base_channels, 48);
    assert_eq!(backbone.channel_mults, vec![1, 2]);
    assert_eq!(backbone.temporal_dim, 16);
    assert_eq!(trainer.time_dim, 64);
}

#[test]
fn diffusion_mlp_resolves_with_defaults_and_seed() {
    let g = from_config_via_spec("diffusion_mlp", &[], 5, 2, 3e-4, 11).unwrap();
    let BuiltinGenerator::DiffusionMlp(t) = g else {
        panic!("expected DiffusionMlp");
    };
    assert_eq!(t.latent_dim, 5);
    assert_eq!(t.cond_dim, 2);
    assert_eq!(t.time_dim, DEFAULT_TIME_DIM);
    assert_eq!(t.hidden_dim, DEFAULT_HIDDEN_DIM);
    assert_eq!(t.seed, 11);
    assert_eq!(t.learning_rate, 3e-4);
}

#[test]
fn kind_round_trips() {
    for kind in ["mlp", "diffusion", "diffusion_mlp"] {
        let g = from_config_via_spec(kind, &[], 8, 4, 1e-3, 0).unwrap();
        assert_eq!(g.kind(), kind);
    }
}

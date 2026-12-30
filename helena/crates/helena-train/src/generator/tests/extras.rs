use serde_json::json;

use super::from_config_via_spec;
use crate::{BuiltinGenerator, DiffusionTrainerConfig};
use helena::Error;

fn diffusion_trainer(g: BuiltinGenerator) -> DiffusionTrainerConfig {
    match g {
        BuiltinGenerator::Diffusion { trainer, .. } => trainer,
        BuiltinGenerator::DiffusionMlp(trainer) => trainer,
        BuiltinGenerator::Mlp(_) => panic!("expected a diffusion variant"),
    }
}

#[test]
fn accepts_recognized_non_override_field() {
    // A real config field that is not one of the resolved overrides is applied.
    let g = from_config_via_spec(
        "diffusion_mlp",
        &[("cond_dropout_prob", json!(0.25))],
        5,
        2,
        1e-3,
        0,
    )
    .unwrap();
    let BuiltinGenerator::DiffusionMlp(t) = g else {
        panic!("expected DiffusionMlp");
    };
    assert_eq!(t.cond_dropout_prob, 0.25);
}

#[test]
fn diffusion_accepts_keys_across_both_bases() {
    let g = from_config_via_spec(
        "diffusion",
        &[
            ("base_channels", json!(48)),
            ("cond_dropout_prob", json!(0.2)),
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
    assert_eq!(backbone.base_channels, 48);
    assert_eq!(trainer.cond_dropout_prob, 0.2);
}

#[test]
fn diffusion_accepts_min_snr_gamma() {
    for kind in ["diffusion", "diffusion_mlp"] {
        let g =
            from_config_via_spec(kind, &[("min_snr_gamma", json!(5.0))], 8, 4, 1e-3, 0).unwrap();
        assert_eq!(diffusion_trainer(g).min_snr_gamma, Some(5.0));
    }
}

#[test]
fn diffusion_accepts_timestep_density() {
    for kind in ["diffusion", "diffusion_mlp"] {
        let g = from_config_via_spec(
            kind,
            &[("timestep_density", json!({"location": -0.5, "scale": 0.8}))],
            8,
            4,
            1e-3,
            0,
        )
        .unwrap();
        let density = diffusion_trainer(g)
            .timestep_density
            .expect("density present");
        assert_eq!((density.location(), density.scale()), (-0.5, 0.8));
    }
}

#[test]
fn diffusion_rejects_invalid_timestep_density() {
    let bad = from_config_via_spec(
        "diffusion",
        &[("timestep_density", json!({"location": 0.0, "scale": -1.0}))],
        8,
        4,
        1e-3,
        0,
    );
    assert!(matches!(bad, Err(Error::Validation(_))));
}

#[test]
fn diffusion_rejects_unknown_timestep_density_field() {
    let bad = from_config_via_spec(
        "diffusion",
        &[(
            "timestep_density",
            json!({"location": 0.0, "scale": 1.0, "scle": 0.2}),
        )],
        8,
        4,
        1e-3,
        0,
    );
    assert!(matches!(bad, Err(Error::Validation(_))));
}

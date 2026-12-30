use std::num::{NonZeroU64, NonZeroUsize};

use super::*;
use crate::commands::{WaveformOverfitArgs, WaveformOverfitBackend, WaveformOverfitCoordinateMode};

fn args() -> WaveformOverfitArgs {
    WaveformOverfitArgs {
        config: "config.toml".into(),
        audio: Vec::new(),
        manifest: None,
        root: None,
        out: "out".into(),
        backend: WaveformOverfitBackend::Cpu,
        max_windows: None,
        heldout_windows: None,
        coordinate_mode: WaveformOverfitCoordinateMode::Global,
        normalize_target_rms: None,
        hidden_dim: 32,
        hidden_layers: 2,
        fourier_bands: 8,
        global_fourier_bands: 0,
        train_frames_per_step: None,
        auto_decoder_latent_dim: None,
        auto_decoder_latent_init_scale: 0.01,
        heldout_latent_fit_steps: None,
        train_latent_fit_steps: None,
    }
}

#[test]
fn global_mlp_zeroes_global_fourier_bands() {
    let mut args = args();
    args.global_fourier_bands = 8;

    let plan = WaveformOverfitModePlan::new(&args).unwrap();

    let WaveformOverfitModePlan::Mlp(plan) = plan else {
        panic!("global mode without latent dim selects MLP");
    };
    assert_eq!(
        plan.coordinate_mode(),
        WaveformOverfitCoordinateMode::Global
    );
    assert_eq!(plan.global_fourier_bands(), 0);
}

#[test]
fn local_requires_auto_decoder_latents() {
    let mut args = args();
    args.coordinate_mode = WaveformOverfitCoordinateMode::Local;

    let err = WaveformOverfitModePlan::new(&args).unwrap_err();

    assert!(err.to_string().contains("--auto-decoder-latent-dim"));
}

#[test]
fn global_rejects_auto_decoder_latents() {
    let mut args = args();
    args.auto_decoder_latent_dim = NonZeroUsize::new(4);

    let err = WaveformOverfitModePlan::new(&args).unwrap_err();

    assert!(err.to_string().contains("--coordinate-mode local"));
}

#[test]
fn local_global_requires_global_bands() {
    let mut args = args();
    args.coordinate_mode = WaveformOverfitCoordinateMode::LocalGlobal;

    let err = WaveformOverfitModePlan::new(&args).unwrap_err();

    assert!(err.to_string().contains("--global-fourier-bands > 0"));
}

#[test]
fn latent_fit_options_require_auto_decoder_latents() {
    let mut args = args();
    args.heldout_latent_fit_steps = NonZeroU64::new(10);

    let err = WaveformOverfitModePlan::new(&args).unwrap_err();

    assert!(err.to_string().contains("--auto-decoder-latent-dim"));
}

#[test]
fn local_global_auto_decoder_carries_latent_dim_and_bands() {
    let mut args = args();
    args.coordinate_mode = WaveformOverfitCoordinateMode::LocalGlobal;
    args.global_fourier_bands = 5;
    args.auto_decoder_latent_dim = NonZeroUsize::new(4);

    let plan = WaveformOverfitModePlan::new(&args).unwrap();

    let WaveformOverfitModePlan::AutoDecoder(plan) = plan else {
        panic!("local-global with latent dim selects auto-decoder");
    };
    assert_eq!(plan.mode(), WaveformAutoDecoderCoordinateMode::LocalGlobal);
    assert_eq!(plan.latent_dim().get(), 4);
    assert_eq!(plan.global_fourier_bands(), 5);
}

use std::num::NonZeroUsize;
use std::path::PathBuf;

use helena::diffusion::{GuidanceInterval, GuidanceSchedule};
use helena::{GuidanceScale, Seed, SeedPolicy, Temperature};

use super::{GenerateControls, guidance_label};
use crate::commands::GenerateArgs;

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

fn args() -> GenerateArgs {
    GenerateArgs {
        config: PathBuf::new(),
        manifest: None,
        root: None,
        checkpoint: PathBuf::new(),
        out: PathBuf::new(),
        steps: None,
        seed: Some(7),
        duration: None,
        temperature: None,
        guidance_scale: None,
        guidance_schedule: None,
    }
}

#[test]
fn generate_controls_apply_defaults() {
    let default_guidance = GuidanceScale::new(1.5).unwrap();
    let default_temperature = Temperature::new(0.75).unwrap();

    let controls =
        GenerateControls::resolve(&args(), default_guidance, Some(default_temperature), "mlp")
            .unwrap();

    assert_eq!(controls.steps().get(), 16);
    assert_eq!(controls.guidance_schedule(), GuidanceSchedule::Constant);
    assert_eq!(controls.guidance_scale(), default_guidance);
    assert_eq!(
        controls.seed_policy(),
        SeedPolicy::Seeded {
            seed: Seed(7),
            temperature: default_temperature
        }
    );
}

#[test]
fn generate_controls_preserve_overrides() {
    let mut args = args();
    args.steps = Some(nonzero(5));
    args.seed = None;
    args.temperature = Some(0.25);
    args.guidance_scale = Some(2.0);
    args.guidance_schedule = Some(GuidanceSchedule::Monotone);

    let controls =
        GenerateControls::resolve(&args, GuidanceScale::NEUTRAL, None, "diffusion_mlp").unwrap();

    assert_eq!(controls.steps().get(), 5);
    assert_eq!(controls.guidance_schedule(), GuidanceSchedule::Monotone);
    assert_eq!(controls.guidance_scale().get(), 2.0);
    assert_eq!(
        controls.seed_policy(),
        SeedPolicy::Entropy {
            temperature: Temperature::new(0.25).unwrap()
        }
    );
}

#[test]
fn generate_controls_zero_temperature_is_deterministic() {
    let mut args = args();
    args.temperature = Some(0.0);

    let controls =
        GenerateControls::resolve(&args, GuidanceScale::NEUTRAL, None, "diffusion_mlp").unwrap();

    assert_eq!(controls.seed_policy(), SeedPolicy::Deterministic);
}

#[test]
fn generate_controls_reject_invalid_temperature() {
    let mut args = args();
    args.temperature = Some(f32::INFINITY);

    let error = GenerateControls::resolve(&args, GuidanceScale::NEUTRAL, None, "diffusion_mlp")
        .unwrap_err();

    assert!(error.to_string().contains("temperature must be finite"));
}

#[test]
fn generate_controls_reject_invalid_guidance_scale() {
    let mut args = args();
    args.guidance_scale = Some(-1.0);

    let error = GenerateControls::resolve(&args, GuidanceScale::NEUTRAL, None, "diffusion_mlp")
        .unwrap_err();

    assert!(error.to_string().contains("guidance_scale"));
}

#[test]
fn generate_controls_reject_scheduled_guidance_for_mlp() {
    let mut args = args();
    args.guidance_schedule = Some(GuidanceSchedule::Monotone);

    let error = GenerateControls::resolve(&args, GuidanceScale::NEUTRAL, None, "mlp").unwrap_err();

    assert!(error.to_string().contains("mlp baseline"));
}

#[test]
fn guidance_labels_match_report_vocabulary() {
    let interval = GuidanceSchedule::Interval(GuidanceInterval::new(0.25, 0.75).unwrap());

    assert_eq!(guidance_label(&GuidanceSchedule::Constant), "constant");
    assert_eq!(guidance_label(&GuidanceSchedule::Monotone), "monotone");
    assert_eq!(guidance_label(&interval), "interval:0.25,0.75");
}

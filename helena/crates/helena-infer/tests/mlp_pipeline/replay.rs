use helena::{GenerationParams, GuidanceScale, Seed, SeedPolicy, Temperature};

use super::*;

#[test]
fn seeded_generation_replays_from_recorded_artifact() {
    let pipeline = mean_pipeline();
    let source = source();
    let params = GenerationParams {
        duration: ClipDuration::new(0.1).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(7),
            temperature: Temperature::new(0.5).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    };

    let (pcm, artifact) = pipeline
        .generate_with_artifact(&source, &params, context("replay", "mean"))
        .unwrap();

    // The recorded call reconstructs the params losslessly.
    let replay_params = artifact.generation().params();
    assert_eq!(replay_params, params);
    assert!(artifact.generation().replayable());

    let (replayed, replay_artifact) = pipeline
        .generate_with_artifact(&source, &replay_params, context("replay", "mean"))
        .unwrap();
    assert_eq!(pcm, replayed);
    assert_eq!(artifact.source(), replay_artifact.source());

    // A different seed yields a different (still valid) waveform.
    let other = GenerationParams {
        seed: SeedPolicy::Seeded {
            seed: Seed(8),
            temperature: Temperature::new(0.5).unwrap(),
        },
        ..params
    };
    let (other_pcm, _) = pipeline
        .generate_with_artifact(&source, &other, context("replay", "mean"))
        .unwrap();
    assert_ne!(pcm, other_pcm);
}

use helena_infer::{read_latent, write_latent};

use super::*;

#[test]
fn exported_latent_redecodes_to_waveform_without_the_generator() {
    let pipeline = mean_pipeline();
    let source = source();
    let context = context("latent_export", "mean");
    let params = GenerationParams::deterministic(ClipDuration::new(0.1).unwrap());

    let run = pipeline.generate_run(&source, &params, context).unwrap();

    // `run.latent` is an `AnyLatent`; its `FrameSeq` payload serializes with an
    // explicit shape, so the sidecar is human-readable.
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("latent_export.json");
    write_latent(&run.latent, &path).unwrap();
    let json = std::fs::read_to_string(&path).unwrap();
    assert!(
        json.contains("\"shape\""),
        "continuous export records an explicit shape: {json}"
    );

    // The sidecar alone reconstructs the exact latent, and re-decoding it
    // reproduces the run's waveform without the generator (PRD §19.1).
    let reloaded = read_latent(&path).unwrap();
    assert_eq!(reloaded, run.latent);
    let latent = reloaded.downcast::<Continuous>().unwrap();
    let redecoded = pipeline.decoder.decode(&latent).unwrap();
    assert_eq!(run.pcm, redecoded);
}

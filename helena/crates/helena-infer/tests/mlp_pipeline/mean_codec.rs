use super::*;

#[test]
fn baseline_generator_runs_through_pipeline_to_waveform() {
    let pipeline = mean_pipeline();
    let source = source();
    let params = deterministic(0.1);
    let pcm = pipeline.generate(&source, &params).unwrap();

    assert_eq!(pcm.rate().get(), 16_000);
    assert_eq!(pcm.channels(), 1);
    // 0.1 s at 50 latent frames/second, one MeanCodec sample per frame.
    assert_eq!(pcm.frames(), 5);
    assert!(pcm.samples().iter().all(|s| s.abs() <= 1.0));

    let again = pipeline.generate(&source, &params).unwrap();
    assert_eq!(pcm, again);
}

use super::*;

#[test]
fn runtime_report_tracks_rtf_and_jitter() {
    let observations = [
        RuntimeObservation::new(nz_usize(100), 0.05).unwrap(),
        RuntimeObservation::new(nz_usize(100), 0.10).unwrap(),
    ];
    let report = RuntimePerformance::measure(nz_u32(1000), &observations).unwrap();
    assert_eq!(report.observation_count(), 2);
    assert_relative_eq!(report.total_audio_seconds(), 0.2);
    assert_relative_eq!(report.total_elapsed_seconds(), 0.15);
    assert_relative_eq!(report.aggregate_real_time_factor(), 0.75);
    assert_relative_eq!(report.mean_chunk_real_time_factor(), 0.75);
    assert_relative_eq!(report.max_chunk_real_time_factor(), 1.0);
    assert_relative_eq!(report.mean_elapsed_seconds(), 0.075);
    assert_relative_eq!(report.max_elapsed_seconds(), 0.10);
    assert_relative_eq!(report.elapsed_jitter_seconds(), 0.025);
    assert_relative_eq!(report.chunk_rtf_jitter(), 0.25);
}

#[test]
fn zero_elapsed_time_is_valid() {
    let observation = RuntimeObservation::new(nz_usize(1), 0.0).unwrap();
    let report = RuntimePerformance::measure(nz_u32(1), &[observation]).unwrap();
    assert_eq!(report.aggregate_real_time_factor(), 0.0);
}

#[test]
fn rejects_invalid_runtime_inputs() {
    assert!(matches!(
        RuntimeObservation::new(nz_usize(100), -0.1),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        RuntimeObservation::new(nz_usize(100), f64::INFINITY),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        RuntimePerformance::measure(nz_u32(1000), &[]),
        Err(Error::Validation(_))
    ));
}

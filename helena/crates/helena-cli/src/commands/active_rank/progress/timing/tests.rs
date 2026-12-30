use std::time::{Duration, Instant};

use super::ActiveRankProgressTimingState;

fn assert_approx_eq(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1.0e-9);
}

#[test]
fn completed_timings_require_all_phases() {
    let timings = ActiveRankProgressTimingState::default();

    let error = timings.completed().unwrap_err();

    assert!(
        error
            .to_string()
            .contains("runtime load timing was not recorded")
    );
}

#[test]
fn timings_record_phase_durations() {
    let started = Instant::now();
    let encoding_started = started + Duration::from_millis(100);
    let spectrum_started = started + Duration::from_millis(400);
    let finished = started + Duration::from_millis(900);
    let mut timings = ActiveRankProgressTimingState::default();

    timings.encoding_started(started, encoding_started);
    timings.spectrum_started(spectrum_started);
    timings.finished(started, finished);
    let completed = timings.completed().unwrap();

    assert_approx_eq(completed.runtime_load, 0.1);
    assert_approx_eq(completed.encode, 0.3);
    assert_approx_eq(completed.spectrum, 0.5);
    assert_approx_eq(completed.analysis, 0.9);
}

#[test]
fn completed_timings_reject_invalid_durations() {
    let timings = ActiveRankProgressTimingState {
        runtime_load_seconds: Some(f64::INFINITY),
        encode_seconds: Some(0.0),
        spectrum_seconds: Some(0.0),
        analysis_seconds: Some(0.0),
        ..ActiveRankProgressTimingState::default()
    };

    let error = timings.completed().unwrap_err();

    assert!(error.to_string().contains("finite and non-negative"));
}

use std::num::{NonZeroU32, NonZeroUsize};

use helena::eval::{ClusterBootstrap, WaveformQuality};
use helena::{ChannelLayout, Error, Pcm, SampleRate};

use super::{EvaluateAggregateAccumulator, EvaluatedFrameCounts};

fn bootstrap() -> ClusterBootstrap {
    ClusterBootstrap::new(NonZeroUsize::new(8).unwrap(), 0.9, 7).unwrap()
}

fn mono(samples: Vec<f32>) -> Pcm {
    Pcm::new(
        SampleRate::new(NonZeroU32::new(16_000).unwrap()),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap()
}

#[test]
fn finish_rejects_empty_aggregate() {
    let err = EvaluateAggregateAccumulator::standard()
        .finish(&bootstrap())
        .unwrap_err();

    assert!(matches!(err, Error::Validation(_)));
}

#[test]
fn finish_reports_means_over_recorded_items() {
    let first = WaveformQuality::measure(&mono(vec![0.5, -0.5])).unwrap();
    let second = WaveformQuality::measure(&mono(vec![1.0, 0.0, 0.0, 0.0])).unwrap();
    let mut aggregate = EvaluateAggregateAccumulator::standard();

    aggregate.record_item(&first, EvaluatedFrameCounts::new(2, 4).unwrap());
    aggregate.record_item(&second, EvaluatedFrameCounts::new(4, 2).unwrap());
    let report = aggregate.finish(&bootstrap()).unwrap();

    assert!(report.spectral.is_none());
    assert_eq!(report.mean_generated_rms, 0.5);
    assert_eq!(report.mean_generated_clipping_rate, 0.125);
    assert!((report.mean_generated_dc_offset_rms - 0.125).abs() < 1e-6);
    assert_eq!(report.generated_crest_factor.items_scored, 2);
    assert!((report.generated_crest_factor.mean.unwrap() - 1.5).abs() < 1e-6);
    assert_eq!(report.generated_zero_crossing_rate.items_scored, 2);
    assert!((report.generated_zero_crossing_rate.mean.unwrap() - 2.0 / 3.0).abs() < 1e-6);
    assert_eq!(
        report
            .generated_normalized_first_difference_rms
            .items_scored,
        2
    );
    assert!(
        (report
            .generated_normalized_first_difference_rms
            .mean
            .unwrap()
            - 5.0 / 3.0)
            .abs()
            < 1e-6
    );
    assert_eq!(report.mean_reference_coverage, 0.75);
    assert_eq!(report.mean_generated_coverage, 0.75);
}

#[test]
fn optional_means_report_their_own_denominators() {
    let defined = WaveformQuality::measure(&mono(vec![0.5, -0.5])).unwrap();
    let one_frame_silence = WaveformQuality::measure(&mono(vec![0.0])).unwrap();
    let mut aggregate = EvaluateAggregateAccumulator::standard();

    aggregate.record_item(&defined, EvaluatedFrameCounts::new(2, 2).unwrap());
    aggregate.record_item(&one_frame_silence, EvaluatedFrameCounts::new(1, 1).unwrap());
    let report = aggregate.finish(&bootstrap()).unwrap();

    assert_eq!(report.generated_crest_factor.items_scored, 1);
    assert_eq!(report.generated_crest_factor.mean, Some(1.0));
    assert_eq!(report.generated_zero_crossing_rate.items_scored, 1);
    assert_eq!(report.generated_zero_crossing_rate.mean, Some(1.0));
    assert_eq!(
        report
            .generated_normalized_first_difference_rms
            .items_scored,
        1
    );
    assert_eq!(
        report.generated_normalized_first_difference_rms.mean,
        Some(2.0)
    );
}

use std::num::{NonZeroU32, NonZeroUsize};

use helena::eval::ClusterBootstrap;
use helena::{ChannelLayout, Error, Pcm, SampleRate};

use super::*;

fn rate() -> SampleRate {
    SampleRate::new(NonZeroU32::new(16_000).unwrap())
}

fn bootstrap() -> ClusterBootstrap {
    ClusterBootstrap::new(NonZeroUsize::new(8).unwrap(), 0.9, 7).unwrap()
}

fn mono(samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(), ChannelLayout::Mono, samples).unwrap()
}

fn stereo(samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(), ChannelLayout::Stereo, samples).unwrap()
}

#[test]
fn rejects_channel_mismatch_before_scoring() {
    let mut aggregate = EvaluateAggregateAccumulator::standard();
    let err = score_evaluated_item(
        "item-1",
        &mono(vec![0.0]),
        &stereo(vec![0.0, 0.0]),
        NonZeroUsize::new(16).unwrap(),
        &mut aggregate,
    )
    .unwrap_err();

    assert!(matches!(err, Error::Validation(_)));
    assert!(aggregate.finish(&bootstrap()).is_err());
}

#[test]
fn reports_item_metrics_and_clamps_noise_window_to_generated_clip() {
    let mut aggregate = EvaluateAggregateAccumulator::standard();

    let report = score_evaluated_item(
        "item-1",
        &mono(vec![0.25, 0.25, 0.25, 0.25]),
        &mono(vec![0.5, -0.5]),
        NonZeroUsize::new(1024).unwrap(),
        &mut aggregate,
    )
    .unwrap();
    let aggregate = aggregate.finish(&bootstrap()).unwrap();

    assert_eq!(report.item_id, "item-1");
    assert_eq!(report.generated_frames, 2);
    assert_eq!(report.reference_frames, 4);
    assert_eq!(report.compared_frames, 2);
    assert_eq!(report.noise_window_frames, 2);
    assert!(report.spectral.is_none());
    assert_eq!(aggregate.mean_generated_rms, 0.5);
    assert_eq!(aggregate.mean_reference_coverage, 0.5);
    assert_eq!(aggregate.mean_generated_coverage, 1.0);
}

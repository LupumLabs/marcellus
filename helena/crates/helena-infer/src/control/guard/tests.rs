use proptest::prelude::*;

use super::*;

fn rate() -> SampleRate {
    SampleRate::try_from(16_000).unwrap()
}

fn window(start: u64, frames: u64) -> ObservationWindow {
    ObservationWindow::new(rate(), PcmPosition::new(start), Samples(frames)).unwrap()
}

fn mono(samples: &[f32]) -> Pcm {
    Pcm::new(rate(), ChannelLayout::Mono, samples.to_vec()).unwrap()
}

fn stereo(frames: &[[f32; 2]]) -> Pcm {
    Pcm::new(
        rate(),
        ChannelLayout::Stereo,
        frames.as_flattened().to_vec(),
    )
    .unwrap()
}

#[test]
fn cue_rejects_invalid_window_sizes_and_thresholds() {
    let region = window(4, 9);
    assert_eq!(
        ControlCueSpec::new(region, Samples(0), 0, 0.0),
        Err(ControlCueError::EmptyWindow)
    );
    for window_frames in [Samples(2), Samples(10)] {
        assert_eq!(
            ControlCueSpec::new(region, window_frames, 0, 0.0),
            Err(ControlCueError::UntiledRegion {
                region_frames: Samples(9),
                window_frames,
            })
        );
    }
    for threshold in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert_eq!(
            ControlCueSpec::new(region, Samples(3), 0, threshold),
            Err(ControlCueError::NonFiniteThreshold)
        );
    }
}

#[test]
fn cue_binding_checks_exact_rate_layout_and_editable_horizon() {
    let spec = ControlCueSpec::new(window(4, 8), Samples(2), 1, 0.0).unwrap();
    let latest = PcmPosition::new(12);
    let other_rate = SampleRate::try_from(16_001).unwrap();
    assert_eq!(
        spec.bind(other_rate, ChannelLayout::Stereo, latest)
            .unwrap_err(),
        ControlCueError::RateMismatch {
            expected: other_rate,
            actual: rate(),
        }
    );
    assert_eq!(
        spec.bind(rate(), ChannelLayout::Mono, latest).unwrap_err(),
        ControlCueError::ChannelOutOfRange {
            channel: 1,
            layout: ChannelLayout::Mono,
        }
    );
    assert_eq!(
        spec.bind(rate(), ChannelLayout::Stereo, PcmPosition::new(11))
            .unwrap_err(),
        ControlCueError::OutsideEditableHorizon {
            end: latest,
            latest: PcmPosition::new(11),
        }
    );
    let tracker = spec.bind(rate(), ChannelLayout::Stereo, latest).unwrap();
    assert_eq!(tracker.first_window_end(), PcmPosition::new(6));
    assert_eq!(tracker.status(), ControlCueStatus::Listening);
}

#[test]
fn cue_latches_first_qualifying_stereo_window_and_whole_push_receipt() {
    let mut tracker = ControlCueSpec::new(window(2, 6), Samples(2), 1, 0.5)
        .unwrap()
        .bind(rate(), ChannelLayout::Stereo, PcmPosition::new(9))
        .unwrap();
    tracker.observe(
        &stereo(&[[1.0, 1.0], [1.0, 1.0], [1.0, 0.75]]),
        PcmPosition::new(0),
        FramePosition::new(4),
    );
    assert_eq!(tracker.status(), ControlCueStatus::Listening);
    tracker.observe(&stereo(&[]), PcmPosition::new(3), FramePosition::new(8));
    assert_eq!(tracker.status(), ControlCueStatus::Listening);
    tracker.observe(
        &stereo(&[
            [1.0, -1.0],
            [-1.0, 0.75],
            [-1.0, 0.25],
            [1.0, 1.0],
            [1.0, 1.0],
            [1.0, 1.0],
        ]),
        PcmPosition::new(3),
        FramePosition::new(12),
    );
    let ControlCueStatus::Selected(cue) = tracker.status() else {
        panic!("expected the first qualifying window");
    };
    assert_eq!(cue.window(), window(4, 2));
    assert_eq!(cue.signed_mean(), 0.5);
    assert_eq!(cue.input_cut(), FramePosition::new(12));
    assert_eq!(cue.finalized_pcm(), PcmPosition::new(9));
    assert_eq!(tracker.first_window_end(), PcmPosition::new(4));

    tracker.observe(
        &stereo(&[[1.0, 1.0]]),
        PcmPosition::new(9),
        FramePosition::new(16),
    );
    assert_eq!(tracker.status(), ControlCueStatus::Selected(cue));
}

#[test]
fn cue_latches_no_match_after_signed_windows_finish() {
    let mut tracker = ControlCueSpec::new(window(1, 4), Samples(2), 0, 0.5)
        .unwrap()
        .bind(rate(), ChannelLayout::Mono, PcmPosition::new(7))
        .unwrap();
    tracker.observe(
        &mono(&[1.0, -1.0, -1.0, -2.0]),
        PcmPosition::new(0),
        FramePosition::new(4),
    );
    assert_eq!(tracker.status(), ControlCueStatus::Listening);
    tracker.observe(
        &mono(&[-2.0, 1.0, 1.0]),
        PcmPosition::new(4),
        FramePosition::new(8),
    );
    assert_eq!(tracker.status(), ControlCueStatus::NoMatch);
    tracker.observe(&mono(&[1.0]), PcmPosition::new(7), FramePosition::new(12));
    assert_eq!(tracker.status(), ControlCueStatus::NoMatch);
}

#[test]
fn cue_adds_samples_in_order_across_a_floating_point_cancellation() {
    let mut tracker = ControlCueSpec::new(window(0, 3), Samples(3), 0, 0.25)
        .unwrap()
        .bind(rate(), ChannelLayout::Mono, PcmPosition::new(3))
        .unwrap();
    tracker.observe(
        &mono(&[f32::MAX]),
        PcmPosition::new(0),
        FramePosition::new(1),
    );
    assert_eq!(tracker.status(), ControlCueStatus::Listening);
    tracker.observe(
        &mono(&[-f32::MAX, 1.0]),
        PcmPosition::new(1),
        FramePosition::new(2),
    );
    let ControlCueStatus::Selected(cue) = tracker.status() else {
        panic!("the ordered sum should meet the threshold");
    };
    assert_eq!(cue.signed_mean().to_bits(), (1.0_f64 / 3.0).to_bits());
}

proptest! {
    #[test]
    fn pcm_partitions_match_the_ordered_window_oracle(
        region_start in 0usize..=4,
        window_frames in 1usize..=4,
        windows in 1usize..=4,
        channel in 0usize..=1,
        threshold in -1.25f64..=1.25,
        frames in prop::collection::vec(prop::array::uniform2(-1.0f32..=1.0), 20),
        mut cuts in prop::collection::vec(0usize..=20, 0..20),
    ) {
        let region_frames = window_frames * windows;
        let region_end = region_start + region_frames;
        let region = window(region_start as u64, region_frames as u64);
        let spec = ControlCueSpec::new(region, Samples(window_frames as u64), channel, threshold).unwrap();
        let candidate = frames[region_start..region_end]
            .chunks_exact(window_frames)
            .enumerate()
            .find_map(|(index, samples)| {
                let sum = samples.iter().fold(0.0, |sum, frame| sum + f64::from(frame[channel]));
                let mean = sum / window_frames as f64;
                (mean >= threshold).then_some((region_start + index * window_frames, mean))
            });

        let mut tracker = spec.bind(rate(), ChannelLayout::Stereo, PcmPosition::new(20)).unwrap();
        let mut selected = None;
        cuts.extend([0, 20]);
        cuts.sort_unstable();
        for (index, bounds) in cuts.windows(2).enumerate() {
            let start = bounds[0];
            let end = bounds[1];
            let input_cut = FramePosition::new(index as u64 + 1);
            tracker.observe(&stereo(&frames[start..end]), PcmPosition::new(start as u64), input_cut);

            let expected = match candidate {
                Some((start, signed_mean)) if start + window_frames <= end => {
                    *selected.get_or_insert(ControlCueStatus::Selected(ControlCue {
                        window: window(start as u64, window_frames as u64),
                        signed_mean,
                        input_cut,
                        finalized_pcm: PcmPosition::new(end as u64),
                    }))
                }
                None if region_end <= end => ControlCueStatus::NoMatch,
                _ => ControlCueStatus::Listening,
            };
            let actual = tracker.status();
            prop_assert_eq!(actual, expected);
            if let (ControlCueStatus::Selected(actual), ControlCueStatus::Selected(expected)) = (actual, expected) {
                prop_assert_eq!(actual.signed_mean().to_bits(), expected.signed_mean().to_bits());
            }
        }
    }
}

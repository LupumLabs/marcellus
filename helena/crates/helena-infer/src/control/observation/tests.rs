use std::cell::{Cell, RefCell};
use std::num::{NonZeroU32, NonZeroUsize};
use std::time::Duration;

use helena::{
    AudioDecoder, ChannelLayout, Continuous, FramePosition, FrameSpan, Frames, Latent, Pcm,
    SampleRate, TimeBase,
};
use helena_model::{
    DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig,
    VaeConfig,
};
use proptest::prelude::*;

use super::*;
use crate::acceptance::DescriptorFrame;
use crate::control::{
    ControlInterpolation, ControlKnot, ControlPushRefusal, ControlTrajectoryLimits,
};

fn make_codec(block: u64, unit_upsample: bool, channels: usize) -> VaeCodec {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(
            4,
            if unit_upsample { 2 } else { 8 },
        )],
    )
    .with_in_channels(channels)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(
            4,
            if unit_upsample { 1 } else { 4 },
        )],
        4 * channels,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(channels)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    let device = helena_model::cpu_device();
    device.seed(211);
    VaeCodec::with_block(
        VaeConfig::new(encoder, decoder, synth)
            .try_init(&device)
            .unwrap(),
        device,
        Frames(block),
    )
    .unwrap()
}

fn runtime_limits() -> ControlRuntimeLimits {
    ControlRuntimeLimits::new(Frames(16), Frames(16), 32, 32, 256, Duration::from_secs(1)).unwrap()
}

fn limits() -> ControlObservationLimits {
    ControlObservationLimits::new(8, 128, 64).unwrap()
}

fn window(rate: SampleRate, start: u64, count: u64) -> ObservationWindow {
    ObservationWindow::new(rate, PcmPosition::new(start), Samples(count)).unwrap()
}

fn make_spec(clock: TimeBase, windows: &[(u64, u64)], dim: usize) -> ControlObservationSpec {
    ControlObservationSpec::new(
        clock,
        window(clock.sample_rate(), windows[0].0, windows[0].1),
        windows[1..]
            .iter()
            .map(|&(start, count)| window(clock.sample_rate(), start, count))
            .collect(),
        NonZeroUsize::new(dim).unwrap(),
        Samples(1),
        limits(),
    )
    .unwrap()
}

fn make_trajectory(clock: TimeBase, origin: u64, frames: u64, value: f32) -> ControlTrajectory {
    let mut knots = vec![ControlKnot::new(FramePosition::new(origin), [value])];
    for (offset, value) in [(2, -0.5), (4, 0.75)] {
        if offset < frames {
            knots.push(ControlKnot::new(
                FramePosition::new(origin + offset),
                [value],
            ));
        }
    }
    ControlTrajectory::new(
        FrameSpan::new(clock, FramePosition::new(origin), Frames(frames)).unwrap(),
        1,
        ControlInterpolation::Linear,
        knots,
        ControlTrajectoryLimits::new(8, 8, Frames(16), 16).unwrap(),
    )
    .unwrap()
}

fn make_surface() -> LatentControlSurface {
    LatentControlSurface::new([0.1, -0.2], vec![vec![1.0, 0.25]]).unwrap()
}

fn mean(pcm: &Pcm) -> f64 {
    pcm.samples()
        .iter()
        .map(|value| f64::from(*value))
        .sum::<f64>()
        / pcm.samples().len() as f64
}

#[derive(Default)]
struct RecordingDescriptor {
    inputs: RefCell<Vec<Pcm>>,
}

impl WaveformDescriptor for RecordingDescriptor {
    fn describe(&self, pcm: &Pcm) -> helena::Result<DescriptorFrame> {
        self.inputs.borrow_mut().push(pcm.clone());
        DescriptorFrame::new([mean(pcm)])
    }
}

struct FunctionDescriptor<F>(F);
impl<F: Fn(&Pcm) -> helena::Result<DescriptorFrame>> WaveformDescriptor for FunctionDescriptor<F> {
    fn describe(&self, pcm: &Pcm) -> helena::Result<DescriptorFrame> {
        (self.0)(pcm)
    }
}

fn bits(values: &[f32]) -> Vec<u32> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn check_offline_windows(channels: usize) {
    let surface = make_surface();
    for block in [1, 2, 3, 6] {
        let codec = make_codec(block, false, channels);
        let trajectory = make_trajectory(codec.time_base(), 0, 6, 0.25);
        let spec = make_spec(codec.time_base(), &[(1, 11), (17, 31)], 1);
        let descriptor = RecordingDescriptor::default();
        let full = codec
            .decode(&Latent::<Continuous>::new(
                surface
                    .project_path(&trajectory.render(FramePosition::new(0), Frames(6)).unwrap())
                    .unwrap(),
                codec.time_base(),
            ))
            .unwrap();
        let report = measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &spec,
            &descriptor,
        )
        .unwrap();
        assert_eq!(report.decoded_samples(), Samples(48));
        assert_eq!(report.input_span(), trajectory.span());
        assert_eq!(report.layout(), full.layout());
        assert_eq!(report.runtime_limits(), runtime_limits());
        assert!(std::ptr::eq(report.codec(), &codec));
        assert!(std::ptr::eq(report.surface(), &surface));
        assert!(std::ptr::eq(report.trajectory(), &trajectory));
        assert!(std::ptr::eq(report.descriptor(), &descriptor));
        assert!(std::ptr::eq(report.spec(), &spec));
        let inputs = descriptor.inputs.borrow();
        for (index, window) in spec.windows().iter().enumerate() {
            let first = window.start().get() as usize * channels;
            let last = window.end().get() as usize * channels;
            let expected = &full.samples()[first..last];
            assert_eq!(bits(inputs[index].samples()), bits(expected));
            assert_eq!(report.observations()[index].window(), *window);
            assert_eq!(
                report.observations()[index].values(),
                &[mean(&inputs[index])]
            );
        }
        assert_eq!(report.baseline().window(), spec.windows()[0]);
        assert_eq!(report.responses()[0].window_index(), 1);
        assert_eq!(
            report.responses()[0].delta(),
            &[mean(&inputs[1]) - mean(&inputs[0])]
        );
    }
}

#[test]
fn continuing_run_matches_independent_offline_windows_across_blocks_and_finish_tail() {
    check_offline_windows(1);
}

#[test]
fn accepted_stereo_interleaving_matches_offline_across_blocks_and_finish_tail() {
    check_offline_windows(2);
}

#[test]
fn first_empty_emission_and_finish_only_windows_are_measured_once() {
    let codec = make_codec(1, true, 1);
    let surface = make_surface();
    let trajectory = make_trajectory(codec.time_base(), 0, 1, 0.25);
    let spec = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
    let descriptor = RecordingDescriptor::default();
    let report = measure_control_response(
        &codec,
        &surface,
        &trajectory,
        runtime_limits(),
        &spec,
        &descriptor,
    )
    .unwrap();
    assert_eq!(report.decoded_samples(), Samples(2));
    assert_eq!(descriptor.inputs.borrow().len(), 2);
    assert!(
        descriptor
            .inputs
            .borrow()
            .iter()
            .all(|pcm| pcm.frames() == 1)
    );
}

#[test]
fn signed_fixture_keeps_positive_negative_and_exactly_unchanged_evidence() {
    let clock = TimeBase::of_samples(SampleRate::try_from(100).unwrap());
    let spec = make_spec(clock, &[(0, 2), (2, 2), (4, 2), (6, 2)], 1);
    let descriptor = RecordingDescriptor::default();
    let mut capture = WindowCapture::new(&spec, ChannelLayout::Mono, Samples(8));
    for samples in [vec![0.0], vec![0.0, 2.0, 2.0, -1.0], vec![-1.0, 0.0, 0.0]] {
        capture
            .feed(
                &Pcm::new(clock.sample_rate(), ChannelLayout::Mono, samples).unwrap(),
                &descriptor,
            )
            .unwrap();
    }
    let observations = capture.finish().unwrap();
    let responses = signed_responses(&observations).unwrap();
    assert_eq!(
        responses
            .iter()
            .map(|response| response.delta()[0])
            .collect::<Vec<_>>(),
        [2.0, -1.0, 0.0]
    );
    assert_eq!(responses[0].change(), DescriptorChange::DifferenceObserved);
    assert_eq!(responses[1].change(), DescriptorChange::DifferenceObserved);
    assert_eq!(responses[2].change(), DescriptorChange::ExactlyUnchanged);
}

#[test]
fn flat_descriptor_on_actual_run_is_explicitly_unresolved() {
    let codec = make_codec(1, true, 1);
    let surface = make_surface();
    let trajectory = make_trajectory(codec.time_base(), 0, 2, 0.25);
    let spec = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
    let descriptor = FunctionDescriptor(|_: &Pcm| DescriptorFrame::new([5.0]));
    let report = measure_control_response(
        &codec,
        &surface,
        &trajectory,
        runtime_limits(),
        &spec,
        &descriptor,
    )
    .unwrap();
    assert_eq!(report.decoded_samples(), Samples(4)); // Complete even after all windows.
    assert_eq!(report.responses()[0].delta(), &[0.0]);
    assert_eq!(
        report.responses()[0].change(),
        DescriptorChange::ExactlyUnchanged
    );
}

#[test]
fn window_constructor_and_spec_reject_incomplete_or_ambiguous_metadata() {
    let clock = TimeBase::of_samples(SampleRate::try_from(100).unwrap());
    let rate = clock.sample_rate();
    assert!(matches!(
        ObservationWindow::new(rate, PcmPosition::new(0), Samples(0)),
        Err(ControlObservationError::EmptyWindow)
    ));
    assert!(matches!(
        ObservationWindow::new(rate, PcmPosition::new(u64::MAX), Samples(1)),
        Err(ControlObservationError::WindowEndpointOverflow { .. })
    ));
    assert_eq!(window(rate, u64::MAX - 1, 1).end().get(), u64::MAX);
    let build = |responses, minimum| {
        ControlObservationSpec::new(
            clock,
            window(rate, 0, 2),
            responses,
            NonZeroUsize::new(1).unwrap(),
            minimum,
            limits(),
        )
    };
    assert!(matches!(
        build(vec![], Samples(1)),
        Err(ControlObservationError::MissingResponseWindows)
    ));
    assert!(matches!(
        build(vec![window(rate, 2, 2)], Samples(0)),
        Err(ControlObservationError::InvalidMinimumDuration)
    ));
    assert!(matches!(
        build(vec![window(rate, 2, 1)], Samples(2)),
        Err(ControlObservationError::InsufficientDuration { index: 1, .. })
    ));
    assert!(matches!(
        build(vec![window(rate, 1, 2)], Samples(1)),
        Err(ControlObservationError::WindowOrder { index: 1, .. })
    ));
    let foreign = SampleRate::try_from(200).unwrap();
    assert!(matches!(
        build(vec![window(foreign, 2, 2)], Samples(1)),
        Err(ControlObservationError::WindowRate { index: 1, .. })
    ));
}

#[test]
fn request_counts_and_descriptor_storage_are_checked_before_allocation() {
    let clock = TimeBase::of_samples(SampleRate::try_from(100).unwrap());
    let build = |dim, bounds| {
        ControlObservationSpec::new(
            clock,
            window(clock.sample_rate(), 0, 1),
            vec![window(clock.sample_rate(), 1, 1)],
            NonZeroUsize::new(dim).unwrap(),
            Samples(1),
            bounds,
        )
    };
    assert!(matches!(
        build(1, ControlObservationLimits::new(1, 1, 3).unwrap()),
        Err(ControlObservationError::ResourceLimit {
            resource: ControlObservationResource::Windows,
            actual: 2,
            maximum: 1
        })
    ));
    assert!(matches!(
        build(1, ControlObservationLimits::new(2, 1, 2).unwrap()),
        Err(ControlObservationError::ResourceLimit {
            resource: ControlObservationResource::DescriptorScalars,
            actual: 3,
            maximum: 2
        })
    ));
    assert!(matches!(
        build(usize::MAX, limits()),
        Err(ControlObservationError::ResourceOverflow {
            resource: ControlObservationResource::DescriptorScalars
        })
    ));
    for (windows, pcm, descriptors) in [
        (0, 1, 3),
        (usize::MAX, 1, 3),
        (2, usize::MAX, 3),
        (2, 1, usize::MAX),
    ] {
        assert!(ControlObservationLimits::new(windows, pcm, descriptors).is_err());
    }
}

#[test]
fn coverage_clock_origin_and_stereo_buffer_reject_before_decode_or_callback() {
    let calls = Cell::new(0);
    let descriptor = FunctionDescriptor(|_: &Pcm| {
        calls.set(calls.get() + 1);
        DescriptorFrame::new([0.0])
    });
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![2.0, 1.0]]).unwrap();
    let codec = make_codec(1, true, 1);
    let trajectory = make_trajectory(codec.time_base(), 0, 1, f32::MAX); // Execution would refuse projection.
    let outside = make_spec(codec.time_base(), &[(0, 1), (1, 2)], 1);
    assert!(matches!(
        measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &outside,
            &descriptor
        ),
        Err(ControlObservationError::OutsideHorizon { index: 1, .. })
    ));
    let foreign_clock = TimeBase::new(codec.time_base().sample_rate(), NonZeroU32::new(4).unwrap());
    let foreign = make_spec(foreign_clock, &[(0, 1), (1, 1)], 1);
    assert!(matches!(
        measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &foreign,
            &descriptor
        ),
        Err(ControlObservationError::ClockMismatch { .. })
    ));
    let shifted = make_trajectory(codec.time_base(), 1, 1, 0.0);
    let valid = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
    assert!(matches!(
        measure_control_response(
            &codec,
            &surface,
            &shifted,
            runtime_limits(),
            &valid,
            &descriptor
        ),
        Err(ControlObservationError::Origin { .. })
    ));
    assert!(codec.into_vae().is_ok());
    let stereo = make_codec(1, true, 2);
    let trajectory = make_trajectory(stereo.time_base(), 0, 1, 0.0);
    let tight = ControlObservationSpec::new(
        stereo.time_base(),
        window(stereo.time_base().sample_rate(), 0, 1),
        vec![window(stereo.time_base().sample_rate(), 1, 1)],
        NonZeroUsize::new(1).unwrap(),
        Samples(1),
        ControlObservationLimits::new(2, 1, 3).unwrap(),
    )
    .unwrap();
    assert!(matches!(
        measure_control_response(
            &stereo,
            &surface,
            &trajectory,
            runtime_limits(),
            &tight,
            &descriptor
        ),
        Err(ControlObservationError::ResourceLimit {
            resource: ControlObservationResource::WindowPcmScalars,
            actual: 2,
            maximum: 1
        })
    ));
    assert!(stereo.into_vae().is_ok());
    assert_eq!(calls.get(), 0);
}

#[test]
fn callback_width_failure_and_projection_refusal_retire_without_partial_report() {
    let surface = make_surface();
    for wrong_width in [true, false] {
        let codec = make_codec(1, true, 1);
        let trajectory = make_trajectory(codec.time_base(), 0, 1, 0.0);
        let spec = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
        let calls = Cell::new(0);
        let descriptor = FunctionDescriptor(|_: &Pcm| {
            calls.set(calls.get() + 1);
            if wrong_width {
                DescriptorFrame::new([0.0, 1.0])
            } else {
                Err(helena::Error::validation("descriptor fixture failure"))
            }
        });
        let error = measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &spec,
            &descriptor,
        )
        .err()
        .unwrap();
        if wrong_width {
            assert!(matches!(
                error,
                ControlObservationError::DescriptorWidth {
                    index: 0,
                    expected: 1,
                    actual: 2
                }
            ));
        } else {
            assert!(matches!(
                error,
                ControlObservationError::DescriptorFailure { index: 0, .. }
            ));
        }
        assert_eq!(calls.get(), 1);
        assert!(codec.into_vae().is_ok());
    }
    let codec = make_codec(1, true, 1);
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![2.0, 1.0]]).unwrap();
    let trajectory = make_trajectory(codec.time_base(), 0, 1, f32::MAX);
    let spec = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
    let descriptor = RecordingDescriptor::default();
    assert!(matches!(
        measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &spec,
            &descriptor
        ),
        Err(ControlObservationError::RuntimeRefused {
            reason: ControlPushRefusal::Projection(_),
            ..
        })
    ));
    assert!(descriptor.inputs.borrow().is_empty());
    assert!(codec.into_vae().is_ok());
}

#[test]
fn finite_extreme_descriptors_get_typed_signed_arithmetic_error() {
    let codec = make_codec(1, true, 1);
    let surface = make_surface();
    let trajectory = make_trajectory(codec.time_base(), 0, 1, 0.0);
    let spec = make_spec(codec.time_base(), &[(0, 1), (1, 1)], 1);
    let calls = Cell::new(0);
    let descriptor = FunctionDescriptor(|_: &Pcm| {
        let value = if calls.get() == 0 { f64::MAX } else { f64::MIN };
        calls.set(calls.get() + 1);
        DescriptorFrame::new([value])
    });
    assert!(matches!(
        measure_control_response(
            &codec,
            &surface,
            &trajectory,
            runtime_limits(),
            &spec,
            &descriptor
        ),
        Err(ControlObservationError::ResponseArithmetic {
            index: 1,
            coordinate: 0
        })
    ));
    assert_eq!(calls.get(), 2);
    assert!(codec.into_vae().is_ok());
}

proptest! {
    #[test]
    fn pcm_partitions_preserve_full_window_values_and_signed_response(
        values in prop::collection::vec(-100.0f32..100.0, 20),
        mut cuts in prop::collection::vec(0usize..=20, 0..20),
    ) {
        let clock = TimeBase::of_samples(SampleRate::try_from(100).unwrap());
        let spec = make_spec(clock, &[(1, 3), (8, 4), (15, 5)], 1);
        let descriptor = RecordingDescriptor::default();
        let mut capture = WindowCapture::new(&spec, ChannelLayout::Mono, Samples(20));
        cuts.extend([0, 20]); cuts.sort_unstable(); cuts.dedup();
        capture.feed(&Pcm::new(clock.sample_rate(), ChannelLayout::Mono, vec![]).unwrap(), &descriptor).unwrap();
        for bounds in cuts.windows(2) {
            capture.feed(&Pcm::new(clock.sample_rate(), ChannelLayout::Mono, values[bounds[0]..bounds[1]].to_vec()).unwrap(), &descriptor).unwrap();
        }
        let observations = capture.finish().unwrap();
        let mut expected = Vec::new();
        for (index, window) in spec.windows().iter().enumerate() {
            let samples = &values[window.start().get() as usize..window.end().get() as usize];
            prop_assert_eq!(bits(descriptor.inputs.borrow()[index].samples()), bits(samples));
            let value = samples.iter().map(|value| f64::from(*value)).sum::<f64>() / samples.len() as f64;
            prop_assert_eq!(observations[index].values(), &[value]); expected.push(value);
        }
        let responses = signed_responses(&observations).unwrap();
        for (index, response) in responses.iter().enumerate() {
            prop_assert_eq!(response.delta(), &[expected[index + 1] - expected[0]]);
        }
    }
}

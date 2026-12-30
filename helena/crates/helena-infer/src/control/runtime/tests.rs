use std::num::NonZeroU32;
use std::sync::Arc;
use std::time::Duration;

use helena::{AudioDecoder, Clocked, Continuous, Latent, Pcm, SampleRate, Samples, TimeBase};
use helena_model::{
    DecoderConfig, DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig, DecoderStageConfig,
    EncoderConfig, EncoderStageConfig, NoiseBandSynthConfig, VaeConditioningConfig, VaeConfig,
};

use super::*;
use crate::control::{
    ControlInterpolation, ControlKnot, ControlTrajectoryError, ControlTrajectoryLimits,
};
use crate::vae::StreamFault;

fn config(unit_upsample: bool) -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        if unit_upsample {
            vec![EncoderStageConfig::new(4, 2)]
        } else {
            vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)]
        },
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        if unit_upsample {
            vec![DecoderStageConfig::new(4, 1)]
        } else {
            vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)]
        },
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn codec_from(config: VaeConfig, block: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(181);
    VaeCodec::with_block(config.try_init(&device).unwrap(), device, Frames(block)).unwrap()
}

fn make_codec(block: u64) -> VaeCodec {
    codec_from(config(false), block)
}

fn surface() -> LatentControlSurface {
    LatentControlSurface::with_axis_gains(
        [0.1, -0.1],
        vec![vec![1.0, 0.5], vec![-0.25, 0.75]],
        [0.5, 1.5],
    )
    .unwrap()
}

fn limits() -> ControlRuntimeLimits {
    ControlRuntimeLimits::new(
        Frames(32),
        Frames(128),
        256,
        256,
        512,
        Duration::from_millis(50),
    )
    .unwrap()
}

fn with_resource_limit(resource: ControlRuntimeResource, maximum: u64) -> ControlRuntimeLimits {
    let limit = limits();
    ControlRuntimeLimits::new(
        if resource == ControlRuntimeResource::BlockFrames {
            Frames(maximum)
        } else {
            limit.max_block_frames()
        },
        if resource == ControlRuntimeResource::HorizonFrames {
            Frames(maximum)
        } else {
            limit.max_horizon_frames()
        },
        if resource == ControlRuntimeResource::ControlScalars {
            maximum as usize
        } else {
            limit.max_control_scalars()
        },
        if resource == ControlRuntimeResource::LatentScalars {
            maximum as usize
        } else {
            limit.max_latent_scalars()
        },
        if resource == ControlRuntimeResource::OutputSamples {
            maximum as usize
        } else {
            limit.max_output_samples()
        },
        limit.max_algorithmic_latency(),
    )
    .unwrap()
}

fn with_latency_limit(maximum: Duration) -> ControlRuntimeLimits {
    let limit = limits();
    ControlRuntimeLimits::new(
        limit.max_block_frames(),
        limit.max_horizon_frames(),
        limit.max_control_scalars(),
        limit.max_latent_scalars(),
        limit.max_output_samples(),
        maximum,
    )
    .unwrap()
}

fn plan(
    clock: TimeBase,
    origin: u64,
    frames: u64,
    dim: usize,
    interpolation: ControlInterpolation,
    knots: Vec<ControlKnot>,
) -> ControlTrajectory {
    ControlTrajectory::new(
        FrameSpan::new(clock, FramePosition::new(origin), Frames(frames)).unwrap(),
        dim,
        interpolation,
        knots,
        ControlTrajectoryLimits::new(8, 32, Frames(128), 256).unwrap(),
    )
    .unwrap()
}

fn flat_plan(codec: &VaeCodec, frames: u64) -> ControlTrajectory {
    plan(
        codec.time_base(),
        0,
        frames,
        2,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.25, -0.5])],
    )
}

fn assert_pcm_bits(actual: &Pcm, expected: &Pcm) {
    assert_eq!(actual.rate(), expected.rate());
    assert_eq!(actual.layout(), expected.layout());
    assert_eq!(actual.frames(), expected.frames());
    assert_eq!(
        actual
            .samples()
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>(),
        expected
            .samples()
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>()
    );
}

fn admitted_error(
    codec: VaeCodec,
    surface: &LatentControlSurface,
    trajectory: &ControlTrajectory,
    limits: ControlRuntimeLimits,
) -> ControlRuntimeError {
    let error = match ControlRuntime::new(&codec, surface, trajectory, limits) {
        Ok(_) => panic!("invalid control composition opened a stream"),
        Err(error) => error,
    };
    assert!(codec.into_vae().is_ok(), "rejection retained a model owner");
    error
}

#[test]
fn runtime_step_and_ramp_match_offline_projection_and_decode_bit_exactly() {
    let surface = surface();
    for interpolation in [ControlInterpolation::Hold, ControlInterpolation::Linear] {
        for block in [1, 2, 3, 6] {
            let codec = make_codec(block);
            let trajectory = plan(
                codec.time_base(),
                0,
                12,
                2,
                interpolation,
                vec![
                    ControlKnot::new(FramePosition::new(0), [-0.5, 0.25]),
                    ControlKnot::new(FramePosition::new(3), [0.5, -0.25]),
                    ControlKnot::new(FramePosition::new(8), [-0.25, 0.5]),
                ],
            );
            let full_controls = trajectory
                .render(FramePosition::new(0), Frames(12))
                .unwrap();
            let offline = codec
                .decode(&Latent::<Continuous>::new(
                    surface.project_path(&full_controls).unwrap(),
                    codec.time_base(),
                ))
                .unwrap();
            let mut session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
            assert!(session.decoder.is_incremental());
            assert_eq!(session.spec(), codec.spec());
            assert_eq!(session.span(), trajectory.span());
            assert_eq!(session.limits(), limits());
            let mut outputs = Vec::new();
            for start in (0..12).step_by(block as usize) {
                let (next, consumed, pcm) = session.push().into_result().unwrap();
                assert_eq!(consumed.time_base(), codec.time_base());
                assert_eq!(consumed.start(), FramePosition::new(start));
                assert_eq!(consumed.end(), FramePosition::new(start + block));
                assert_eq!(consumed.frames(), Frames(block));
                assert_eq!(next.position(), consumed.end());
                assert_eq!(next.remaining(), Frames(12 - start - block));
                outputs.push(pcm);
                session = next;
            }
            outputs.push(session.finish().unwrap());
            assert_pcm_bits(&PcmBlock::concat(outputs).unwrap(), &offline);
        }
    }
}

#[test]
fn continuous_motif_returns_with_carrier_phase_and_keeps_the_live_seam() {
    let motif = [[0.7, -0.3], [-0.4, 0.6], [0.1, 0.2]];
    let block = Frames(motif.len() as u64);
    let config = config(false);
    let noise_period = config.synth.noise_len;
    let hop = config.synth.hop;
    let codec = codec_from(config, block.get());
    let clock = codec.time_base();
    let motif_samples = clock.samples(block).unwrap().get() as usize;
    let phase_return = (1..=noise_period)
        .find(|count| (count * motif_samples).is_multiple_of(noise_period))
        .unwrap();
    assert_eq!((motif_samples, phase_return), (24, 8));

    let surface = surface();
    let render = |repeat_count| {
        let frame_count = repeat_count * motif.len();
        let frames = Frames(frame_count as u64);
        let axes = surface.control_dim();
        let knots = (0..frame_count)
            .map(|position| {
                ControlKnot::new(
                    FramePosition::new(position as u64),
                    motif[position % motif.len()],
                )
            })
            .collect();
        let trajectory = ControlTrajectory::new(
            FrameSpan::new(clock, FramePosition::new(0), frames).unwrap(),
            axes,
            ControlInterpolation::Hold,
            knots,
            ControlTrajectoryLimits::new(
                frame_count,
                axes * frame_count,
                block,
                axes * motif.len(),
            )
            .unwrap(),
        )
        .unwrap();
        let mut session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
        let mut blocks = Vec::new();
        for _ in 0..repeat_count {
            let (next, _, pcm) = session.push().into_result().unwrap();
            blocks.push(pcm);
            session = next;
        }
        blocks.push(session.finish().unwrap());
        PcmBlock::concat(blocks).unwrap()
    };
    let bits = |samples: &[f32]| {
        samples
            .iter()
            .map(|sample| sample.to_bits())
            .collect::<Vec<_>>()
    };
    let after_warmup = 16;
    let end_of_return = after_warmup + phase_return + 1;
    // Keep a successor beyond the return motif so its last hop is a live seam.
    let continuous = render(end_of_return + 1);
    let samples_at = |repetition| {
        let start = repetition * motif_samples;
        bits(&continuous.samples()[start..start + motif_samples])
    };
    let reference = samples_at(after_warmup);
    for offset in 1..phase_return {
        assert_ne!(samples_at(after_warmup + offset), reference);
    }
    assert_eq!(samples_at(after_warmup + phase_return), reference);

    let stopped = render(end_of_return);
    let end = end_of_return * motif_samples;
    let held_start = end - hop;
    assert_eq!(
        bits(&stopped.samples()[..held_start]),
        bits(&continuous.samples()[..held_start])
    );
    assert_ne!(
        bits(&stopped.samples()[held_start..]),
        bits(&continuous.samples()[held_start..end])
    );
}

#[test]
fn cached_runtime_forgets_projected_prefix_at_phase_sensitive_live_cut() {
    let config = config(false);
    let hop = config.synth.hop;
    assert_eq!(config.synth.channels, 1);
    assert_eq!(config.decoder.kernel_size, 3);
    assert_eq!(config.decoder.dilations, [1]);
    assert!(
        config
            .decoder
            .stages
            .iter()
            .map(|stage| stage.ratio)
            .eq([2, 2])
    );

    let block = 2;
    let evaluated_pushes = 11;
    let horizon = Frames(((evaluated_pushes + 1) * block) as u64);
    let codec = codec_from(config, block as u64);
    let clock = codec.time_base();
    let block_samples = clock.samples(Frames(block as u64)).unwrap().get() as usize;
    assert_eq!(block_samples, block * 4 * hop);

    let surface = surface();
    let common_from = 3;
    let probe_start = 10;
    let probe_end = 14;
    let bits = |values: &[f32]| {
        values
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>()
    };
    let first_prefix = [0.75, -0.25];
    let trajectories = [
        (first_prefix, true),
        ([-0.625, 0.875], true),
        (first_prefix, false),
    ]
    .map(|(prefix, include_probe)| {
        let mut knots = vec![
            ControlKnot::new(FramePosition::new(0), prefix),
            ControlKnot::new(FramePosition::new(common_from as u64), [0.0, 0.0]),
        ];
        if include_probe {
            knots.extend([
                ControlKnot::new(FramePosition::new(probe_start), [0.375, 0.0]),
                ControlKnot::new(FramePosition::new(12), [0.0, -0.625]),
                ControlKnot::new(FramePosition::new(probe_end), [0.0, 0.0]),
            ]);
        }
        plan(
            clock,
            0,
            horizon.get(),
            surface.control_dim(),
            ControlInterpolation::Hold,
            knots,
        )
    });
    let [left, right] = [&trajectories[0], &trajectories[1]].map(|trajectory| {
        let controls = trajectory.render(FramePosition::new(0), horizon).unwrap();
        bits(surface.project_path(&controls).unwrap().values())
    });
    let split = common_from * surface.latent_dim();
    assert_ne!(&left[..split], &right[..split]);
    assert_eq!(&left[split..], &right[split..]);

    // A three-tap convolution adds two frames at its input rate. Each sub-pixel
    // upsampler doubles the first common index after that convolution. Each residual
    // adds two at the new rate. Its pointwise mix and the output head add no context.
    let stem = common_from + 2;
    let first_stage = 2 * (stem + 2) + 2;
    let second_upsample = 2 * (first_stage + 2);
    let short_cut = second_upsample * hop;
    // From this hop onward, both the current and successor amplitudes agree.
    let cut = (second_upsample + 2) * hop;

    let [left, right, neutral] = trajectories.each_ref().map(|trajectory| {
        let mut session = ControlRuntime::new(&codec, &surface, trajectory, limits()).unwrap();
        assert!(session.decoder.is_incremental());
        let mut samples = Vec::new();
        for accepted in 1..=evaluated_pushes {
            let (next, consumed, pcm) = session.push().into_result().unwrap();
            assert_eq!(consumed.end().get(), (accepted * block) as u64);
            let finalized = accepted * block_samples - hop;
            assert_eq!(next.finalized_pcm_position().get(), finalized as u64);
            samples.extend(pcm.pcm().samples().iter().map(|sample| sample.to_bits()));
            assert_eq!(samples.len(), finalized);
            session = next;
        }
        samples
    });
    assert_ne!(
        &left[..common_from * 4 * hop],
        &right[..common_from * 4 * hop]
    );
    assert_ne!(&left[short_cut..cut], &right[short_cut..cut]);
    assert_eq!(&left[cut..], &right[cut..]);

    let probe_pcm_start = clock.samples(Frames(probe_start)).unwrap().get() as usize;
    let probe_pcm_end = clock.samples(Frames(probe_end)).unwrap().get() as usize;
    let before_probe = probe_pcm_start - hop;
    assert_eq!(&left[..before_probe], &neutral[..before_probe]);
    assert!(
        left[probe_pcm_start..probe_pcm_end]
            .iter()
            .zip(&neutral[probe_pcm_start..probe_pcm_end])
            .any(|(&probed, &neutral)| {
                let probed = f32::from_bits(probed);
                let neutral = f32::from_bits(neutral);
                probed.is_finite() && neutral.is_finite() && probed != neutral
            })
    );
}

#[test]
fn runtime_first_empty_emission_has_a_consumed_input_receipt() {
    let codec = codec_from(config(true), 1);
    let surface = surface();
    let trajectory = flat_plan(&codec, 1);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let (session, consumed, pcm) = session.push().into_result().unwrap();
    assert_eq!(consumed, trajectory.span());
    assert_eq!(session.remaining(), Frames(0));
    assert_eq!(pcm.pcm().frames(), 0);
    let tail = session.finish().unwrap();
    assert_eq!(tail.pcm().frames(), 2);
    let offline = codec
        .decode(&Latent::new(
            surface
                .project_path(&trajectory.render(FramePosition::new(0), Frames(1)).unwrap())
                .unwrap(),
            codec.time_base(),
        ))
        .unwrap();
    assert_pcm_bits(tail.pcm(), &offline);
}

#[test]
fn runtime_exhaustion_refuses_unchanged_and_still_drains_the_tail() {
    let codec = make_codec(2);
    let surface = surface();
    let trajectory = flat_plan(&codec, 2);
    for inject_fault in [false, true] {
        let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
        let (mut session, consumed, first) = session.push().into_result().unwrap();
        assert_eq!(consumed, trajectory.span());
        if inject_fault {
            // Exhaustion must not enter this instrumented execution path.
            session.decoder.inject_failure(StreamFault::PcmCollection);
        }
        for _ in 0..2 {
            session = match session.push() {
                ControlPushOutcome::Refused {
                    session,
                    reason: ControlPushRefusal::Exhausted { position },
                } => {
                    assert_eq!(position, trajectory.span().end());
                    assert_eq!(session.position(), position);
                    assert_eq!(session.remaining(), Frames(0));
                    session
                }
                _ => panic!("exhaustion was not an unchanged preflight refusal"),
            };
        }
        if inject_fault {
            assert!(session.finish().is_err());
        } else {
            let tail = session.finish().unwrap();
            assert_eq!(tail.pcm().frames(), codec.vae().synth().hop());
            let controls = trajectory
                .render(consumed.start(), consumed.frames())
                .unwrap();
            let offline = codec
                .decode(&Latent::new(
                    surface.project_path(&controls).unwrap(),
                    codec.time_base(),
                ))
                .unwrap();
            assert_pcm_bits(&PcmBlock::concat([first, tail]).unwrap(), &offline);
        }
    }
}

#[test]
fn runtime_finish_before_push_is_empty_and_partial_finish_drains_only_accepted_prefix() {
    let codec = make_codec(2);
    let surface = surface();
    let trajectory = flat_plan(&codec, 8);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    assert_eq!(session.finish().unwrap().pcm().frames(), 0);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let (session, consumed, first) = session.push().into_result().unwrap();
    assert_eq!(session.remaining(), Frames(6));
    let prefix = trajectory
        .render(consumed.start(), consumed.frames())
        .unwrap();
    let offline = codec
        .decode(&Latent::new(
            surface.project_path(&prefix).unwrap(),
            codec.time_base(),
        ))
        .unwrap();
    assert_pcm_bits(
        &PcmBlock::concat([first, session.finish().unwrap()]).unwrap(),
        &offline,
    );
}

#[test]
fn runtime_projection_refusal_preserves_cursor_and_decoder_prefix() {
    let codec = make_codec(1);
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![2.0, 1.0]]).unwrap();
    let trajectory = plan(
        codec.time_base(),
        0,
        2,
        1,
        ControlInterpolation::Hold,
        vec![
            ControlKnot::new(FramePosition::new(0), [0.25]),
            ControlKnot::new(FramePosition::new(1), [f32::MAX]),
        ],
    );
    let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let (mut session, consumed, first) = session.push().into_result().unwrap();
    for _ in 0..2 {
        session = match session.push() {
            ControlPushOutcome::Refused {
                session,
                reason: ControlPushRefusal::Projection(_),
            } => {
                assert_eq!(session.position(), FramePosition::new(1));
                assert_eq!(session.remaining(), Frames(1));
                session
            }
            _ => panic!("invalid projection reached execution or advanced input"),
        };
    }
    let prefix = trajectory
        .render(consumed.start(), consumed.frames())
        .unwrap();
    let offline = codec
        .decode(&Latent::new(
            surface.project_path(&prefix).unwrap(),
            codec.time_base(),
        ))
        .unwrap();
    assert_pcm_bits(
        &PcmBlock::concat([first, session.finish().unwrap()]).unwrap(),
        &offline,
    );
}

#[test]
fn runtime_execution_failure_retires_the_entire_owner() {
    let surface = surface();
    for already_accepted in 0..3 {
        let codec = make_codec(1);
        let trajectory = flat_plan(&codec, 4);
        let mut session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
        for _ in 0..already_accepted {
            (session, _, _) = session.push().into_result().unwrap();
        }
        session.decoder.inject_failure(StreamFault::PcmCollection);
        let shared = codec.into_vae().err().expect("open runtime owns the model");
        let weak = Arc::downgrade(&shared);
        drop(shared);
        assert!(
            matches!(session.push(), ControlPushOutcome::Failed { cause: helena::Error::Validation(message) }
            if message == "injected stream failure at PcmCollection")
        );
        assert!(
            weak.upgrade().is_none(),
            "failure retained decoder authority"
        );
    }
}

#[test]
fn runtime_finish_failure_retires_the_entire_owner_without_tail() {
    let codec = make_codec(1);
    let surface = surface();
    let trajectory = flat_plan(&codec, 4);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let (mut session, _, _) = session.push().into_result().unwrap();
    session.decoder.inject_failure(StreamFault::PcmCollection);
    let shared = codec.into_vae().err().unwrap();
    let weak = Arc::downgrade(&shared);
    drop(shared);
    assert!(
        matches!(session.finish(), Err(helena::Error::Validation(message))
        if message == "injected stream failure at PcmCollection")
    );
    assert!(weak.upgrade().is_none());
}

#[test]
fn runtime_cancellation_by_drop_releases_state_and_preserves_other_owners() {
    let codec = make_codec(1);
    let surface = surface();
    let trajectory = flat_plan(&codec, 4);
    let abandoned = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let survivor = ControlRuntime::new(&codec, &surface, &trajectory, limits()).unwrap();
    let (abandoned, _, _) = abandoned.push().into_result().unwrap();
    drop(abandoned);
    let (survivor, consumed, first) = survivor.push().into_result().unwrap();
    let offline = codec
        .decode(&Latent::new(
            surface
                .project_path(
                    &trajectory
                        .render(consumed.start(), consumed.frames())
                        .unwrap(),
                )
                .unwrap(),
            codec.time_base(),
        ))
        .unwrap();
    let shared = codec.into_vae().err().unwrap();
    let weak = Arc::downgrade(&shared);
    drop(shared);
    assert_pcm_bits(
        &PcmBlock::concat([first, survivor.finish().unwrap()]).unwrap(),
        &offline,
    );
    assert!(
        weak.upgrade().is_none(),
        "finish retained the last model owner"
    );
}

#[test]
fn runtime_rejects_all_recompute_and_conditioned_configs_before_open() {
    let surface = surface();
    let mut cases = Vec::new();
    let mut fine = config(false);
    fine.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 1.0);
    cases.push((fine, "fine detail"));
    let mut energy = config(false);
    energy.decoder.energy_envelope = DecoderEnergyEnvelopeConfig::per_channel(1, 4.0);
    cases.push((energy, "energy envelopes"));
    for gain in [0.25, 0.5] {
        let mut attenuated = config(false);
        attenuated.decoder.noise_band_gain = gain;
        cases.push((attenuated, "non-unit noise-band gain"));
    }
    for conditioning in [
        VaeConditioningConfig::frame_energy(1),
        VaeConditioningConfig::frame_energy_film(1),
        VaeConditioningConfig::frame_energy_body_film(1),
    ] {
        let mut conditioned = config(false);
        conditioned.conditioning = conditioning;
        if matches!(conditioning, VaeConditioningConfig::FrameEnergy { .. }) {
            conditioned.decoder.latent_dim = 3;
        }
        cases.push((conditioned, "frame conditioning"));
    }
    for (config, expected) in cases {
        let codec = codec_from(config, 1);
        let trajectory = flat_plan(&codec, 4);
        assert!(
            matches!(admitted_error(codec, &surface, &trajectory, limits()),
            ControlRuntimeError::UnsupportedModel { feature } if feature == expected)
        );
    }
}

#[test]
fn runtime_rejects_wrong_clock_origin_width_and_partial_blocks_before_open() {
    let surface = surface();
    let codec = make_codec(2);
    let foreign_clock = TimeBase::new(
        SampleRate::try_from(32_000).unwrap(),
        NonZeroU32::new(16).unwrap(),
    );
    let trajectory = plan(
        foreign_clock,
        0,
        4,
        2,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.0, 0.0])],
    );
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, limits()),
        ControlRuntimeError::ClockMismatch { .. }
    ));
    let codec = make_codec(2);
    let trajectory = plan(
        codec.time_base(),
        7,
        4,
        2,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(7), [0.0, 0.0])],
    );
    assert!(
        matches!(admitted_error(codec, &surface, &trajectory, limits()), ControlRuntimeError::Origin { actual } if actual.get() == 7)
    );
    let codec = make_codec(2);
    let trajectory = plan(
        codec.time_base(),
        0,
        4,
        1,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.0])],
    );
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, limits()),
        ControlRuntimeError::ControlWidth {
            trajectory: 1,
            surface: 2
        }
    ));
    let codec = make_codec(2);
    let trajectory = flat_plan(&codec, 4);
    let wrong_surface =
        LatentControlSurface::new([0.0; 3], vec![vec![1.0; 3], vec![1.0; 3]]).unwrap();
    assert!(matches!(
        admitted_error(codec, &wrong_surface, &trajectory, limits()),
        ControlRuntimeError::LatentWidth {
            surface: 3,
            model: 2
        }
    ));
    let codec = make_codec(2);
    let trajectory = flat_plan(&codec, 3);
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, limits()),
        ControlRuntimeError::PartialBlock {
            frames: Frames(3),
            block: Frames(2)
        }
    ));
}

#[test]
fn runtime_admits_exact_latency_and_rejects_one_nanosecond_below_it() {
    let surface = surface();
    // Three latent frames at stride 8 / 16000 Hz = exactly 1.5 milliseconds.
    let codec = make_codec(2);
    let trajectory = flat_plan(&codec, 4);
    let at_limit = with_latency_limit(Duration::from_micros(1500));
    assert!(ControlRuntime::new(&codec, &surface, &trajectory, at_limit).is_ok());
    let below_limit = with_latency_limit(Duration::from_micros(1500) - Duration::from_nanos(1));
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, below_limit),
        ControlRuntimeError::LatencyLimit {
            samples: Samples(24),
            ..
        }
    ));
}

#[test]
fn runtime_single_block_output_limit_covers_the_initial_render_and_finish() {
    let codec = make_codec(1);
    let surface = surface();
    let trajectory = flat_plan(&codec, 1);
    let exact = with_resource_limit(ControlRuntimeResource::OutputSamples, 8);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, exact).unwrap();
    let (session, consumed, pcm) = session.push().into_result().unwrap();
    assert_eq!(consumed, trajectory.span());
    assert_eq!(pcm.pcm().samples().len(), 6);
    assert_eq!(session.finish().unwrap().pcm().samples().len(), 2);

    let below = with_resource_limit(ControlRuntimeResource::OutputSamples, 7);
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, below),
        ControlRuntimeError::ResourceLimit {
            resource: ControlRuntimeResource::OutputSamples,
            actual: 8,
            maximum: 7,
        }
    ));
}

#[test]
fn runtime_resource_admission_counts_temporary_output_and_trajectory_budget() {
    let surface = surface();
    for (resource, ceiling) in [
        (ControlRuntimeResource::BlockFrames, 1),
        (ControlRuntimeResource::HorizonFrames, 3),
        (ControlRuntimeResource::ControlScalars, 3),
        (ControlRuntimeResource::LatentScalars, 3),
        (ControlRuntimeResource::OutputSamples, 17),
    ] {
        let codec = make_codec(2);
        let trajectory = flat_plan(&codec, 4);
        let budget = with_resource_limit(resource, ceiling);
        assert!(
            matches!(admitted_error(codec, &surface, &trajectory, budget),
            ControlRuntimeError::ResourceLimit { resource: actual, .. } if actual == resource)
        );
    }
    let codec = make_codec(2);
    let trajectory = flat_plan(&codec, 4);
    // Two latent frames become eight amplitude frames; held frame yields 9 * hop2.
    let exact_output = with_resource_limit(ControlRuntimeResource::OutputSamples, 18);
    assert!(ControlRuntime::new(&codec, &surface, &trajectory, exact_output).is_ok());
    for render_limit in [
        ControlTrajectoryLimits::new(1, 2, Frames(1), 4).unwrap(),
        ControlTrajectoryLimits::new(1, 2, Frames(2), 3).unwrap(),
    ] {
        let codec = make_codec(2);
        let trajectory = ControlTrajectory::new(
            FrameSpan::new(codec.time_base(), FramePosition::new(0), Frames(4)).unwrap(),
            2,
            ControlInterpolation::Hold,
            vec![ControlKnot::new(FramePosition::new(0), [0.0, 0.0])],
            render_limit,
        )
        .unwrap();
        assert!(matches!(
            admitted_error(codec, &surface, &trajectory, limits()),
            ControlRuntimeError::Trajectory(ControlTrajectoryError::ResourceLimit { .. })
        ));
    }
}

#[test]
fn runtime_rejects_synthesis_workspace_exceeding_addressable_bytes() {
    let mut config = config(true);
    config.encoder.in_channels = 2;
    config.synth.channels = 2;
    config.decoder.bands = config.synth.bands * config.synth.channels;
    let max_f32_scalars = isize::MAX as usize / std::mem::size_of::<f32>();
    let max_envelope_block = max_f32_scalars / (config.decoder.bands * config.synth.hop);
    for (workspace, block) in [
        ("envelope", max_envelope_block + 1),
        ("padded noise tiles", max_envelope_block),
    ] {
        assert!(
            matches!(
                large_block_admission_error(config.clone(), block),
                ControlRuntimeError::ResourceOverflow {
                    resource: ControlRuntimeResource::DecoderCounter,
                }
            ),
            "{workspace} exceeds the host byte extent",
        );
    }
}

#[test]
fn runtime_rejects_unaddressable_decoder_activations_before_opening() {
    let mut config = config(true);
    config.decoder.base_channels = 512;
    // PCM and latent shapes fit, while the stem's element count overflows.
    let block = usize::MAX / config.decoder.base_channels + 1;
    assert!(matches!(
        large_block_admission_error(config, block),
        ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::DecoderCounter,
        }
    ));
}

fn large_block_admission_error(config: VaeConfig, block: usize) -> ControlRuntimeError {
    let codec = codec_from(config, block as u64);
    let frames = Frames(block as u64);
    let output_samples =
        codec.time_base().samples(frames).unwrap().get() as usize * codec.layout().channels();
    let surface = surface();
    let scalars = block * surface.control_dim();
    let trajectory = ControlTrajectory::new(
        FrameSpan::new(codec.time_base(), FramePosition::new(0), frames).unwrap(),
        surface.control_dim(),
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.0, 0.0])],
        ControlTrajectoryLimits::new(1, 2, frames, scalars).unwrap(),
    )
    .unwrap();
    let limits = ControlRuntimeLimits::new(
        frames,
        frames,
        scalars,
        block * surface.latent_dim(),
        output_samples,
        Duration::MAX,
    )
    .unwrap();
    admitted_error(codec, &surface, &trajectory, limits)
}

#[test]
fn runtime_rejects_counter_overflow_and_impossible_allocation_limits_without_execution() {
    let codec = make_codec(1);
    let surface = surface();
    let horizon = usize::MAX as u64;
    let trajectory = plan(
        codec.time_base(),
        0,
        horizon,
        2,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.0, 0.0])],
    );
    let budget = with_resource_limit(ControlRuntimeResource::HorizonFrames, horizon);
    assert!(matches!(
        admitted_error(codec, &surface, &trajectory, budget),
        ControlRuntimeError::ResourceOverflow {
            resource: ControlRuntimeResource::DecoderCounter
        }
    ));
    assert!(matches!(
        ControlRuntimeLimits::new(Frames(0), Frames(1), 0, 1, 1, Duration::from_secs(1)),
        Err(ControlRuntimeError::InvalidLimit {
            resource: ControlRuntimeResource::BlockFrames
        })
    ));
    assert!(matches!(
        ControlRuntimeLimits::new(Frames(1), Frames(0), 0, 1, 1, Duration::from_secs(1)),
        Err(ControlRuntimeError::InvalidLimit {
            resource: ControlRuntimeResource::HorizonFrames
        })
    ));
    for resource in [
        ControlRuntimeResource::ControlScalars,
        ControlRuntimeResource::LatentScalars,
        ControlRuntimeResource::OutputSamples,
    ] {
        let (controls, latents, outputs) = match resource {
            ControlRuntimeResource::ControlScalars => (usize::MAX, 1, 1),
            ControlRuntimeResource::LatentScalars => (0, usize::MAX, 1),
            ControlRuntimeResource::OutputSamples => (0, 1, usize::MAX),
            _ => unreachable!(),
        };
        assert!(
            matches!(ControlRuntimeLimits::new(Frames(1), Frames(1), controls, latents, outputs, Duration::from_secs(1)),
            Err(ControlRuntimeError::InvalidLimit { resource: actual }) if actual == resource)
        );
    }
    assert!(matches!(
        ControlRuntimeLimits::new(Frames(1), Frames(1), 0, 1, 1, Duration::ZERO),
        Err(ControlRuntimeError::InvalidLatencyLimit)
    ));
}

#[test]
fn runtime_zero_axis_surface_streams_its_mean_with_zero_control_budget() {
    let codec = make_codec(1);
    let surface = LatentControlSurface::new([0.1, -0.2], Vec::new()).unwrap();
    let trajectory = plan(
        codec.time_base(),
        0,
        2,
        0,
        ControlInterpolation::Linear,
        vec![ControlKnot::new(FramePosition::new(0), Vec::new())],
    );
    let budget = with_resource_limit(ControlRuntimeResource::ControlScalars, 0);
    let session = ControlRuntime::new(&codec, &surface, &trajectory, budget).unwrap();
    let (session, _, first) = session.push().into_result().unwrap();
    let (session, _, second) = session.push().into_result().unwrap();
    let offline = codec
        .decode(&Latent::new(
            surface
                .project_path(&trajectory.render(FramePosition::new(0), Frames(2)).unwrap())
                .unwrap(),
            codec.time_base(),
        ))
        .unwrap();
    assert_pcm_bits(
        &PcmBlock::concat([first, second, session.finish().unwrap()]).unwrap(),
        &offline,
    );
}

mod guarded;
mod wgpu;

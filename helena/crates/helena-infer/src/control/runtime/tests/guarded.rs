use helena::Tensor;

use super::*;
use crate::control::{
    ControlCueError, ControlCueSpec, ControlCueStatus, ObservationWindow, PcmPosition,
};

const HORIZON: u64 = 12;

pub(super) fn edit_plan(codec: &VaeCodec, frames: u64) -> ControlTrajectory {
    plan(
        codec.time_base(),
        0,
        frames,
        2,
        ControlInterpolation::Linear,
        vec![
            ControlKnot::new(FramePosition::new(0), [3.0, 0.5]),
            ControlKnot::new(FramePosition::new(3), [-2.0, 1.0]),
        ],
    )
}

pub(super) fn window(clock: TimeBase, start: u64, frames: u64) -> ObservationWindow {
    ObservationWindow::new(
        clock.sample_rate(),
        PcmPosition::new(start),
        Samples(frames),
    )
    .unwrap()
}

pub(super) fn decode_controls(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    controls: &Tensor,
) -> Pcm {
    codec
        .decode(&Latent::new(
            surface.project_path(controls).unwrap(),
            codec.time_base(),
        ))
        .unwrap()
}

pub(super) fn offline_release(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    release: &ControlTrajectory,
) -> Pcm {
    let controls = release
        .render(release.span().start(), release.span().frames())
        .unwrap();
    decode_controls(codec, surface, &controls)
}

pub(super) fn offline_edit(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    release: &ControlTrajectory,
    edit: &ControlTrajectory,
    input_cut: FramePosition,
    edit_start: FramePosition,
) -> Pcm {
    let prefix = release
        .render(FramePosition::new(0), Frames(input_cut.get()))
        .unwrap();
    let suffix = edit
        .render(
            edit_start,
            Frames(release.span().end().get() - input_cut.get()),
        )
        .unwrap();
    let span = release.span().frames().get() as usize;
    let controls = Tensor::new(
        [span, surface.control_dim()],
        [prefix.data(), suffix.data()].concat(),
    )
    .unwrap();
    decode_controls(codec, surface, &controls)
}

pub(super) fn signed_mean(pcm: &Pcm, window: ObservationWindow, channel: usize) -> f64 {
    let channels = pcm.layout().channels();
    let start = window.start().get() as usize * channels;
    let end = window.end().get() as usize * channels;
    pcm.samples()[start..end]
        .chunks_exact(channels)
        .map(|frame| f64::from(frame[channel]))
        .sum::<f64>()
        / window.frames().get() as f64
}

pub(super) struct ExpectedCue {
    pub(super) window: ObservationWindow,
    pub(super) mean: f64,
    pub(super) input_cut: FramePosition,
    pub(super) finalized_pcm: PcmPosition,
}

// Select from the complete offline release, then find the first decoder boundary
// at which that window would be finalized with at least one input block left.
pub(super) fn expected_cue(
    codec: &VaeCodec,
    release: &Pcm,
    region: ObservationWindow,
    window_frames: u64,
    channel: usize,
    threshold: f64,
) -> ExpectedCue {
    let clock = codec.time_base();
    let (window, mean) = (region.start().get()..region.end().get())
        .step_by(window_frames as usize)
        .map(|start| {
            let candidate = window(clock, start, window_frames);
            (candidate, signed_mean(release, candidate, channel))
        })
        .find(|(_, mean)| *mean >= threshold)
        .expect("a qualifying offline window");
    let stride = u64::from(clock.stride().get());
    let hop = codec.vae().synth().hop() as u64;
    let horizon = release.frames() as u64 / stride;
    let block = codec.spec().block().get();
    let input_cut = (block..horizon)
        .step_by(block as usize)
        .find(|cut| cut * stride - hop >= window.end().get())
        .expect("a qualifying window with a whole block left");
    ExpectedCue {
        window,
        mean,
        input_cut: FramePosition::new(input_cut),
        finalized_pcm: PcmPosition::new(input_cut * stride - hop),
    }
}

fn assert_selected(session: &ControlRuntime<'_>, expected: &ExpectedCue) {
    let Some(ControlCueStatus::Selected(cue)) = session.cue_status() else {
        panic!("the offline oracle predicted a cue at this cut");
    };
    assert_eq!(cue.window(), expected.window);
    assert_eq!(cue.signed_mean().to_bits(), expected.mean.to_bits());
    assert_eq!(cue.input_cut(), expected.input_cut);
    assert_eq!(cue.finalized_pcm(), expected.finalized_pcm);
}

pub(super) fn prefix(pcm: &Pcm, frames: PcmPosition) -> Pcm {
    let scalars = frames.get() as usize * pcm.layout().channels();
    Pcm::new(pcm.rate(), pcm.layout(), pcm.samples()[..scalars].to_vec()).unwrap()
}

fn finish(session: ControlRuntime<'_>, mut outputs: Vec<PcmBlock>, hop: usize) -> Pcm {
    let tail = session.finish().unwrap();
    assert_eq!(tail.pcm().frames(), hop);
    outputs.push(tail);
    PcmBlock::concat(outputs).unwrap()
}

#[test]
fn guarded_cached_output_matches_offline_relative_edit_and_preserves_the_finalized_prefix() {
    // In the first case the first push is empty and the first window straddles
    // emissions. In the second, three windows complete in one stereo emission.
    for (unit_upsample, block, channels, start, window_frames) in
        [(true, 1, 1, 1, 3), (false, 2, 2, 12, 5)]
    {
        let mut cfg = config(unit_upsample);
        cfg.encoder.in_channels = channels;
        cfg.decoder.bands = cfg.synth.bands * channels;
        cfg.synth.channels = channels;
        let codec = codec_from(cfg, block);
        let surface = surface();
        let release = flat_plan(&codec, HORIZON);
        let edit = edit_plan(&codec, HORIZON);
        let release_pcm = offline_release(&codec, &surface, &release);
        let clock = codec.time_base();
        let channel = channels - 1;
        let region = window(clock, start, 4 * window_frames);
        let threshold = if unit_upsample {
            signed_mean(&release_pcm, window(clock, start, window_frames), channel)
        } else {
            f64::MIN
        };
        let expected = expected_cue(
            &codec,
            &release_pcm,
            region,
            window_frames,
            channel,
            threshold,
        );
        let spec = ControlCueSpec::new(region, Samples(window_frames), channel, threshold).unwrap();
        let mut session =
            ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();

        assert!(session.decoder.is_incremental());
        assert!(matches!(
            session.cue_status(),
            Some(ControlCueStatus::Listening)
        ));
        assert_eq!(session.finalized_pcm_position(), PcmPosition::new(0));
        let stride = u64::from(clock.stride().get());
        let hop = codec.vae().synth().hop();
        let mut emitted = 0;
        let mut outputs = Vec::new();
        for start in (0..HORIZON).step_by(block as usize) {
            let end = start + block;
            let (next, consumed, pcm) = session.push().into_result().unwrap();
            assert_eq!(
                consumed,
                FrameSpan::new(clock, FramePosition::new(start), Frames(block)).unwrap()
            );
            assert_eq!(next.position(), FramePosition::new(end));
            let finalized = end * stride - hop as u64;
            assert_eq!(pcm.pcm().frames() as u64, finalized - emitted);
            assert_eq!(next.finalized_pcm_position(), PcmPosition::new(finalized));
            if next.position() >= expected.input_cut {
                assert_selected(&next, &expected);
            } else {
                assert!(matches!(
                    next.cue_status(),
                    Some(ControlCueStatus::Listening)
                ));
            }
            outputs.push(pcm);
            emitted = finalized;
            session = next;
        }
        let actual = finish(session, outputs, hop);
        let fixed = offline_edit(
            &codec,
            &surface,
            &release,
            &edit,
            expected.input_cut,
            FramePosition::new(0),
        );
        assert_pcm_bits(&actual, &fixed);
        assert_pcm_bits(
            &prefix(&actual, expected.finalized_pcm),
            &prefix(&release_pcm, expected.finalized_pcm),
        );
        assert!(
            actual
                .samples()
                .iter()
                .zip(release_pcm.samples())
                .any(|(actual, release)| actual.to_bits() != release.to_bits()),
            "the fixture needs an acoustically distinct edit to detect wrong continuation"
        );
    }
}

#[test]
fn later_qualifying_push_starts_the_edit_at_relative_frame_zero() {
    let block = 2;
    let horizon = 40;
    let codec = make_codec(block);
    let surface = surface();
    let release = flat_plan(&codec, horizon);
    let edit = edit_plan(&codec, horizon);
    let release_pcm = offline_release(&codec, &surface, &release);
    let clock = codec.time_base();
    let hop = codec.vae().synth().hop();
    let stride = u64::from(clock.stride().get());
    let width = block * stride;
    let first_emission = width - hop as u64;
    let editable_end = (horizon - block) * stride - hop as u64;

    // Each candidate spans two windows that complete on consecutive pushes.
    // Find a rising pair in offline PCM so the fixture needs no fixed output amplitudes.
    let (earlier, later, threshold) = (first_emission..=editable_end - 2 * width)
        .step_by(width as usize)
        .find_map(|start| {
            let earlier = window(clock, start, width);
            let later = window(clock, start + width, width);
            let threshold = signed_mean(&release_pcm, later, 0);
            (signed_mean(&release_pcm, earlier, 0) < threshold)
                .then_some((earlier, later, threshold))
        })
        .expect("the offline release should have a rising pair of window means");
    let region = window(clock, earlier.start().get(), 2 * width);
    let expected = expected_cue(&codec, &release_pcm, region, width, 0, threshold);
    let early_cut = FramePosition::new((earlier.end().get() + hop as u64) / stride);
    assert_eq!(expected.input_cut.get(), early_cut.get() + block);
    assert_eq!(expected.window, later);
    assert_eq!(expected.finalized_pcm, later.end());

    let spec = ControlCueSpec::new(region, Samples(width), 0, threshold).unwrap();
    let mut session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();
    let mut outputs = Vec::new();
    for end in (block..=horizon).step_by(block as usize) {
        let (next, consumed, pcm) = session.push().into_result().unwrap();
        assert_eq!(consumed.end(), FramePosition::new(end));
        if consumed.end() < expected.input_cut {
            assert!(matches!(
                next.cue_status(),
                Some(ControlCueStatus::Listening)
            ));
        } else {
            assert_selected(&next, &expected);
        }
        if consumed.end() == early_cut {
            assert_eq!(next.finalized_pcm_position(), earlier.end());
        }
        if consumed.end() == expected.input_cut {
            assert_eq!(
                consumed,
                FrameSpan::new(clock, early_cut, Frames(block)).unwrap()
            );
            assert_eq!(next.finalized_pcm_position(), later.end());
        }
        outputs.push(pcm);
        session = next;
    }

    let actual = finish(session, outputs, hop);
    let fixed = offline_edit(
        &codec,
        &surface,
        &release,
        &edit,
        expected.input_cut,
        FramePosition::new(0),
    );
    assert_pcm_bits(&actual, &fixed);
    assert_pcm_bits(
        &prefix(&actual, expected.finalized_pcm),
        &prefix(&release_pcm, expected.finalized_pcm),
    );

    let wrong_origin = offline_edit(
        &codec,
        &surface,
        &release,
        &edit,
        expected.input_cut,
        FramePosition::new(expected.input_cut.get() - early_cut.get()),
    );
    assert!(
        actual
            .samples()
            .iter()
            .zip(wrong_origin.samples())
            .any(|(actual, wrong)| actual.to_bits() != wrong.to_bits()),
        "starting at an offset from the missed window must change the edited waveform"
    );
}

#[test]
fn last_reachable_window_miss_keeps_the_release_and_its_finish_tail() {
    let codec = make_codec(2);
    let surface = surface();
    let release = flat_plan(&codec, HORIZON);
    let edit = edit_plan(&codec, HORIZON);
    let hop = codec.vae().synth().hop();
    let clock = codec.time_base();
    let last_reachable = clock.samples(Frames(HORIZON - 2)).unwrap().get() - hop as u64;
    let region = window(clock, last_reachable - 20, 20);
    let spec = ControlCueSpec::new(region, Samples(5), 0, f64::MAX).unwrap();
    let mut session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();

    let mut outputs = Vec::new();
    while session.remaining().get() > 0 {
        let (next, _, pcm) = session.push().into_result().unwrap();
        if next.finalized_pcm_position() < region.end() {
            assert!(matches!(
                next.cue_status(),
                Some(ControlCueStatus::Listening)
            ));
        } else {
            assert!(matches!(next.cue_status(), Some(ControlCueStatus::NoMatch)));
        }
        outputs.push(pcm);
        session = next;
    }
    assert_pcm_bits(
        &finish(session, outputs, hop),
        &offline_release(&codec, &surface, &release),
    );
}

#[test]
fn last_reachable_window_hit_edits_the_final_block_from_zero() {
    let block = 4;
    let codec = make_codec(block);
    let surface = surface();
    let release = flat_plan(&codec, HORIZON);
    let edit = edit_plan(&codec, block);
    let release_pcm = offline_release(&codec, &surface, &release);
    let clock = codec.time_base();
    let hop = codec.vae().synth().hop();
    let last_cut = FramePosition::new(HORIZON - block);
    let latest = clock.samples(Frames(last_cut.get())).unwrap().get() - hop as u64;
    let region = window(clock, latest - 5, 5);
    let threshold = signed_mean(&release_pcm, region, 0);
    let spec = ControlCueSpec::new(region, Samples(5), 0, threshold).unwrap();
    let expected = expected_cue(&codec, &release_pcm, region, 5, 0, threshold);
    assert_eq!(expected.input_cut, last_cut);
    assert_eq!(expected.finalized_pcm, PcmPosition::new(latest));
    let mut session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();
    let mut outputs = Vec::new();
    while session.position() < last_cut {
        assert_eq!(session.cue_status(), Some(ControlCueStatus::Listening));
        let (next, _, pcm) = session.push().into_result().unwrap();
        outputs.push(pcm);
        session = next;
    }
    assert_selected(&session, &expected);
    assert_eq!(session.remaining(), Frames(block));

    let (session, consumed, pcm) = session.push().into_result().unwrap();
    assert_eq!(
        consumed,
        FrameSpan::new(clock, last_cut, Frames(block)).unwrap()
    );
    assert_eq!(session.remaining(), Frames(0));
    outputs.push(pcm);
    let actual = finish(session, outputs, hop);
    assert_pcm_bits(
        &actual,
        &offline_edit(
            &codec,
            &surface,
            &release,
            &edit,
            last_cut,
            FramePosition::new(0),
        ),
    );
    assert_pcm_bits(
        &prefix(&actual, expected.finalized_pcm),
        &prefix(&release_pcm, expected.finalized_pcm),
    );
    assert!(
        actual
            .samples()
            .iter()
            .zip(release_pcm.samples())
            .any(|(edited, release)| edited.to_bits() != release.to_bits())
    );
}

#[test]
fn selected_edit_projection_refusal_preserves_cue_and_drainable_release() {
    let codec = make_codec(2);
    // The release leaves the extreme axis at zero. The selected edit overflows it.
    let surface =
        LatentControlSurface::new([0.1, -0.1], vec![vec![f32::MAX; 2], vec![-0.25, 0.75]]).unwrap();
    let release = plan(
        codec.time_base(),
        0,
        HORIZON,
        2,
        ControlInterpolation::Hold,
        vec![ControlKnot::new(FramePosition::new(0), [0.0, -0.5])],
    );
    let edit = edit_plan(&codec, HORIZON - 2);
    let release_pcm = offline_release(&codec, &surface, &release);
    let region = window(codec.time_base(), 0, 5);
    let expected = expected_cue(&codec, &release_pcm, region, 5, 0, f64::MIN);
    let spec = ControlCueSpec::new(region, Samples(5), 0, f64::MIN).unwrap();
    let session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();
    let (mut session, _, first) = session.push().into_result().unwrap();
    assert_selected(&session, &expected);
    let remaining = session.remaining();

    for _ in 0..2 {
        session = match session.push() {
            ControlPushOutcome::Refused {
                session,
                reason: ControlPushRefusal::Projection(helena::Error::Validation(message)),
            } => {
                assert_eq!(
                    message,
                    "projected latent coordinate 0 must be finite and representable as f32"
                );
                session
            }
            _ => panic!("the unchanged edited block should refuse each public push"),
        };
        assert_selected(&session, &expected);
        assert_eq!(session.position(), expected.input_cut);
        assert_eq!(session.finalized_pcm_position(), expected.finalized_pcm);
        assert_eq!(session.remaining(), remaining);
    }

    let accepted_release = release
        .render(release.span().start(), Frames(expected.input_cut.get()))
        .unwrap();
    assert_pcm_bits(
        &finish(session, vec![first], codec.vae().synth().hop()),
        &decode_controls(&codec, &surface, &accepted_release),
    );
}

#[test]
fn selected_edit_execution_failure_retires_the_owner_after_cache_mutation() {
    let codec = make_codec(2);
    let surface = surface();
    let release = flat_plan(&codec, HORIZON);
    let edit = edit_plan(&codec, HORIZON);
    let region = window(codec.time_base(), 0, 5);
    let spec = ControlCueSpec::new(region, Samples(5), 0, f64::MIN).unwrap();
    let session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();
    let (mut session, _, _) = session.push().into_result().unwrap();
    assert!(matches!(
        session.cue_status(),
        Some(ControlCueStatus::Selected(_))
    ));
    session.decoder.inject_failure(StreamFault::PcmCollection);
    let shared = codec
        .into_vae()
        .err()
        .expect("the live owner retains the model");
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

#[test]
fn finishing_at_the_cue_drains_only_the_accepted_release() {
    let codec = make_codec(2);
    let surface = surface();
    let release = flat_plan(&codec, HORIZON);
    let edit = edit_plan(&codec, HORIZON);
    let region = window(codec.time_base(), 0, 5);
    let spec = ControlCueSpec::new(region, Samples(5), 0, f64::MIN).unwrap();
    let session =
        ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()).unwrap();
    let (session, consumed, pcm) = session.push().into_result().unwrap();
    assert!(matches!(
        session.cue_status(),
        Some(ControlCueStatus::Selected(_))
    ));
    let prefix = release.render(consumed.start(), consumed.frames()).unwrap();

    assert_pcm_bits(
        &finish(session, vec![pcm], codec.vae().synth().hop()),
        &decode_controls(&codec, &surface, &prefix),
    );
}

#[test]
fn guarded_admission_rejects_a_run_with_no_editable_pcm() {
    for (unit_upsample, horizon) in [(false, 1), (true, 1), (true, 2)] {
        let codec = codec_from(config(unit_upsample), 1);
        let surface = surface();
        let release = flat_plan(&codec, horizon);
        let edit = flat_plan(&codec, 1);
        let region = window(codec.time_base(), 0, 1);
        let spec = ControlCueSpec::new(region, Samples(1), 0, 0.0).unwrap();
        let Err(GuardedControlError::Cue(ControlCueError::OutsideEditableHorizon { end, latest })) =
            ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits())
        else {
            panic!("a qualifying window needs finalized PCM and a subsequent push");
        };
        assert_eq!(end, PcmPosition::new(1));
        assert_eq!(latest, PcmPosition::new(0));
    }
}

#[test]
fn guarded_admission_requires_emitted_windows_and_whole_edit_blocks_after_the_cut() {
    let codec = codec_from(config(true), 1);
    let surface = surface();
    let release = flat_plan(&codec, 6);
    let edit = edit_plan(&codec, 6);
    let clock = codec.time_base();
    // The sixth and final push emits through sample 10, then finish emits two.
    for start in [8, 10] {
        let spec = ControlCueSpec::new(window(clock, start, 2), Samples(2), 0, 0.0).unwrap();
        assert!(matches!(
            ControlRuntime::new_guarded(&codec, &surface, &release, &edit, spec, limits()),
            Err(GuardedControlError::Cue(ControlCueError::OutsideEditableHorizon {
                end,
                latest,
            })) if end == PcmPosition::new(start + 2) && latest == PcmPosition::new(8)
        ));
    }
    assert!(codec.into_vae().is_ok(), "cue rejection retained a decoder");

    let codec = make_codec(2);
    let release = flat_plan(&codec, HORIZON);
    let clock = codec.time_base();
    let region = window(clock, 12, 5);
    // Block one finalizes [0, 14), block two finishes the window, and
    // eight release frames remain. Check coverage even if the threshold misses.
    let spec = ControlCueSpec::new(region, Samples(5), 0, f64::MAX).unwrap();
    let short = edit_plan(&codec, 6);
    assert!(matches!(
        ControlRuntime::new_guarded(&codec, &surface, &release, &short, spec, limits()),
        Err(GuardedControlError::EditTooShort {
            required: Frames(8),
            actual: Frames(6),
        })
    ));
    let partial = edit_plan(&codec, 9);
    assert!(matches!(
        ControlRuntime::new_guarded(&codec, &surface, &release, &partial, spec, limits()),
        Err(GuardedControlError::Edit(
            ControlRuntimeError::PartialBlock {
                frames: Frames(9),
                block: Frames(2),
            }
        ))
    ));
    let exact = edit_plan(&codec, 8);
    assert!(
        ControlRuntime::new_guarded(&codec, &surface, &release, &exact, spec, limits()).is_ok()
    );
    assert!(
        codec.into_vae().is_ok(),
        "admission checks retained a decoder"
    );
}

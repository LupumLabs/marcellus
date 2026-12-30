use std::num::NonZeroUsize;

use helena::{
    AudioDecoder, Clocked, Continuous, Latent, Pcm, PcmBlock, RecipeFingerprint, Samples,
};
use helena_model::{
    CheckpointMeta, VAE_META_FILE, VaeBetaSchedule, VaeCheckpointMeta, VaeConfig, VaeParams,
    checkpoint::stage_weights, load_vae,
};

use super::guarded::{
    edit_plan, expected_cue, offline_edit, offline_release, prefix, signed_mean, window,
};
use super::*;
use crate::acceptance::WaveformSummaryDescriptor;
use crate::control::{
    ControlCueSpec, ControlCueStatus, ControlObservationLimits, ControlObservationSpec,
    ObservationWindow, PcmPosition, measure_control_response,
};
use crate::vae::{VaeInferenceBackend, validate_vae_inference_backend};

const PARITY_TOLERANCE: f32 = 1e-5;
const MEAN_TOLERANCE: f64 = 1e-5;

#[test]
#[ignore = "requires a Metal GPU"]
fn metal_training_and_inference_share_one_plain_registration() {
    use burn::tensor::Tensor;
    use helena_train::{VaeTrainingBackend, validate_vae_training_backend};

    validate_vae_training_backend(VaeTrainingBackend::Wgpu).unwrap();
    let train = helena_model::metal_device().unwrap().autodiff();
    let x = Tensor::<1>::from_floats([1.0, 2.0], &train).require_grad();
    let grad = x.clone().square().sum().backward();
    assert_eq!(
        x.grad(&grad)
            .unwrap()
            .into_data()
            .try_into_vec::<f32>()
            .unwrap(),
        [2.0, 4.0],
    );

    validate_vae_inference_backend(VaeInferenceBackend::Wgpu).unwrap();
    let infer = helena_model::wgpu_device().unwrap();
    assert_eq!(train, infer);
    assert!(!infer.is_autodiff());
    let output = Tensor::<1>::from_floats([1.0, 2.0], &infer).square();
    assert_eq!(
        output.into_data().try_into_vec::<f32>().unwrap(),
        [1.0, 4.0]
    );
    validate_vae_training_backend(VaeTrainingBackend::Wgpu).unwrap();
}

fn test_recipe() -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{}", "a".repeat(64)))).unwrap()
}

/// Build identical CPU and WGPU codecs from one checkpoint round-trip so both
/// backends execute the exact same weights and deterministic noise table.
fn paired_codecs(cfg: VaeConfig, block: u64) -> (VaeCodec, VaeCodec) {
    validate_vae_inference_backend(VaeInferenceBackend::Wgpu)
        .expect("WGPU adapter must be available for parity tests");

    let cpu_device = helena_model::cpu_device();
    cpu_device.seed(181);
    let init_vae = cfg.try_init(&cpu_device).unwrap();
    let (encoder, decoder, _synth) = init_vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);

    let dir = tempfile::tempdir().unwrap();
    let weights_path = stage_weights(dir.path(), &params, 1).unwrap();
    let weights_file = std::path::PathBuf::from(weights_path.file_name().unwrap());
    let recipe = test_recipe();
    let meta = VaeCheckpointMeta {
        provenance: CheckpointMeta {
            run_id: "wgpu-control-parity".to_owned(),
            step: 1,
            recipe,
            weights_file,
        },
        config: cfg,
        beta: 0.0,
        beta_schedule: VaeBetaSchedule::Constant,
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    meta.save(dir.path().join(VAE_META_FILE)).unwrap();

    let (_, cpu_vae) = load_vae(dir.path(), &recipe, &cpu_device).unwrap();
    let wgpu_device = helena_model::wgpu_device().unwrap();
    let (_, wgpu_vae) = load_vae(dir.path(), &recipe, &wgpu_device).unwrap();

    let cpu = VaeCodec::with_block(cpu_vae, cpu_device, Frames(block)).unwrap();
    let wgpu = VaeCodec::with_block(wgpu_vae, wgpu_device, Frames(block)).unwrap();
    (cpu, wgpu)
}

fn pcm_diff_stats(actual: &Pcm, reference: &Pcm) -> (f32, f64) {
    assert_eq!(actual.rate(), reference.rate());
    assert_eq!(actual.layout(), reference.layout());
    assert_eq!(actual.frames(), reference.frames());
    let mut max_abs = 0.0f32;
    let mut sum_sq = 0.0f64;
    for (&a, &b) in actual.samples().iter().zip(reference.samples()) {
        let diff = (a - b).abs();
        max_abs = max_abs.max(diff);
        sum_sq += f64::from(diff) * f64::from(diff);
    }
    let rms = if actual.samples().is_empty() {
        0.0
    } else {
        (sum_sq / actual.samples().len() as f64).sqrt()
    };
    (max_abs, rms)
}

fn render_fixed(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    trajectory: &ControlTrajectory,
) -> Pcm {
    let mut session = ControlRuntime::new(codec, surface, trajectory, limits()).unwrap();
    assert!(session.decoder.is_incremental());
    let mut outputs = Vec::new();
    while session.remaining().get() > 0 {
        let (next, _consumed, pcm) = session.push().into_result().unwrap();
        outputs.push(pcm);
        session = next;
    }
    outputs.push(session.finish().unwrap());
    PcmBlock::concat(outputs).unwrap()
}

fn run_guarded(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    release: &ControlTrajectory,
    edit: &ControlTrajectory,
    spec: ControlCueSpec,
) -> (Option<ControlCueStatus>, Pcm) {
    let mut session =
        ControlRuntime::new_guarded(codec, surface, release, edit, spec, limits()).unwrap();
    assert!(session.decoder.is_incremental());
    let mut outputs = Vec::new();
    while session.remaining().get() > 0 {
        let (next, _consumed, pcm) = session.push().into_result().unwrap();
        outputs.push(pcm);
        session = next;
    }
    let status = session.cue_status();
    outputs.push(session.finish().unwrap());
    (status, PcmBlock::concat(outputs).unwrap())
}

fn multi_channel_config(unit_upsample: bool, channels: usize) -> VaeConfig {
    let mut cfg = config(unit_upsample);
    cfg.encoder.in_channels = channels;
    cfg.decoder.bands = cfg.synth.bands * channels;
    cfg.synth.channels = channels;
    cfg
}

#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_control_runtime_matches_cpu_and_offline_across_blocks_and_layouts() {
    let surface = surface();
    for channels in [1, 2] {
        let cfg = multi_channel_config(false, channels);
        for block in [1u64, 2, 3, 6] {
            let (cpu_codec, wgpu_codec) = paired_codecs(cfg.clone(), block);
            for interpolation in [ControlInterpolation::Hold, ControlInterpolation::Linear] {
                let trajectory = plan(
                    wgpu_codec.time_base(),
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
                let latent = Latent::<Continuous>::new(
                    surface.project_path(&full_controls).unwrap(),
                    wgpu_codec.time_base(),
                );
                let cpu_stream = render_fixed(&cpu_codec, &surface, &trajectory);
                let wgpu_stream = render_fixed(&wgpu_codec, &surface, &trajectory);
                let wgpu_offline = wgpu_codec.decode(&latent).unwrap();

                let (stream_vs_offline_max, _) = pcm_diff_stats(&wgpu_stream, &wgpu_offline);
                assert!(
                    stream_vs_offline_max <= PARITY_TOLERANCE,
                    "WGPU stream vs offline drift {stream_vs_offline_max} (ch={channels}, block={block}, interp={interpolation:?})"
                );

                let (wgpu_vs_cpu_max, _) = pcm_diff_stats(&wgpu_stream, &cpu_stream);
                assert!(
                    wgpu_vs_cpu_max <= PARITY_TOLERANCE,
                    "WGPU vs CPU drift {wgpu_vs_cpu_max} (ch={channels}, block={block}, interp={interpolation:?})"
                );
            }
        }
    }
}

#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_guarded_continuation_matches_cpu_and_offline() {
    let horizon = 12u64;
    for (unit_upsample, block, channels, start, window_frames) in
        [(true, 1u64, 1usize, 1u64, 3u64), (false, 2, 2, 12, 5)]
    {
        let cfg = multi_channel_config(unit_upsample, channels);
        let (cpu_codec, wgpu_codec) = paired_codecs(cfg, block);
        let surface = surface();
        let release = plan(
            wgpu_codec.time_base(),
            0,
            horizon,
            2,
            ControlInterpolation::Hold,
            vec![ControlKnot::new(FramePosition::new(0), [0.25, -0.5])],
        );
        let edit = edit_plan(&wgpu_codec, horizon);
        let cpu_release_pcm = offline_release(&cpu_codec, &surface, &release);
        let wgpu_release_pcm = offline_release(&wgpu_codec, &surface, &release);
        let clock = wgpu_codec.time_base();
        let channel = channels - 1;
        let region = window(clock, start, 4 * window_frames);
        // Back off slightly from the exact CPU sample mean so f32 GPU rounding
        // cannot sit on an equality boundary while still triggering on the first window.
        let threshold = if unit_upsample {
            signed_mean(
                &cpu_release_pcm,
                window(clock, start, window_frames),
                channel,
            ) - 1e-4
        } else {
            f64::MIN
        };
        let expected = expected_cue(
            &cpu_codec,
            &cpu_release_pcm,
            region,
            window_frames,
            channel,
            threshold,
        );
        assert_eq!(expected.window, window(clock, start, window_frames));
        let spec = ControlCueSpec::new(region, Samples(window_frames), channel, threshold).unwrap();

        let (cpu_status, cpu_pcm) = run_guarded(&cpu_codec, &surface, &release, &edit, spec);
        let (wgpu_status, wgpu_pcm) = run_guarded(&wgpu_codec, &surface, &release, &edit, spec);
        let (Some(ControlCueStatus::Selected(cpu_cue)), Some(ControlCueStatus::Selected(wgpu_cue))) =
            (cpu_status, wgpu_status)
        else {
            panic!("both CPU and WGPU guarded runs must select a cue");
        };
        assert_eq!(wgpu_cue.window(), expected.window);
        assert_eq!(wgpu_cue.input_cut(), expected.input_cut);
        assert_eq!(wgpu_cue.finalized_pcm(), expected.finalized_pcm);
        assert_eq!(wgpu_cue.window(), cpu_cue.window());
        assert_eq!(wgpu_cue.input_cut(), cpu_cue.input_cut());
        assert_eq!(wgpu_cue.finalized_pcm(), cpu_cue.finalized_pcm());
        assert!((wgpu_cue.signed_mean() - cpu_cue.signed_mean()).abs() <= MEAN_TOLERANCE);

        let wgpu_offline = offline_edit(
            &wgpu_codec,
            &surface,
            &release,
            &edit,
            expected.input_cut,
            FramePosition::new(0),
        );
        let (wgpu_vs_offline, _) = pcm_diff_stats(&wgpu_pcm, &wgpu_offline);
        assert!(wgpu_vs_offline <= PARITY_TOLERANCE, "{wgpu_vs_offline}");

        let (wgpu_vs_cpu, _) = pcm_diff_stats(&wgpu_pcm, &cpu_pcm);
        assert!(wgpu_vs_cpu <= PARITY_TOLERANCE, "{wgpu_vs_cpu}");

        let (prefix_diff, _) = pcm_diff_stats(
            &prefix(&wgpu_pcm, expected.finalized_pcm),
            &prefix(&wgpu_release_pcm, expected.finalized_pcm),
        );
        assert!(prefix_diff <= PARITY_TOLERANCE, "{prefix_diff}");
    }
}

#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_live_timbre_rejoin_returns_after_eight_repetitions_and_preserves_seam() {
    let motif = [[0.7, -0.3], [-0.4, 0.6], [0.1, 0.2]];
    let block = Frames(motif.len() as u64);
    let cfg = config(false);
    let noise_period = cfg.synth.noise_len;
    let hop = cfg.synth.hop;
    let (cpu_codec, wgpu_codec) = paired_codecs(cfg, block.get());
    let clock = wgpu_codec.time_base();
    let motif_samples = clock.samples(block).unwrap().get() as usize;
    let phase_return = (1..=noise_period)
        .find(|count| (count * motif_samples).is_multiple_of(noise_period))
        .unwrap();
    assert_eq!((motif_samples, phase_return), (24, 8));

    let surface = surface();
    let build_trajectory = |repeat_count: usize| {
        let frame_count = repeat_count * motif.len();
        let axes = surface.control_dim();
        let knots = (0..frame_count)
            .map(|position| {
                ControlKnot::new(
                    FramePosition::new(position as u64),
                    motif[position % motif.len()],
                )
            })
            .collect();
        ControlTrajectory::new(
            FrameSpan::new(clock, FramePosition::new(0), Frames(frame_count as u64)).unwrap(),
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
        .unwrap()
    };

    let after_warmup = 16;
    let end_of_return = after_warmup + phase_return + 1;
    let cont_traj = build_trajectory(end_of_return + 1);
    let stop_traj = build_trajectory(end_of_return);

    let cpu_cont = render_fixed(&cpu_codec, &surface, &cont_traj);
    let wgpu_cont = render_fixed(&wgpu_codec, &surface, &cont_traj);
    let wgpu_stop = render_fixed(&wgpu_codec, &surface, &stop_traj);

    let (wgpu_vs_cpu, _) = pcm_diff_stats(&wgpu_cont, &cpu_cont);
    assert!(wgpu_vs_cpu <= PARITY_TOLERANCE, "{wgpu_vs_cpu}");

    let slice_diff = |a: &[f32], b: &[f32]| -> f32 {
        a.iter()
            .zip(b)
            .map(|(x, y)| (x - y).abs())
            .fold(0.0f32, f32::max)
    };
    let ref_start = after_warmup * motif_samples;
    let reference = &wgpu_cont.samples()[ref_start..ref_start + motif_samples];
    for offset in 1..phase_return {
        let start = (after_warmup + offset) * motif_samples;
        let diff = slice_diff(
            &wgpu_cont.samples()[start..start + motif_samples],
            reference,
        );
        assert!(
            diff > 1e-3,
            "unexpected early match at offset {offset}: {diff}"
        );
    }
    let ret_start = (after_warmup + phase_return) * motif_samples;
    let return_diff = slice_diff(
        &wgpu_cont.samples()[ret_start..ret_start + motif_samples],
        reference,
    );
    assert!(
        return_diff <= PARITY_TOLERANCE,
        "phase return drift after {phase_return} motifs: {return_diff}"
    );

    let end = end_of_return * motif_samples;
    let held_start = end - hop;
    let prefix_diff = slice_diff(
        &wgpu_stop.samples()[..held_start],
        &wgpu_cont.samples()[..held_start],
    );
    assert!(prefix_diff <= PARITY_TOLERANCE, "{prefix_diff}");
    let seam_diff = slice_diff(
        &wgpu_stop.samples()[held_start..],
        &wgpu_cont.samples()[held_start..end],
    );
    assert!(
        seam_diff > 1e-4,
        "stopping at comparison seam should change held hop: {seam_diff}"
    );
}

#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_measure_control_response_matches_cpu() {
    let surface = surface();
    for channels in [1, 2] {
        let cfg = multi_channel_config(false, channels);
        let (cpu_codec, wgpu_codec) = paired_codecs(cfg, 2);
        let clock = wgpu_codec.time_base();
        let trajectory = plan(
            clock,
            0,
            12,
            2,
            ControlInterpolation::Linear,
            vec![
                ControlKnot::new(FramePosition::new(0), [-0.5, 0.25]),
                ControlKnot::new(FramePosition::new(6), [0.75, -0.5]),
            ],
        );
        let rate = clock.sample_rate();
        let baseline = ObservationWindow::new(rate, PcmPosition::new(0), Samples(24)).unwrap();
        let later = vec![
            ObservationWindow::new(rate, PcmPosition::new(32), Samples(24)).unwrap(),
            ObservationWindow::new(rate, PcmPosition::new(64), Samples(24)).unwrap(),
        ];
        let obs_spec = ControlObservationSpec::new(
            clock,
            baseline,
            later,
            NonZeroUsize::new(5).unwrap(),
            Samples(1),
            ControlObservationLimits::new(8, 256, 64).unwrap(),
        )
        .unwrap();

        let descriptor = WaveformSummaryDescriptor;
        let cpu_report = measure_control_response(
            &cpu_codec,
            &surface,
            &trajectory,
            limits(),
            &obs_spec,
            &descriptor,
        )
        .unwrap();
        let wgpu_report = measure_control_response(
            &wgpu_codec,
            &surface,
            &trajectory,
            limits(),
            &obs_spec,
            &descriptor,
        )
        .unwrap();

        assert_eq!(
            cpu_report.observations().len(),
            wgpu_report.observations().len()
        );
        assert_eq!(cpu_report.responses().len(), wgpu_report.responses().len());
        for (cpu_obs, wgpu_obs) in cpu_report
            .observations()
            .iter()
            .zip(wgpu_report.observations())
        {
            assert_eq!(cpu_obs.window(), wgpu_obs.window());
            for (&c, &w) in cpu_obs.values().iter().zip(wgpu_obs.values()) {
                assert!((c - w).abs() <= MEAN_TOLERANCE, "obs diff: {c} vs {w}");
            }
        }
        for (cpu_resp, wgpu_resp) in cpu_report.responses().iter().zip(wgpu_report.responses()) {
            assert_eq!(cpu_resp.window_index(), wgpu_resp.window_index());
            for (&c, &w) in cpu_resp.delta().iter().zip(wgpu_resp.delta()) {
                assert!((c - w).abs() <= MEAN_TOLERANCE, "delta diff: {c} vs {w}");
            }
        }
    }
}

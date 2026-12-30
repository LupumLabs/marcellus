//! WGPU (`burn-wgpu`) vs CPU (`burn-ndarray`) parity, per-block real-time
//! latency profiling, and checkpoint-specific expressive-control qualification.
//!
//! Run in release mode for realistic timing against 48 kHz buffer deadlines:
//! - `cargo run --release -p helena-infer --example wgpu_control_qual -- profile`
//! - `cargo run --release -p helena-infer --example wgpu_control_qual -- qualify \
//!     --checkpoint <dir> --recipe-hash <sha256:...> --active-rank <json> --out-dir <dir>`

use std::ffi::OsString;
use std::io::{Cursor, Write};
use std::num::{NonZeroU32, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use helena::{
    AudioDecoder, Clocked, Continuous, Fingerprint, FramePosition, FrameSeq, FrameSpan, Frames,
    Latent, Pcm, PcmBlock, RecipeFingerprint, SampleRate, Samples, StreamingDecoder, Tensor,
    TimeBase, provenance::sha256_hex,
};
use helena_infer::{
    ControlCueSpec, ControlCueStatus, ControlInterpolation, ControlKnot, ControlObservationLimits,
    ControlObservationSpec, ControlRuntime, ControlRuntimeLimits, ControlTrajectory,
    ControlTrajectoryLimits, LatentControlSurface, ObservationWindow, PcmPosition, VaeCodec,
    VaeInferenceBackend, WaveformSummaryDescriptor, measure_control_response,
    validate_vae_inference_backend,
};
use helena_io::{OwnerExclusiveDir, StagedDir};
use helena_model::{
    CheckpointMeta, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig,
    EncoderConfig, EncoderStageConfig, NoiseBandExcitation, NoiseBandSynthConfig, VAE_META_FILE,
    Vae, VaeBetaSchedule, VaeCheckpointMeta, VaeConfig, VaeParams, checkpoint::stage_weights,
    load_vae, load_vae_with_weights_fingerprint,
};
use serde::{Deserialize, Serialize};

const BLOCK_SIZES: [u64; 4] = [1, 2, 3, 6];
const QUALIFY_BLOCK: u64 = 6;
const LOOP_BLOCK: u64 = 16;
const SAMPLE_RATE_HZ: u32 = 48_000;
const PCM24_MAX: f64 = 8_388_607.0;
const PCM24_MIN: f64 = -8_388_608.0;
const ONSET_ABS_THRESHOLD: f32 = 1e-5;
const MAX_ACTIVE_RANK_BYTES: u64 = 16 << 20;
const MAX_PROFILE_PUSHES: usize = 4_096;
const MAX_QUALIFY_HORIZON_FRAMES: u64 = 65_536;
const MAX_RETAINED_PCM_SCALARS: usize = 32 * 1024 * 1024;
const MAX_OFFLINE_SYNTH_WORKSPACE_SCALARS: usize = 64 * 1024 * 1024;
const MAX_OFFLINE_DECODER_ACTIVATION_SCALARS: usize = 64 * 1024 * 1024;
const MAX_STREAMING_DECODER_CACHE_SCALARS: usize = 64 * 1024 * 1024;
const MAX_CARRIER_CAT_SEGMENTS: usize = 4_096;
const WAVEFORM_DESCRIPTOR_FIELDS: [&str; 5] =
    ["rms", "mean_abs", "peak", "dc_offset", "crest_factor"];

macro_rules! ensure {
    ($cond:expr, $($arg:tt)+) => {{
        let ok: bool = $cond;
        if !ok {
            return Err(format!($($arg)+));
        }
    }};
}

#[derive(Serialize)]
struct LatencyStatsMs {
    cold_first_ms: f64,
    samples: usize,
    p50_ms: f64,
    p95_ms: f64,
    p99_ms: f64,
    max_ms: f64,
    buffer_deadline_ms: f64,
    p99_headroom_ratio: f64,
}

#[derive(Serialize)]
struct ParityStats {
    max_abs_diff: f32,
    rms_diff: f64,
    signal_rms: f64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
struct WrapPushCounts {
    warmup_wrap_pushes: usize,
    timed_wrap_pushes: usize,
}

#[derive(Serialize)]
struct ProfileCell {
    layout: &'static str,
    block_frames: u64,
    block_samples: u64,
    noise_len: usize,
    mode: &'static str,
    #[serde(flatten)]
    wrap_pushes: WrapPushCounts,
    cpu_latency: LatencyStatsMs,
    wgpu_latency: LatencyStatsMs,
    wgpu_vs_cpu: ParityStats,
    wgpu_stream_vs_offline_max_abs: Option<f32>,
    cue_match: Option<bool>,
    cue_selected_push: Option<usize>,
    rejoin_return_max_abs: Option<f32>,
    rejoin_seam_diff_max_abs: Option<f32>,
}

#[derive(Serialize)]
struct OmittedRejoinCell {
    layout: &'static str,
    block_frames: u64,
    noise_len: usize,
    reason: String,
}

#[derive(Serialize)]
struct ProfileReport {
    source: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pinned_checkpoint: Option<PinnedCheckpointIdentity>,
    #[serde(skip_serializing_if = "Option::is_none")]
    active_rank_artifact_fingerprint: Option<String>,
    sample_rate_hz: u32,
    encoder_stride: usize,
    latent_dim: usize,
    base_channels: usize,
    filter_taps: usize,
    excitation: NoiseBandExcitation,
    warmup_pushes: usize,
    timed_pushes: usize,
    rss_kib_start: Option<u64>,
    rss_kib_end: Option<u64>,
    cells: Vec<ProfileCell>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    omitted_rejoin_cells: Vec<OmittedRejoinCell>,
}

#[derive(Deserialize)]
struct ActiveRankCheckpointProvenance {
    run_id: String,
    step: u64,
    recipe_hash: String,
}

#[derive(Deserialize)]
struct ActiveRankFile {
    checkpoint: ActiveRankCheckpointProvenance,
    observation_count: usize,
    latent_dim: usize,
    active_rank: usize,
    mean: Vec<f64>,
    singular_values: Vec<f64>,
    components: Vec<Vec<f64>>,
}

#[derive(Serialize)]
struct WindowSummaryJson {
    start_sample: u64,
    frames: u64,
    values: Vec<f64>,
    deltas_vs_baseline: Option<Vec<f64>>,
}

#[derive(Serialize)]
struct InterventionMetrics {
    name: String,
    reference_name: String,
    nominal_cut_sample: u64,
    first_changed_latent_frame: Option<u64>,
    onset_threshold_abs: f32,
    #[serde(flatten)]
    delta: DeltaAnalysis,
    wgpu_vs_cpu: ParityStats,
    wgpu_stream_vs_offline_max_abs: f32,
    windows: Vec<WindowSummaryJson>,
    wav_file: String,
    wav_peak_dbfs: f64,
}

#[derive(Serialize)]
struct GuardedMetrics {
    hit_window_start: u64,
    hit_window_frames: u64,
    hit_input_cut: u64,
    hit_finalized_pcm: u64,
    hit_signed_mean_wgpu: f64,
    hit_signed_mean_cpu: f64,
    cue_exact_match_cpu_wgpu: bool,
    hit_vs_offline_max_abs: f32,
    hit_wgpu_vs_cpu: ParityStats,
    miss_confirmed_wgpu: bool,
    miss_confirmed_cpu: bool,
    miss_wgpu_vs_cpu: ParityStats,
    miss_vs_release_max_abs: f32,
    hit_vs_miss_onset_samples: Option<u64>,
    hit_vs_miss_delta_rms: f64,
    hit_wav_file: String,
    miss_wav_file: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct PinnedCheckpointIdentity {
    run_id: String,
    step: u64,
    recipe_hash: String,
    metadata_fingerprint: String,
    weights_fingerprint: String,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
enum PrefixForgetStatus {
    IdenticalThroughout,
    Settled {
        sample: u64,
        samples_after_join: u64,
        settled_suffix_frames: u64,
    },
    Unresolved {
        last_diff_sample: u64,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Serialize)]
struct PrefixForgettingReport {
    join_latent_frame: u64,
    join_pcm_sample: u64,
    threshold_abs: f32,
    #[serde(flatten)]
    status: PrefixForgetStatus,
}

#[derive(Serialize)]
struct LoopRejoinMetrics {
    motif_latent_frames: usize,
    motif_samples: usize,
    noise_len: usize,
    warmup_repetitions: usize,
    phase_return_repetitions: usize,
    return_max_abs_diff: f32,
    return_rms_diff: f64,
    min_intermediate_max_abs_diff: f32,
    stopped_prefix_max_abs_diff: f32,
    stopped_seam_held_hop_max_abs_diff: f32,
    wgpu_vs_cpu: ParityStats,
    prefix_forget: PrefixForgettingReport,
    wav_file: String,
}

#[derive(Serialize)]
struct CheckpointLatencyCell {
    block_frames: u64,
    buffer_deadline_ms: f64,
    wgpu_p50_ms: f64,
    wgpu_p95_ms: f64,
    wgpu_p99_ms: f64,
    wgpu_max_ms: f64,
    cpu_p50_ms: f64,
    cpu_p99_ms: f64,
}

#[derive(Serialize)]
struct QualifyReport {
    checkpoint: String,
    pinned_checkpoint: PinnedCheckpointIdentity,
    active_rank_artifact_fingerprint: String,
    recipe_hash: String,
    sample_rate_hz: u32,
    channels: usize,
    latent_dim: usize,
    control_dim: usize,
    active_rank: usize,
    encoder_stride: usize,
    waveform_descriptor_fields: [&'static str; 5],
    observation_alignment: &'static str,
    wav_scale: f32,
    release_wgpu_vs_cpu: ParityStats,
    pos_vs_neg_step_cosine: Option<f64>,
    ab_vs_ba_delta_rms: f64,
    ab_vs_ba_suffix_delta_rms: f64,
    latency_by_block: Vec<CheckpointLatencyCell>,
    interventions: Vec<InterventionMetrics>,
    guarded: GuardedMetrics,
    loop_rejoin: LoopRejoinMetrics,
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let res = match args.first().map(String::as_str) {
        Some("profile") => run_profile(&args[1..]),
        Some("qualify") => run_qualify(&args[1..]),
        _ => Err("usage: wgpu_control_qual <profile [--warmup N] [--iters N] [--blocks B1,B2,...] ([--filter-taps N] [--excitation shared|independent_per_band] | --checkpoint DIR --recipe-hash HASH [--active-rank JSON]) | qualify --checkpoint DIR --recipe-hash HASH --active-rank JSON --out-dir DIR>".to_owned()),
    };
    if let Err(err) = res {
        eprintln!("error: {err}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}

fn current_rss_kib() -> Option<u64> {
    let pid = std::process::id().to_string();
    let out = std::process::Command::new("ps")
        .args(["-o", "rss=", "-p", &pid])
        .output()
        .ok()?;
    String::from_utf8_lossy(&out.stdout).trim().parse().ok()
}

fn summarize_latency(
    cold_first_ms: f64,
    mut samples: Vec<f64>,
    deadline_ms: f64,
) -> LatencyStatsMs {
    samples.sort_by(f64::total_cmp);
    let pct = |p: f64| {
        samples
            .get(
                ((p * samples.len().saturating_sub(1) as f64).ceil() as usize)
                    .min(samples.len().saturating_sub(1)),
            )
            .copied()
            .unwrap_or(0.0)
    };
    let p99_ms = pct(0.99);
    let p99_headroom_ratio = if p99_ms > 0.0 {
        deadline_ms / p99_ms
    } else {
        f64::INFINITY
    };
    LatencyStatsMs {
        cold_first_ms,
        samples: samples.len(),
        p50_ms: pct(0.50),
        p95_ms: pct(0.95),
        p99_ms,
        max_ms: samples.last().copied().unwrap_or(0.0),
        buffer_deadline_ms: deadline_ms,
        p99_headroom_ratio,
    }
}

fn pcm_parity(actual: &Pcm, reference: &Pcm) -> Result<ParityStats, String> {
    if actual.rate() != reference.rate()
        || actual.layout() != reference.layout()
        || actual.frames() != reference.frames()
    {
        return Err("PCM shape mismatch during parity comparison".to_owned());
    }
    let (mut max_abs, mut diff_sq, mut sig_sq) = (0.0f32, 0.0f64, 0.0f64);
    for (&a, &b) in actual.samples().iter().zip(reference.samples()) {
        let d = (a - b).abs();
        max_abs = max_abs.max(d);
        diff_sq += f64::from(d) * f64::from(d);
        sig_sq += f64::from(b) * f64::from(b);
    }
    let n = actual.samples().len().max(1) as f64;
    Ok(ParityStats {
        max_abs_diff: max_abs,
        rms_diff: (diff_sq / n).sqrt(),
        signal_rms: (sig_sq / n).sqrt(),
    })
}

fn production_pure_carrier_config(
    channels: usize,
    filter_taps: usize,
    excitation: NoiseBandExcitation,
) -> VaeConfig {
    VaeConfig::new(
        EncoderConfig::new(
            16,
            vec![
                EncoderStageConfig::new(64, 4).with_downsample_kernel_size(8),
                EncoderStageConfig::new(128, 4).with_downsample_kernel_size(8),
                EncoderStageConfig::new(256, 2).with_downsample_kernel_size(4),
            ],
        )
        .with_in_channels(channels)
        .with_base_channels(64)
        .with_dilations(vec![1, 3, 9])
        .with_kernel_size(3),
        DecoderConfig::new(
            16,
            vec![
                DecoderStageConfig::new(128, 2),
                DecoderStageConfig::new(64, 2),
            ],
            32 * channels,
        )
        .with_base_channels(256)
        .with_dilations(vec![1, 3, 9])
        .with_kernel_size(3)
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            channels,
            DecoderCarrierLevel::new(0.5).expect("valid carrier level"),
        )),
        NoiseBandSynthConfig::new(SAMPLE_RATE_HZ)
            .with_channels(channels)
            .with_bands(32)
            .with_filter_taps(filter_taps)
            .with_hop(8)
            .with_noise_len(262_144)
            .with_low_hz(20.0)
            .with_excitation(excitation),
    )
}

fn next_arg<'a>(args: &'a [String], i: usize, flag: &str) -> Result<&'a str, String> {
    args.get(i + 1)
        .map(String::as_str)
        .ok_or_else(|| format!("missing {flag}"))
}

fn make_vae_meta(
    run_id: &str,
    step: u64,
    recipe_hex: char,
    weights_file: PathBuf,
    config: VaeConfig,
) -> Result<(RecipeFingerprint, VaeCheckpointMeta), String> {
    let hex = std::iter::repeat_n(recipe_hex, 64).collect::<String>();
    let recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(format!("sha256:{hex}"))).map_err(err_str)?;
    let meta = VaeCheckpointMeta {
        provenance: CheckpointMeta {
            run_id: run_id.to_owned(),
            step,
            recipe,
            weights_file,
        },
        config,
        beta: 0.0,
        beta_schedule: VaeBetaSchedule::Constant,
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    Ok((recipe, meta))
}

fn write_test_checkpoint(
    dir: &Path,
    cfg: VaeConfig,
    run_id: &str,
    seed: u64,
    recipe_hex: char,
) -> Result<(RecipeFingerprint, VaeCheckpointMeta), String> {
    let cpu_device = helena_model::cpu_device();
    cpu_device.seed(seed);
    let (enc, dec, _) = cfg.try_init(&cpu_device).map_err(err_str)?.into_parts();
    let weights_path = stage_weights(dir, &VaeParams::from_parts(enc, dec), 1).map_err(err_str)?;
    let weights_file = PathBuf::from(weights_path.file_name().ok_or("missing weights filename")?);
    let (recipe, meta) = make_vae_meta(run_id, 1, recipe_hex, weights_file, cfg)?;
    meta.save(dir.join(VAE_META_FILE)).map_err(err_str)?;
    Ok((recipe, meta))
}

fn paired_profile_codecs(cfg: VaeConfig, block: u64) -> Result<(VaeCodec, VaeCodec), String> {
    let dir = tempfile::tempdir().map_err(err_str)?;
    let (recipe, _) = write_test_checkpoint(dir.path(), cfg, "wgpu-profile", 181, 'b')?;
    let (cpu_device, wgpu_device) = (
        helena_model::cpu_device(),
        helena_model::wgpu_device().map_err(err_str)?,
    );
    let (_, cpu_vae) = load_vae(dir.path(), &recipe, &cpu_device).map_err(err_str)?;
    let (_, wgpu_vae) = load_vae(dir.path(), &recipe, &wgpu_device).map_err(err_str)?;
    Ok((
        VaeCodec::with_block(cpu_vae, cpu_device, Frames(block)).map_err(err_str)?,
        VaeCodec::with_block(wgpu_vae, wgpu_device, Frames(block)).map_err(err_str)?,
    ))
}

fn generous_limits(
    block: u64,
    horizon: u64,
    control_dim: usize,
    latent_dim: usize,
    channels: usize,
    upsample: usize,
    hop: usize,
) -> Result<ControlRuntimeLimits, String> {
    let max_output = ((block as usize) * upsample + 1) * hop * channels;
    ControlRuntimeLimits::new(
        Frames(block.max(1)),
        Frames(horizon.max(block)),
        (block as usize) * control_dim.max(1) * 4,
        (block as usize) * latent_dim * 4,
        max_output.max(1024) * 4,
        Duration::from_secs(1),
    )
    .map_err(err_str)
}

fn knot(pos: u64, values: impl Into<Vec<f32>>) -> ControlKnot {
    ControlKnot::new(FramePosition::new(pos), values)
}

fn max_abs_slice_diff(a: &[f32], b: &[f32]) -> f32 {
    a.iter()
        .zip(b)
        .map(|(x, y)| (x - y).abs())
        .fold(0.0f32, f32::max)
}

fn peak_abs_pcm(pcm: &Pcm) -> f32 {
    pcm.samples().iter().map(|s| s.abs()).fold(0.0f32, f32::max)
}

fn decode_offline_controls(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    controls: &Tensor,
) -> Result<Pcm, String> {
    let latents = surface.project_path(controls).map_err(err_str)?;
    codec
        .decode(&Latent::<Continuous>::new(latents, codec.time_base()))
        .map_err(err_str)
}

fn make_trajectory(
    clock: TimeBase,
    frames: u64,
    dim: usize,
    interpolation: ControlInterpolation,
    knots: Vec<ControlKnot>,
) -> Result<ControlTrajectory, String> {
    let max_knots = knots.len().max(8);
    let max_scalars = (frames as usize).saturating_mul(dim.max(1)).max(64);
    ControlTrajectory::new(
        FrameSpan::new(clock, FramePosition::new(0), Frames(frames)).map_err(err_str)?,
        dim,
        interpolation,
        knots,
        ControlTrajectoryLimits::new(
            max_knots,
            max_knots * dim.max(1),
            Frames(frames),
            max_scalars,
        )
        .map_err(err_str)?,
    )
    .map_err(err_str)
}

fn synthetic_surface(latent_dim: usize, control_dim: usize) -> LatentControlSurface {
    let mean = vec![0.05f32; latent_dim];
    let axes = (0..control_dim)
        .map(|axis| {
            let mut v = vec![0.0f32; latent_dim];
            v[axis % latent_dim] = 1.0;
            v[(axis + 1) % latent_dim] = 0.25;
            v
        })
        .collect::<Vec<_>>();
    let gains = vec![0.5f32; control_dim];
    LatentControlSurface::with_axis_gains(mean, axes, gains).expect("valid synthetic surface")
}

struct TimedSessionOutcome {
    pcm: Pcm,
    status: Option<ControlCueStatus>,
    cue_selected_push: Option<usize>,
    latency: LatencyStatsMs,
}

fn drive_timed_session(
    codec: &VaeCodec,
    mut session: ControlRuntime<'_>,
    warmup: usize,
    max_timed: Option<usize>,
) -> Result<TimedSessionOutcome, String> {
    let clock = codec.time_base();
    let deadline_ms = clock
        .samples(codec.spec().block())
        .ok_or("sample overflow")?
        .get() as f64
        * 1000.0
        / f64::from(clock.sample_rate().get());
    let (mut outputs, mut times_ms, mut cold_first_ms, mut step, mut cue_selected_push) =
        (Vec::new(), Vec::new(), 0.0, 0usize, None);
    while session.remaining().get() > 0 {
        let t0 = Instant::now();
        let (next, _consumed, pcm) = session.push().into_result().map_err(err_str)?;
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        if step == 0 {
            cold_first_ms = elapsed_ms;
        }
        if step >= warmup && max_timed.is_none_or(|cap| times_ms.len() < cap) {
            times_ms.push(elapsed_ms);
        }
        outputs.push(pcm);
        session = next;
        if cue_selected_push.is_none()
            && matches!(session.cue_status(), Some(ControlCueStatus::Selected(_)))
        {
            cue_selected_push = Some(step);
        }
        step += 1;
    }
    let status = session.cue_status();
    outputs.push(session.finish().map_err(err_str)?);
    let pcm = PcmBlock::concat(outputs).map_err(err_str)?;
    Ok(TimedSessionOutcome {
        pcm,
        status,
        cue_selected_push,
        latency: summarize_latency(cold_first_ms, times_ms, deadline_ms),
    })
}

fn time_fixed_runtime(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    trajectory: &ControlTrajectory,
    limits: ControlRuntimeLimits,
    warmup: usize,
    max_timed: Option<usize>,
) -> Result<(Pcm, LatencyStatsMs), String> {
    let session = ControlRuntime::new(codec, surface, trajectory, limits).map_err(err_str)?;
    let out = drive_timed_session(codec, session, warmup, max_timed)?;
    Ok((out.pcm, out.latency))
}

fn time_guarded_runtime(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    release: &ControlTrajectory,
    edit: &ControlTrajectory,
    cue_spec: ControlCueSpec,
    limits: ControlRuntimeLimits,
    warmup: usize,
) -> Result<TimedSessionOutcome, String> {
    let session = ControlRuntime::new_guarded(codec, surface, release, edit, cue_spec, limits)
        .map_err(err_str)?;
    drive_timed_session(codec, session, warmup, None)
}

type TimedPcm = (Pcm, LatencyStatsMs);

fn time_fixed_pair(
    cpu: &VaeCodec,
    wgpu: &VaeCodec,
    surface: &LatentControlSurface,
    traj: &ControlTrajectory,
    limits: ControlRuntimeLimits,
    warmup: usize,
    iters: Option<usize>,
) -> Result<(TimedPcm, TimedPcm), String> {
    Ok((
        time_fixed_runtime(cpu, surface, traj, limits, warmup, iters)?,
        time_fixed_runtime(wgpu, surface, traj, limits, warmup, iters)?,
    ))
}

fn parse_block_sizes(spec: &str) -> Result<Vec<u64>, String> {
    let mut blocks = Vec::new();
    for part in spec.split(',') {
        let b: u64 = part
            .trim()
            .parse()
            .map_err(|_| format!("bad block size: {part:?}"))?;
        ensure!(b > 0, "block size must be non-zero");
        ensure!(!blocks.contains(&b), "duplicate block size: {b}");
        blocks.push(b);
    }
    ensure!(
        !blocks.is_empty(),
        "--blocks must specify at least one block size"
    );
    Ok(blocks)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ProfileTarget {
    Synthetic {
        filter_taps: usize,
        excitation: NoiseBandExcitation,
    },
    Checkpoint {
        dir: PathBuf,
        recipe_hash: String,
        active_rank: Option<PathBuf>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ProfileArgs {
    warmup: usize,
    iters: usize,
    blocks: Vec<u64>,
    target: ProfileTarget,
}

fn parse_excitation(raw: &str) -> Result<NoiseBandExcitation, String> {
    match raw {
        "shared" => Ok(NoiseBandExcitation::Shared),
        "independent_per_band" => Ok(NoiseBandExcitation::IndependentPerBand),
        other => Err(format!(
            "bad --excitation {other:?}: expected \"shared\" or \"independent_per_band\""
        )),
    }
}

fn parse_profile_args(args: &[String]) -> Result<ProfileArgs, String> {
    let (mut warmup, mut iters, mut blocks) = (8usize, 48usize, BLOCK_SIZES.to_vec());
    let (mut filter_taps, mut excitation, mut checkpoint, mut recipe_hash, mut active_rank) =
        (None, None, None, None, None);
    let mut i = 0usize;
    while i < args.len() {
        let val = next_arg(args, i, &args[i])?;
        match args[i].as_str() {
            "--warmup" => warmup = val.parse().map_err(|_| "bad --warmup")?,
            "--iters" => iters = val.parse().map_err(|_| "bad --iters")?,
            "--blocks" => blocks = parse_block_sizes(val)?,
            "--filter-taps" => filter_taps = Some(val.parse().map_err(|_| "bad --filter-taps")?),
            "--excitation" => excitation = Some(parse_excitation(val)?),
            "--checkpoint" => checkpoint = Some(PathBuf::from(val)),
            "--recipe-hash" => recipe_hash = Some(val.to_owned()),
            "--active-rank" => active_rank = Some(PathBuf::from(val)),
            other => return Err(format!("unknown profile flag: {other}")),
        }
        i += 2;
    }
    let target = match (checkpoint, recipe_hash) {
        (Some(dir), Some(recipe_hash)) => {
            ensure!(
                filter_taps.is_none() && excitation.is_none(),
                "--filter-taps and --excitation cannot be combined with --checkpoint"
            );
            ProfileTarget::Checkpoint {
                dir,
                recipe_hash,
                active_rank,
            }
        }
        (None, None) => {
            ensure!(
                active_rank.is_none(),
                "--active-rank requires --checkpoint and --recipe-hash"
            );
            ProfileTarget::Synthetic {
                filter_taps: filter_taps.unwrap_or(63),
                excitation: excitation.unwrap_or(NoiseBandExcitation::Shared),
            }
        }
        _ => return Err("--checkpoint and --recipe-hash must be provided together".to_owned()),
    };
    Ok(ProfileArgs {
        warmup,
        iters,
        blocks,
        target,
    })
}

fn layout_name_for_channels(channels: usize) -> Result<&'static str, String> {
    match channels {
        1 => Ok("mono"),
        2 => Ok("stereo"),
        other => Err(format!(
            "unsupported channel count {other} (expected 1 or 2)"
        )),
    }
}

fn count_wrap_pushes(
    amp_frames_per_push: u64,
    hop: u64,
    noise_len: usize,
    warmup: usize,
    timed: usize,
) -> Result<WrapPushCounts, String> {
    ensure!(
        amp_frames_per_push > 0 && hop > 0 && noise_len > 0,
        "wrap geometry requires positive amp_frames_per_push, hop, and noise_len"
    );
    let nl = u64::try_from(noise_len).map_err(|_| "noise_len overflow")?;
    let total = warmup
        .checked_add(timed)
        .ok_or("wrap push count overflow")?;
    let (mut has_held, mut rendered, mut warmup_wraps, mut timed_wraps) = (false, 0u64, 0, 0);
    for step in 0..total {
        let full = amp_frames_per_push
            .checked_add(u64::from(has_held))
            .ok_or("amp frame overflow")?;
        has_held = true;
        let renderable = full - 1;
        if renderable > 0 {
            let phase = rendered.checked_mul(hop).ok_or("phase overflow")?;
            let render_samples = full.checked_mul(hop).ok_or("render_samples overflow")?;
            if render_samples > nl - (phase % nl) {
                if step < warmup {
                    warmup_wraps += 1;
                } else {
                    timed_wraps += 1;
                }
            }
            rendered = rendered
                .checked_add(renderable)
                .ok_or("rendered_amp_frames overflow")?;
        }
    }
    Ok(WrapPushCounts {
        warmup_wrap_pushes: warmup_wraps,
        timed_wrap_pushes: timed_wraps,
    })
}

fn validate_profile_common_args(
    warmup: usize,
    iters: usize,
    blocks: &[u64],
) -> Result<u64, String> {
    ensure!(iters > 0 && !blocks.is_empty(), "invalid --iters/--blocks");
    let total = warmup.checked_add(iters).ok_or("warmup + iters overflow")?;
    ensure!(
        (2..=MAX_PROFILE_PUSHES).contains(&total),
        "warmup + iters ({total}) outside 2..={MAX_PROFILE_PUSHES}"
    );
    ensure!(blocks.iter().all(|&b| b > 0), "block size must be non-zero");
    Ok(total as u64)
}

fn validate_profile_workload_for_config(
    warmup: usize,
    iters: usize,
    blocks: &[u64],
    cfg: &VaeConfig,
    include_synthetic_rejoin: bool,
) -> Result<u64, String> {
    let total = validate_profile_common_args(warmup, iters, blocks)?;
    let total_u = usize::try_from(total).map_err(|_| "total pushes overflow")?;
    let _ = layout_name_for_channels(cfg.synth.channels)?;
    cfg.validate().map_err(err_str)?;
    let (stride, ch) = (cfg.encoder.total_stride(), cfg.synth.channels);
    ensure!(stride > 0, "encoder stride must be non-zero");
    let max_b =
        usize::try_from(*blocks.iter().max().expect("non-empty")).map_err(|_| "overflow")?;
    let min_b =
        usize::try_from(*blocks.iter().min().expect("non-empty")).map_err(|_| "overflow")?;
    let max_horizon = total.checked_mul(max_b as u64).ok_or("horizon overflow")?;
    ensure!(
        max_horizon <= MAX_QUALIFY_HORIZON_FRAMES,
        "profile horizon ({max_horizon}) exceeds ceiling {MAX_QUALIFY_HORIZON_FRAMES}"
    );
    let max_samples = usize::try_from(max_horizon)
        .ok()
        .and_then(|f| f.checked_mul(stride))
        .ok_or("profile sample overflow")?;
    let max_scalars = max_samples.checked_mul(ch).ok_or("profile PCM overflow")?;
    let max_act = checked_offline_decoder_activations(max_horizon as usize, &cfg.decoder)?;
    let cache_scalars = checked_streaming_decoder_cache_scalars(&cfg.decoder)?;
    let max_ws =
        checked_offline_synth_workspace(max_samples, ch, cfg.synth.bands, cfg.synth.noise_len)?;
    let max_stream_samples = max_b
        .checked_mul(stride)
        .and_then(|s| s.checked_add(cfg.synth.hop))
        .ok_or("streaming sample overflow")?;
    let offline_cat_segs = max_samples.div_ceil(cfg.synth.noise_len);
    let stream_cat_segs =
        checked_streaming_carrier_cat_segments(max_stream_samples, cfg.synth.noise_len)?;
    let min_block_samples = u64::try_from(
        min_b
            .checked_mul(stride)
            .ok_or("min block sample overflow")?,
    )
    .map_err(|_| "min block sample overflow")?;
    let rate = SampleRate::try_from(cfg.synth.sample_rate).map_err(err_str)?;
    let _ = profile_guarded_cue_spec(rate, min_block_samples, cfg.synth.hop as u64, warmup, iters)?;
    ensure!(
        max_scalars <= MAX_RETAINED_PCM_SCALARS
            && max_act <= MAX_OFFLINE_DECODER_ACTIVATION_SCALARS
            && cache_scalars <= MAX_STREAMING_DECODER_CACHE_SCALARS
            && max_ws <= MAX_OFFLINE_SYNTH_WORKSPACE_SCALARS
            && offline_cat_segs <= MAX_CARRIER_CAT_SEGMENTS
            && stream_cat_segs <= MAX_CARRIER_CAT_SEGMENTS,
        "profile workload exceeds ceiling"
    );
    if include_synthetic_rejoin {
        let motif_frames = max_b.checked_mul(2).ok_or("rejoin motif overflow")?;
        let cont_reps = loop_warmup_reps(&cfg.decoder, motif_frames)?
            .max(2)
            .checked_add(10)
            .ok_or("rejoin reps overflow")?
            .max(total_u.div_ceil(2));
        let rejoin_samples = cont_reps
            .checked_mul(motif_frames)
            .and_then(|f| f.checked_mul(stride))
            .ok_or("rejoin PCM overflow")?;
        let rejoin_scalars = rejoin_samples
            .checked_mul(ch)
            .ok_or("rejoin PCM overflow")?;
        let mut max_rejoin_nl = 0usize;
        for b in [min_b, max_b] {
            let nl = b
                .checked_mul(2)
                .and_then(|f| f.checked_mul(stride))
                .and_then(|s| s.checked_mul(8))
                .ok_or("rejoin noise overflow")?;
            let mut s = cfg.synth.clone();
            s.noise_len = nl;
            s.validate().map_err(err_str)?;
            max_rejoin_nl = nl;
        }
        let rejoin_ws =
            checked_offline_synth_workspace(rejoin_samples, ch, cfg.synth.bands, max_rejoin_nl)?;
        ensure!(
            rejoin_scalars <= MAX_RETAINED_PCM_SCALARS
                && rejoin_ws <= MAX_OFFLINE_SYNTH_WORKSPACE_SCALARS,
            "profile workload exceeds ceiling"
        );
    }
    Ok(total)
}

fn validate_profile_workload(
    warmup: usize,
    iters: usize,
    blocks: &[u64],
    filter_taps: usize,
    excitation: NoiseBandExcitation,
) -> Result<u64, String> {
    let cfg = production_pure_carrier_config(2, filter_taps, excitation);
    validate_profile_workload_for_config(warmup, iters, blocks, &cfg, true)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RejoinPlan {
    motif_frames: usize,
    motif_samples: usize,
    warmup_reps: usize,
    phase_return: usize,
    end_of_return: usize,
    cont_reps: usize,
}

fn plan_checkpoint_rejoin(
    cfg: &VaeConfig,
    block: u64,
    block_samples: u64,
    warmup: usize,
    iters: usize,
) -> Result<RejoinPlan, String> {
    let phase_return = 8usize;
    let block_u = usize::try_from(block).map_err(|_| "block size overflow")?;
    let bs_u = usize::try_from(block_samples).map_err(|_| "block_samples overflow")?;
    let (stride, nl) = (cfg.encoder.total_stride(), cfg.synth.noise_len);
    let period_unit = phase_return.checked_mul(bs_u).ok_or("rejoin overflow")?;
    if !nl.is_multiple_of(period_unit) {
        return Err(format!(
            "checkpoint noise_len {nl} is not divisible by {phase_return} * block_samples ({period_unit}) for an unmodified {phase_return}-repetition periodic loop"
        ));
    }
    let motif_samples = nl / phase_return;
    ensure!(
        motif_samples.is_multiple_of(stride) && motif_samples >= cfg.synth.hop,
        "checkpoint motif_samples {motif_samples} is incompatible with stride {stride} and hop {}",
        cfg.synth.hop
    );
    let motif_frames = motif_samples / stride;
    ensure!(
        motif_frames >= 2 && motif_frames.is_multiple_of(block_u),
        "checkpoint motif_frames {motif_frames} is incompatible with block {block}"
    );
    let warmup_reps = loop_warmup_reps(&cfg.decoder, motif_frames)?.max(1);
    let end_of_return = warmup_reps + phase_return + 1;
    let cont_reps = (end_of_return + 1).max((warmup + iters).div_ceil(motif_frames / block_u));
    let frames = cont_reps
        .checked_mul(motif_frames)
        .ok_or("rejoin overflow")?;
    let pushes = frames / block_u;
    let scalars = frames
        .checked_mul(stride)
        .and_then(|s| s.checked_mul(cfg.synth.channels))
        .ok_or("rejoin PCM overflow")?;
    ensure!(
        (frames as u64) <= MAX_QUALIFY_HORIZON_FRAMES
            && pushes <= MAX_PROFILE_PUSHES
            && scalars <= MAX_RETAINED_PCM_SCALARS,
        "unmodified checkpoint rejoin ({frames} frames, {pushes} pushes, {scalars} scalars) exceeds profile ceilings"
    );
    Ok(RejoinPlan {
        motif_frames,
        motif_samples,
        warmup_reps,
        phase_return,
        end_of_return,
        cont_reps,
    })
}

fn build_rejoin_loop_trajectory(
    clock: TimeBase,
    reps: usize,
    motif_frames: usize,
    dim: usize,
) -> Result<ControlTrajectory, String> {
    let half = (motif_frames / 2).max(1) as u64;
    let mut knots = Vec::with_capacity(reps * 2);
    for rep in 0..reps {
        let base = (rep * motif_frames) as u64;
        knots.push(knot(base, profile_coord(dim, [0.8, -0.4, 0.25, -0.1])));
        if half < motif_frames as u64 {
            knots.push(knot(
                base + half,
                profile_coord(dim, [-0.4, 0.2, 0.25, -0.1]),
            ));
        }
    }
    make_trajectory(
        clock,
        (reps * motif_frames) as u64,
        dim,
        ControlInterpolation::Hold,
        knots,
    )
}

#[allow(clippy::too_many_arguments)]
fn profile_block_fixed_and_guarded(
    layout: &'static str,
    cfg: &VaeConfig,
    cpu: &VaeCodec,
    wgpu: &VaeCodec,
    surface: &LatentControlSurface,
    block: u64,
    total_pushes: u64,
    warmup: usize,
    iters: usize,
    upsample: usize,
) -> Result<(ProfileCell, ProfileCell), String> {
    let clock = wgpu.time_base();
    let block_samples = clock.samples(Frames(block)).ok_or("overflow")?.get();
    let horizon = total_pushes.checked_mul(block).ok_or("horizon overflow")?;
    let amp_per_push = block
        .checked_mul(u64::try_from(upsample).map_err(|_| "upsample overflow")?)
        .ok_or("amp_frames overflow")?;
    let limits = generous_limits(
        block,
        horizon,
        surface.control_dim(),
        cfg.encoder.latent_dim,
        cfg.synth.channels,
        upsample,
        cfg.synth.hop,
    )?;
    let mk_cell = |mode, wraps, cpu_lat, wgpu_lat, parity| ProfileCell {
        layout,
        block_frames: block,
        block_samples,
        noise_len: cfg.synth.noise_len,
        mode,
        wrap_pushes: wraps,
        cpu_latency: cpu_lat,
        wgpu_latency: wgpu_lat,
        wgpu_vs_cpu: parity,
        wgpu_stream_vs_offline_max_abs: None,
        cue_match: None,
        cue_selected_push: None,
        rejoin_return_max_abs: None,
        rejoin_seam_diff_max_abs: None,
    };

    let fixed_traj = build_profile_fixed_trajectory(clock, horizon, surface.control_dim())?;
    let ((cpu_f, cpu_lat), (wgpu_f, wgpu_lat)) =
        time_fixed_pair(cpu, wgpu, surface, &fixed_traj, limits, warmup, Some(iters))?;
    let off_ctrl = fixed_traj
        .render(FramePosition::new(0), Frames(horizon))
        .map_err(err_str)?;
    let off_wgpu = decode_offline_controls(wgpu, surface, &off_ctrl)?;
    let wraps = count_wrap_pushes(
        amp_per_push,
        cfg.synth.hop as u64,
        cfg.synth.noise_len,
        warmup,
        wgpu_lat.samples,
    )?;
    let mut fixed = mk_cell(
        "control_runtime",
        wraps,
        cpu_lat,
        wgpu_lat,
        pcm_parity(&wgpu_f, &cpu_f)?,
    );
    fixed.wgpu_stream_vs_offline_max_abs = Some(pcm_parity(&wgpu_f, &off_wgpu)?.max_abs_diff);

    let (rel, edit) =
        build_profile_guarded_trajectories(clock, block, horizon, surface.control_dim())?;
    let cue = profile_guarded_cue_spec(
        clock.sample_rate(),
        block_samples,
        cfg.synth.hop as u64,
        warmup,
        iters,
    )?;
    let c_g = time_guarded_runtime(cpu, surface, &rel, &edit, cue, limits, warmup)?;
    let w_g = time_guarded_runtime(wgpu, surface, &rel, &edit, cue, limits, warmup)?;
    let cue_match = matches!(
        (c_g.status, w_g.status),
        (Some(ControlCueStatus::Selected(c)), Some(ControlCueStatus::Selected(w)))
            if c.window() == w.window() && c.input_cut() == w.input_cut() && c.finalized_pcm() == w.finalized_pcm()
    ) && c_g.cue_selected_push == w_g.cue_selected_push;
    let g_wraps = count_wrap_pushes(
        amp_per_push,
        cfg.synth.hop as u64,
        cfg.synth.noise_len,
        warmup,
        w_g.latency.samples,
    )?;
    let mut guard = mk_cell(
        "control_runtime_guarded",
        g_wraps,
        c_g.latency,
        w_g.latency,
        pcm_parity(&w_g.pcm, &c_g.pcm)?,
    );
    guard.cue_match = Some(cue_match);
    guard.cue_selected_push = w_g.cue_selected_push;
    Ok((fixed, guard))
}

#[allow(clippy::too_many_arguments)]
fn profile_block_rejoin(
    layout: &'static str,
    cfg: &VaeConfig,
    cpu: &VaeCodec,
    wgpu: &VaeCodec,
    surface: &LatentControlSurface,
    block: u64,
    plan: RejoinPlan,
    warmup: usize,
    iters: usize,
    upsample: usize,
) -> Result<ProfileCell, String> {
    let clock = wgpu.time_base();
    let block_samples = clock.samples(Frames(block)).ok_or("overflow")?.get();
    let ch = cfg.synth.channels;
    let cont = build_rejoin_loop_trajectory(
        clock,
        plan.cont_reps,
        plan.motif_frames,
        surface.control_dim(),
    )?;
    let stop = build_rejoin_loop_trajectory(
        clock,
        plan.end_of_return,
        plan.motif_frames,
        surface.control_dim(),
    )?;
    let limits = generous_limits(
        block,
        cont.span().frames().get(),
        surface.control_dim(),
        cfg.encoder.latent_dim,
        ch,
        upsample,
        cfg.synth.hop,
    )?;
    let ((c_c, c_lat), (w_c, w_lat)) =
        time_fixed_pair(cpu, wgpu, surface, &cont, limits, warmup, Some(iters))?;
    let (w_s, _) = time_fixed_runtime(wgpu, surface, &stop, limits, 0, None)?;
    let len = plan.motif_samples * ch;
    let (ref_s, ret_s, end_s) = (
        plan.warmup_reps * len,
        (plan.warmup_reps + plan.phase_return) * len,
        plan.end_of_return * len,
    );
    let held_s = end_s - cfg.synth.hop * ch;
    let (wc, ws) = (w_c.samples(), w_s.samples());
    let amp_per_push = block
        .checked_mul(u64::try_from(upsample).map_err(|_| "upsample overflow")?)
        .ok_or("amp_frames overflow")?;
    let wraps = count_wrap_pushes(
        amp_per_push,
        cfg.synth.hop as u64,
        cfg.synth.noise_len,
        warmup,
        w_lat.samples,
    )?;
    Ok(ProfileCell {
        layout,
        block_frames: block,
        block_samples,
        noise_len: cfg.synth.noise_len,
        mode: "live_timbre_rejoin",
        wrap_pushes: wraps,
        cpu_latency: c_lat,
        wgpu_latency: w_lat,
        wgpu_vs_cpu: pcm_parity(&w_c, &c_c)?,
        wgpu_stream_vs_offline_max_abs: None,
        cue_match: None,
        cue_selected_push: None,
        rejoin_return_max_abs: Some(max_abs_slice_diff(
            &wc[ref_s..ref_s + len],
            &wc[ret_s..ret_s + len],
        )),
        rejoin_seam_diff_max_abs: Some(max_abs_slice_diff(&ws[held_s..end_s], &wc[held_s..end_s])),
    })
}

fn run_profile(args: &[String]) -> Result<(), String> {
    let ProfileArgs {
        warmup,
        iters,
        blocks,
        target,
    } = parse_profile_args(args)?;
    let report = match target {
        ProfileTarget::Synthetic {
            filter_taps,
            excitation,
        } => {
            let total = validate_profile_workload(warmup, iters, &blocks, filter_taps, excitation)?;
            validate_vae_inference_backend(VaeInferenceBackend::Wgpu).map_err(err_str)?;
            let rss_kib_start = current_rss_kib();
            let surface = synthetic_surface(16, 4);
            let mut cells = Vec::new();
            for (ch, layout) in [(1usize, "mono"), (2usize, "stereo")] {
                let cfg = production_pure_carrier_config(ch, filter_taps, excitation);
                for &block in &blocks {
                    let (cpu, wgpu) = paired_profile_codecs(cfg.clone(), block)?;
                    let (fixed, guard) = profile_block_fixed_and_guarded(
                        layout, &cfg, &cpu, &wgpu, &surface, block, total, warmup, iters, 4,
                    )?;
                    let bs = fixed.block_samples as usize;
                    cells.extend([fixed, guard]);
                    let mut r_cfg = cfg.clone();
                    let (motif_frames, motif_samples, phase_return) =
                        (2 * block as usize, 2 * bs, 8);
                    r_cfg.synth.noise_len = phase_return * motif_samples;
                    let warmup_reps = loop_warmup_reps(&r_cfg.decoder, motif_frames)?.max(2);
                    let end_of_return = warmup_reps + phase_return + 1;
                    let cont_reps = (end_of_return + 1).max((warmup + iters).div_ceil(2));
                    let (r_cpu, r_wgpu) = paired_profile_codecs(r_cfg.clone(), block)?;
                    let plan = RejoinPlan {
                        motif_frames,
                        motif_samples,
                        warmup_reps,
                        phase_return,
                        end_of_return,
                        cont_reps,
                    };
                    cells.push(profile_block_rejoin(
                        layout, &r_cfg, &r_cpu, &r_wgpu, &surface, block, plan, warmup, iters, 4,
                    )?);
                }
            }
            ProfileReport {
                source: "synthetic",
                pinned_checkpoint: None,
                active_rank_artifact_fingerprint: None,
                sample_rate_hz: SAMPLE_RATE_HZ,
                encoder_stride: 32,
                latent_dim: 16,
                base_channels: 256,
                filter_taps,
                excitation,
                warmup_pushes: warmup,
                timed_pushes: iters,
                rss_kib_start,
                rss_kib_end: current_rss_kib(),
                cells,
                omitted_rejoin_cells: Vec::new(),
            }
        }
        ProfileTarget::Checkpoint {
            dir,
            recipe_hash,
            active_rank,
        } => {
            let _ = validate_profile_common_args(warmup, iters, &blocks)?;
            let recipe: RecipeFingerprint =
                serde_json::from_value(serde_json::json!(recipe_hash)).map_err(err_str)?;
            let preflight_meta = VaeCheckpointMeta::load_from_dir(&dir).map_err(err_str)?;
            ensure!(
                preflight_meta.provenance.recipe == recipe,
                "checkpoint recipe mismatch: expected {recipe}, got {}",
                preflight_meta.provenance.recipe
            );
            let total = validate_profile_workload_for_config(
                warmup,
                iters,
                &blocks,
                &preflight_meta.config,
                false,
            )?;
            validate_vae_inference_backend(VaeInferenceBackend::Wgpu).map_err(err_str)?;
            let (cpu_dev, wgpu_dev) = (
                helena_model::cpu_device(),
                helena_model::wgpu_device().map_err(err_str)?,
            );
            let (meta, probe_cpu, pinned) = load_pinned_vae(&dir, &recipe, &cpu_dev, None)?;
            let cfg = meta.config.clone();
            let layout = layout_name_for_channels(cfg.synth.channels)?;
            let _ = validate_profile_workload_for_config(warmup, iters, &blocks, &cfg, false)?;
            let upsample = probe_cpu.decoder().total_upsample();
            drop(probe_cpu);
            let (surface, ar_fp) = match active_rank {
                Some(path) => {
                    let (rank, fp) = load_active_rank_artifact(&path)?;
                    let dim = validate_active_rank_against_meta(&rank, &meta)?;
                    let s = LatentControlSurface::from_active_rank_parts(
                        &rank.mean,
                        &rank.components[..dim],
                        &rank.singular_values,
                        rank.observation_count,
                    )
                    .map_err(err_str)?;
                    (s, Some(fp))
                }
                None => (
                    synthetic_surface(cfg.encoder.latent_dim, cfg.encoder.latent_dim.min(4)),
                    None,
                ),
            };
            let rss_kib_start = current_rss_kib();
            let (mut cells, mut omitted_rejoin_cells) = (Vec::new(), Vec::new());
            for &block in &blocks {
                let (_, cv, _) = load_pinned_vae(&dir, &recipe, &cpu_dev, Some(&pinned))?;
                let (_, wv, _) = load_pinned_vae(&dir, &recipe, &wgpu_dev, Some(&pinned))?;
                let cpu =
                    VaeCodec::with_block(cv, cpu_dev.clone(), Frames(block)).map_err(err_str)?;
                let wgpu =
                    VaeCodec::with_block(wv, wgpu_dev.clone(), Frames(block)).map_err(err_str)?;
                let (fixed, guard) = profile_block_fixed_and_guarded(
                    layout, &cfg, &cpu, &wgpu, &surface, block, total, warmup, iters, upsample,
                )?;
                let bs = fixed.block_samples;
                cells.extend([fixed, guard]);
                match plan_checkpoint_rejoin(&cfg, block, bs, warmup, iters) {
                    Ok(plan) => cells.push(profile_block_rejoin(
                        layout, &cfg, &cpu, &wgpu, &surface, block, plan, warmup, iters, upsample,
                    )?),
                    Err(reason) => omitted_rejoin_cells.push(OmittedRejoinCell {
                        layout,
                        block_frames: block,
                        noise_len: cfg.synth.noise_len,
                        reason,
                    }),
                }
            }
            ProfileReport {
                source: "checkpoint",
                pinned_checkpoint: Some(pinned),
                active_rank_artifact_fingerprint: ar_fp,
                sample_rate_hz: cfg.synth.sample_rate,
                encoder_stride: cfg.encoder.total_stride(),
                latent_dim: cfg.encoder.latent_dim,
                base_channels: cfg.decoder.base_channels,
                filter_taps: cfg.synth.filter_taps,
                excitation: cfg.synth.excitation,
                warmup_pushes: warmup,
                timed_pushes: iters,
                rss_kib_start,
                rss_kib_end: current_rss_kib(),
                cells,
                omitted_rejoin_cells,
            }
        }
    };
    println!(
        "{}",
        serde_json::to_string_pretty(&report).map_err(err_str)?
    );
    Ok(())
}

fn profile_guarded_cue_spec(
    rate: SampleRate,
    block_samples: u64,
    hop: u64,
    warmup: usize,
    iters: usize,
) -> Result<ControlCueSpec, String> {
    let total_pushes = warmup.saturating_add(iters) as u64;
    ensure!(
        total_pushes >= 2,
        "guarded profile requires warmup + iters >= 2"
    );
    let latest = (total_pushes - 1)
        .checked_mul(block_samples)
        .and_then(|end| end.checked_sub(hop))
        .ok_or("guarded profile editable horizon underflowed")?;
    ensure!(latest > 0, "guarded profile has zero editable PCM samples");
    let win = block_samples.min(latest).max(1);
    let timed = (warmup as u64 + 1).saturating_mul(block_samples);
    let (start, region_len) = if timed.saturating_add(2 * win) <= latest {
        (timed, 2 * win)
    } else if timed.saturating_add(win) <= latest {
        (timed, win)
    } else if block_samples.saturating_add(win) <= latest {
        (block_samples, win)
    } else {
        (0, win)
    };
    let region = ObservationWindow::new(rate, PcmPosition::new(start), Samples(region_len))
        .map_err(err_str)?;
    ControlCueSpec::new(region, Samples(win), 0, -10.0).map_err(err_str)
}

fn load_pinned_vae(
    checkpoint: &Path,
    recipe: &RecipeFingerprint,
    device: &burn::tensor::Device,
    expected: Option<&PinnedCheckpointIdentity>,
) -> Result<(VaeCheckpointMeta, Vae, PinnedCheckpointIdentity), String> {
    let (meta, vae, weights_fp) =
        load_vae_with_weights_fingerprint(checkpoint, recipe, device).map_err(err_str)?;
    let identity = PinnedCheckpointIdentity {
        run_id: meta.provenance.run_id.clone(),
        step: meta.provenance.step,
        recipe_hash: meta.provenance.recipe.to_string(),
        metadata_fingerprint: Fingerprint::of(&meta).map_err(err_str)?.to_string(),
        weights_fingerprint: weights_fp.to_string(),
    };
    if let Some(pin) = expected {
        ensure!(
            &identity == pin,
            "checkpoint drifted: expected {pin:?}, got {identity:?}"
        );
    }
    Ok((meta, vae, identity))
}

fn load_active_rank_artifact(path: &Path) -> Result<(ActiveRankFile, String), String> {
    let bytes = helena_io::read_bounded(path, MAX_ACTIVE_RANK_BYTES).map_err(err_str)?;
    let artifact_fp = Fingerprint::try_from(sha256_hex(&bytes)).map_err(err_str)?;
    let rank: ActiveRankFile = serde_json::from_slice(&bytes).map_err(err_str)?;
    Ok((rank, artifact_fp.to_string()))
}

fn analyze_prefix_forgetting(
    left: &Pcm,
    right: &Pcm,
    join_latent_frame: u64,
    join_pcm_sample: u64,
    threshold: f32,
) -> PrefixForgettingReport {
    let ch = left.channels();
    let total_frames = left.frames().min(right.frames());
    let last_diff_frame = (0..total_frames)
        .rfind(|&frame| {
            let s = frame * ch;
            max_abs_slice_diff(&left.samples()[s..s + ch], &right.samples()[s..s + ch]) > threshold
        })
        .map(|f| f as u64);
    let status = match last_diff_frame {
        None => PrefixForgetStatus::IdenticalThroughout,
        Some(last) if (last + 1).max(join_pcm_sample) < total_frames as u64 => {
            let sample = (last + 1).max(join_pcm_sample);
            PrefixForgetStatus::Settled {
                sample,
                samples_after_join: sample - join_pcm_sample,
                settled_suffix_frames: total_frames as u64 - sample,
            }
        }
        Some(last) => PrefixForgetStatus::Unresolved {
            last_diff_sample: last,
        },
    };
    PrefixForgettingReport {
        join_latent_frame,
        join_pcm_sample,
        threshold_abs: threshold,
        status,
    }
}

fn prepare_staged_output_dir(out_dir: &Path) -> Result<(StagedDir, OsString), String> {
    ensure!(out_dir.symlink_metadata().is_err(), "out-dir exists");
    let dest = out_dir
        .file_name()
        .ok_or("out-dir needs a name")?
        .to_os_string();
    let parent = out_dir
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    if !parent.exists() {
        std::fs::create_dir_all(parent).map_err(err_str)?;
    }
    let stage = OwnerExclusiveDir::open(parent)
        .and_then(|d| d.create_staging_dir("wgpu-qual-renders"))
        .map_err(err_str)?;
    Ok((stage, dest))
}

fn write_wav_24bit_staged(
    stage: &mut StagedDir,
    name: &str,
    pcm: &Pcm,
    scale: f32,
) -> Result<f64, String> {
    let spec = hound::WavSpec {
        channels: u16::try_from(pcm.channels()).map_err(err_str)?,
        sample_rate: pcm.rate().get(),
        bits_per_sample: 24,
        sample_format: hound::SampleFormat::Int,
    };
    let (mut peak, mut cursor) = (0.0f64, Cursor::new(Vec::new()));
    let mut writer = hound::WavWriter::new(&mut cursor, spec).map_err(err_str)?;
    for &sample in pcm.samples() {
        let s = (f64::from(sample) * f64::from(scale)).clamp(-1.0, 1.0);
        peak = peak.max(s.abs());
        let q = if s <= -1.0 {
            PCM24_MIN
        } else {
            (s * PCM24_MAX).round().clamp(PCM24_MIN, PCM24_MAX)
        };
        writer.write_sample(q as i32).map_err(err_str)?;
    }
    writer.finalize().map_err(err_str)?;
    let bytes = cursor.into_inner();
    stage
        .write_new_atomic(name, |f| f.write_all(&bytes))
        .map_err(err_str)?;
    Ok(if peak > 0.0 {
        20.0 * peak.log10()
    } else {
        -160.0
    })
}

#[derive(Serialize)]
struct DeltaAnalysis {
    earliest_affected_pcm_sample: Option<u64>,
    onset_first_diff_from_earliest_samples: Option<u64>,
    onset_first_diff_signed_from_nominal_samples: Option<i64>,
    onset_10pct_peak_from_earliest_samples: Option<u64>,
    sustained_settling_10pct_samples: Option<u64>,
    peak_abs_delta: f32,
    delta_rms: f64,
    mean_signed_delta: f64,
}

fn profile_coord(control_dim: usize, vals: [f32; 4]) -> Vec<f32> {
    (0..control_dim).map(|i| vals[i % vals.len()]).collect()
}

fn build_profile_fixed_trajectory(
    clock: TimeBase,
    horizon: u64,
    dim: usize,
) -> Result<ControlTrajectory, String> {
    let (k0, k1, k2) = (
        profile_coord(dim, [-1.0, 0.5, 0.0, 0.25]),
        profile_coord(dim, [1.0, -0.5, 0.75, -0.25]),
        profile_coord(dim, [-0.5, 1.0, -0.5, 0.5]),
    );
    let knots = match horizon {
        0..=1 => vec![knot(0, k0)],
        2 => vec![knot(0, k0), knot(1, k1)],
        _ => vec![
            knot(0, k0),
            knot(horizon / 3, k1),
            knot((2 * horizon) / 3, k2),
        ],
    };
    make_trajectory(clock, horizon, dim, ControlInterpolation::Linear, knots)
}

fn build_profile_guarded_trajectories(
    clock: TimeBase,
    block: u64,
    horizon: u64,
    dim: usize,
) -> Result<(ControlTrajectory, ControlTrajectory), String> {
    let k0 = vec![knot(0, profile_coord(dim, [0.25, -0.25, 0.1, 0.0]))];
    let release = make_trajectory(clock, horizon, dim, ControlInterpolation::Hold, k0)?;
    let second = (block * 4).min(horizon.saturating_sub(1));
    let mut knots = vec![knot(0, profile_coord(dim, [1.5, 0.5, -0.5, 0.25]))];
    if second > 0 {
        knots.push(knot(second, profile_coord(dim, [-1.0, 1.0, 0.5, -0.5])));
    }
    let edit = make_trajectory(clock, horizon, dim, ControlInterpolation::Linear, knots)?;
    Ok((release, edit))
}

fn err_str<E: std::fmt::Display>(e: E) -> String {
    e.to_string()
}

fn validate_active_rank_against_meta(
    rank: &ActiveRankFile,
    meta: &VaeCheckpointMeta,
) -> Result<usize, String> {
    let expected_recipe = meta.provenance.recipe.to_string();
    let d = meta.config.encoder.latent_dim;
    let c = &rank.checkpoint;
    ensure!(c.run_id == meta.provenance.run_id, "run_id mismatch");
    ensure!(c.step == meta.provenance.step, "step mismatch");
    ensure!(c.recipe_hash == expected_recipe, "recipe_hash mismatch");
    ensure!(rank.latent_dim == d, "latent_dim mismatch");
    ensure!(rank.mean.len() == d, "mean width mismatch");
    ensure!(
        rank.active_rank <= d,
        "active_rank exceeds checkpoint latent_dim"
    );
    ensure!(rank.active_rank >= 2, "requires active_rank >= 2");
    ensure!(
        rank.active_rank < rank.observation_count,
        "active_rank >= observation_count"
    );
    ensure!(
        rank.components.len() >= rank.active_rank,
        "fewer component(s) than active_rank"
    );
    ensure!(
        rank.components.len() <= d,
        "component(s) exceeding checkpoint latent_dim"
    );
    ensure!(
        rank.singular_values.len() >= rank.components.len() && rank.singular_values.len() <= d,
        "singular_values count invalid"
    );
    // Validate the full declared active prefix before capping to four controls.
    let active_comps = &rank.components[..rank.active_rank];
    let active_sv = &rank.singular_values[..rank.active_rank];
    let _ = LatentControlSurface::from_active_rank_parts(
        &rank.mean,
        active_comps,
        &rank.singular_values,
        rank.observation_count,
    )
    .map_err(|e| format!("invalid active-rank prefix: {e}"))?;
    for i in 0..rank.active_rank {
        let norm = active_comps[i].iter().map(|v| v * v).sum::<f64>().sqrt();
        ensure!((norm - 1.0).abs() <= 1e-3, "component {i} unit norm {norm}");
        if i > 0 {
            ensure!(active_sv[i - 1] >= active_sv[i] - 1e-12, "not descending");
        }
        for j in (i + 1)..rank.active_rank {
            let dot: f64 = active_comps[i]
                .iter()
                .zip(&active_comps[j])
                .map(|(a, b)| a * b)
                .sum();
            ensure!(dot.abs() <= 1e-3, "not orthogonal");
        }
    }
    Ok(rank.active_rank.min(4))
}

fn checked_offline_synth_workspace(
    samples: usize,
    channels: usize,
    bands: usize,
    noise_len: usize,
) -> Result<usize, String> {
    let n = noise_len.max(1);
    samples
        .div_ceil(n)
        .checked_mul(n)
        .and_then(|t| t.checked_mul(channels.max(1)))
        .and_then(|s| s.checked_mul(bands.max(1)))
        .ok_or_else(|| "offline carrier workspace overflow".to_owned())
}

/// Worst-case number of slices concatenated by `NoiseBandSynth::noise_from`
/// across any modular phase offset for a streaming `samples`-wide window.
fn checked_streaming_carrier_cat_segments(
    samples: usize,
    noise_len: usize,
) -> Result<usize, String> {
    ensure!(noise_len > 0, "noise_len must be non-zero");
    samples
        .div_ceil(noise_len)
        .checked_add(1)
        .ok_or_else(|| "carrier concatenation segment count overflow".to_owned())
}

fn checked_offline_decoder_activations(
    frames: usize,
    decoder: &DecoderConfig,
) -> Result<usize, String> {
    let km1 = decoder.kernel_size.saturating_sub(1);
    let max_dil = decoder.dilations.iter().copied().max().unwrap_or(1).max(1);
    let res_pad = km1.checked_mul(max_dil).ok_or("decoder pad overflow")?;
    let (mut t, mut ch) = (frames, decoder.base_channels.max(1));
    let in_pad = t
        .checked_add(km1)
        .and_then(|n| n.checked_mul(decoder.latent_dim.max(1)))
        .ok_or("decoder input overflow")?;
    let mut peak = in_pad.max(t.checked_mul(ch).ok_or("decoder activation overflow")?);
    for stage in &decoder.stages {
        let up_in = t
            .checked_add(km1)
            .and_then(|n| n.checked_mul(ch))
            .ok_or("upsample overflow")?;
        t = t
            .checked_mul(stage.ratio.max(1))
            .ok_or("decoder upsample overflow")?;
        ch = stage.out_channels.max(1);
        let res_in = t
            .checked_add(res_pad)
            .and_then(|n| n.checked_mul(ch))
            .ok_or("res overflow")?;
        peak = peak.max(up_in).max(res_in);
    }
    let head = t
        .checked_mul(decoder.head_channels().max(1))
        .ok_or("decoder head overflow")?;
    Ok(peak.max(head))
}

/// Aggregate f32 scalar count across every persistent left-context cache in
/// `Decoder::empty_cache(1, device)` (input conv, per-stage sub-pixel upsample
/// conv, and per-stage dilated residual convs; pointwise conv2 and head have
/// zero left context).
fn checked_streaming_decoder_cache_scalars(decoder: &DecoderConfig) -> Result<usize, String> {
    decoder.validate().map_err(err_str)?;
    let km1 = decoder.kernel_size.saturating_sub(1);
    let mut total = km1
        .checked_mul(decoder.latent_dim)
        .ok_or("decoder input cache overflow")?;
    let mut width = decoder.base_channels;
    for stage in &decoder.stages {
        let up_cache = km1
            .checked_mul(width)
            .ok_or("decoder upsample cache overflow")?;
        total = total
            .checked_add(up_cache)
            .ok_or("decoder streaming cache overflow")?;
        width = stage.out_channels;
        for &dilation in &decoder.dilations {
            let res_cache = km1
                .checked_mul(dilation)
                .and_then(|ctx| ctx.checked_mul(width))
                .ok_or("decoder residual cache overflow")?;
            total = total
                .checked_add(res_cache)
                .ok_or("decoder streaming cache overflow")?;
        }
    }
    Ok(total)
}

fn loop_warmup_reps(decoder: &DecoderConfig, motif_frames: usize) -> Result<usize, String> {
    if motif_frames == 0 {
        return Err("motif_frames must be non-zero".to_owned());
    }
    let rf = decoder
        .plan()
        .map_err(err_str)?
        .receptive_field()
        .map_err(err_str)?;
    let rf_usize = usize::try_from(rf).map_err(|_| "decoder receptive field overflows usize")?;
    Ok(rf_usize.div_ceil(motif_frames).max(1))
}

#[derive(Debug)]
struct QualifyGeometry {
    slot_frames: u64,
    horizon_frames: u64,
    cut_frame: u64,
    cut_sample: u64,
    reversal_frame: u64,
    reversal_sample: u64,
    attack_end_frame: u64,
    obs_spec: ControlObservationSpec,
    cue_region: ObservationWindow,
    cue_window_samples: u64,
    motif_frames: usize,
    motif_samples: usize,
    warmup_reps: usize,
}

impl QualifyGeometry {
    fn from_clock(
        clock: TimeBase,
        channels: usize,
        bands: usize,
        decoder: &DecoderConfig,
        noise_len: usize,
        hop: usize,
    ) -> Result<Self, String> {
        let (stride, rate) = (u64::from(clock.stride().get()), clock.sample_rate());
        let slot_frames = (u64::from(rate.get()) / 4) / stride;
        ensure!(slot_frames >= 5, "too few slot frames ({slot_frames})");
        let horizon_frames = slot_frames.checked_mul(6).ok_or("horizon overflow")?;
        ensure!(
            horizon_frames <= MAX_QUALIFY_HORIZON_FRAMES,
            "horizon exceeds ceiling"
        );
        let total_samples = clock
            .samples(Frames(horizon_frames))
            .ok_or("sample overflow")?
            .get();
        let ch = channels.max(1);
        let total_scalars = usize::try_from(total_samples)
            .ok()
            .and_then(|s| s.checked_mul(ch))
            .ok_or("retained PCM overflow")?;
        ensure!(
            total_scalars <= MAX_RETAINED_PCM_SCALARS,
            "render exceeds ceiling"
        );
        let (cut_frame, reversal_frame, attack_end_frame) =
            (slot_frames * 2, slot_frames * 3, (slot_frames * 4) / 5);
        let (cut_sample, reversal_sample) = (cut_frame * stride, reversal_frame * stride);
        let (base_start, base_len, short_len) = (
            total_samples / 15,
            (2 * total_samples) / 15,
            total_samples / 15,
        );
        let (w1, w2, w3) = (
            (5 * total_samples) / 12,
            (7 * total_samples) / 12,
            (7 * total_samples) / 9,
        );
        ensure!(
            base_len > 0
                && short_len > 0
                && base_start + base_len <= cut_sample
                && w3 + base_len <= total_samples,
            "observation windows exceed horizon ({total_samples})"
        );
        let mk_win =
            |s, l| ObservationWindow::new(rate, PcmPosition::new(s), Samples(l)).map_err(err_str);
        let max_win_scalars = (base_len as usize)
            .checked_mul(ch)
            .ok_or("window overflow")?
            .max(32_768);
        let obs_spec = ControlObservationSpec::new(
            clock,
            mk_win(base_start, base_len)?,
            vec![
                mk_win(cut_sample, short_len)?,
                mk_win(w1, base_len)?,
                mk_win(w2, base_len)?,
                mk_win(w3, base_len)?,
            ],
            NonZeroUsize::new(5).expect("nonzero"),
            Samples(1),
            ControlObservationLimits::new(8, max_win_scalars, 64).map_err(err_str)?,
        )
        .map_err(err_str)?;

        let (cue_start, cue_window_samples) = ((4 * total_samples) / 15, total_samples / 30);
        let cue_len = cue_window_samples.saturating_mul(4);
        let latest_editable = total_samples
            .saturating_sub(QUALIFY_BLOCK * stride)
            .saturating_sub(hop as u64);
        ensure!(
            cue_window_samples > 0 && cue_start + cue_len <= latest_editable,
            "guarded cue exceeds horizon"
        );
        let cue_region = mk_win(cue_start, cue_len)?;
        let _ = ControlCueSpec::new(cue_region, Samples(cue_window_samples), 0, 0.0)
            .map_err(err_str)?;

        let stride_u = stride as usize;
        ensure!(
            noise_len.is_multiple_of(8 * stride_u) && noise_len / (8 * stride_u) >= 3,
            "invalid loop noise_len"
        );
        let motif_frames = (noise_len / 8) / stride_u;
        ensure!(
            (motif_frames as u64).is_multiple_of(LOOP_BLOCK),
            "motif_frames not divisible by loop block"
        );
        let motif_samples = motif_frames * stride_u;
        let warmup_reps = loop_warmup_reps(decoder, motif_frames)?;
        let loop_frames = warmup_reps
            .checked_add(10)
            .and_then(|r| r.checked_mul(motif_frames))
            .ok_or("loop overflow")?;
        let horizon_u = usize::try_from(horizon_frames).map_err(|_| "horizon overflow")?;
        let d = decoder.latent_dim.max(1);
        let interp_latent = horizon_u.checked_mul(d).ok_or("latent overflow")?;
        let loop_latent = loop_frames.checked_mul(d).ok_or("loop latent overflow")?;
        let loop_samples = loop_frames
            .checked_mul(stride_u)
            .ok_or("loop sample overflow")?;
        let loop_scalars = loop_samples.checked_mul(ch).ok_or("loop PCM overflow")?;
        let join_scalars = 512usize
            .checked_mul(stride_u)
            .and_then(|s| s.checked_mul(ch))
            .ok_or("join overflow")?;
        let interp_ws = checked_offline_synth_workspace(
            usize::try_from(total_samples).map_err(|_| "sample overflow")?,
            channels,
            bands,
            noise_len,
        )?;
        let loop_ws = checked_offline_synth_workspace(loop_samples, channels, bands, noise_len)?;
        let interp_act = checked_offline_decoder_activations(horizon_u, decoder)?;
        let loop_act = checked_offline_decoder_activations(loop_frames, decoder)?;
        ensure!(
            (loop_frames as u64) <= MAX_QUALIFY_HORIZON_FRAMES
                && [interp_latent, loop_latent, loop_scalars, join_scalars]
                    .into_iter()
                    .all(|n| n <= MAX_RETAINED_PCM_SCALARS)
                && interp_ws <= MAX_OFFLINE_SYNTH_WORKSPACE_SCALARS
                && loop_ws <= MAX_OFFLINE_SYNTH_WORKSPACE_SCALARS
                && interp_act <= MAX_OFFLINE_DECODER_ACTIVATION_SCALARS
                && loop_act <= MAX_OFFLINE_DECODER_ACTIVATION_SCALARS,
            "offline/loop workload exceeds ceiling"
        );

        Ok(Self {
            slot_frames,
            horizon_frames,
            cut_frame,
            cut_sample,
            reversal_frame,
            reversal_sample,
            attack_end_frame,
            obs_spec,
            cue_region,
            cue_window_samples,
            motif_frames,
            motif_samples,
            warmup_reps,
        })
    }
}

fn first_differing_latent_frame(a: &FrameSeq, b: &FrameSeq) -> Option<u64> {
    (0..a.frames().min(b.frames()))
        .find(|&f| a.frame(f) != b.frame(f))
        .map(|f| f as u64)
}

fn analyze_delta(
    edit: &Pcm,
    reference: &Pcm,
    nominal_cut_sample: u64,
    earliest_affected_pcm_sample: Option<u64>,
) -> DeltaAnalysis {
    let ch = edit.channels();
    let total_frames = edit.frames();
    let start =
        earliest_affected_pcm_sample.map_or(total_frames, |e| (e as usize).min(total_frames));
    let frame_diff = |frame: usize| {
        let s = frame * ch;
        max_abs_slice_diff(&edit.samples()[s..s + ch], &reference.samples()[s..s + ch])
    };
    let (mut peak_abs, mut sum_sq, mut sum_signed, mut count, mut first_diff) =
        (0.0f32, 0.0f64, 0.0f64, 0usize, None);
    for frame in start..total_frames {
        let (s, frame_max) = (frame * ch, frame_diff(frame));
        for c in 0..ch {
            let d = f64::from(edit.samples()[s + c] - reference.samples()[s + c]);
            sum_sq += d * d;
            sum_signed += d;
            count += 1;
        }
        if first_diff.is_none() && frame_max > ONSET_ABS_THRESHOLD {
            first_diff = Some(frame as u64);
        }
        peak_abs = peak_abs.max(frame_max);
    }
    let thresh_10pct = peak_abs * 0.10;
    let onset_10pct = (thresh_10pct > 1e-6)
        .then(|| {
            (start..total_frames)
                .position(|f| frame_diff(f) >= thresh_10pct)
                .map(|o| o as u64)
        })
        .flatten();

    // Sustained settling: earliest 256-sample window from which that window and
    // every subsequent full window stay within +/-10% of steady tail RMS.
    let win = 256usize;
    let post_frames = total_frames.saturating_sub(start);
    let mut sustained_settling = None;
    if post_frames >= win * 8 {
        let tail_rms =
            window_delta_rms(edit, reference, start + (post_frames * 3) / 4, total_frames);
        if tail_rms > 1e-6 {
            let num_windows = post_frames / win;
            let last_excursion = (0..num_windows).rfind(|&w| {
                let r = window_delta_rms(edit, reference, start + w * win, start + (w + 1) * win);
                (r - tail_rms).abs() > 0.10 * tail_rms
            });
            sustained_settling = match last_excursion {
                None => Some(0),
                Some(idx) if idx + 1 < num_windows => Some(((idx + 1) * win) as u64),
                Some(_) => None,
            };
        }
    }
    let (delta_rms, mean_signed_delta) = if count > 0 {
        ((sum_sq / count as f64).sqrt(), sum_signed / count as f64)
    } else {
        (0.0, 0.0)
    };
    DeltaAnalysis {
        earliest_affected_pcm_sample,
        onset_first_diff_from_earliest_samples: earliest_affected_pcm_sample
            .and_then(|e| first_diff.map(|f| f - e)),
        onset_first_diff_signed_from_nominal_samples: first_diff
            .map(|f| f as i64 - nominal_cut_sample as i64),
        onset_10pct_peak_from_earliest_samples: onset_10pct,
        sustained_settling_10pct_samples: sustained_settling,
        peak_abs_delta: peak_abs,
        delta_rms,
        mean_signed_delta,
    }
}

fn slice_rms_diff(a: &[f32], b: &[f32]) -> f64 {
    let n = a.len().min(b.len());
    if n == 0 {
        return 0.0;
    }
    let sq: f64 = a[..n]
        .iter()
        .zip(&b[..n])
        .map(|(&x, &y)| f64::from(x - y).powi(2))
        .sum();
    (sq / n as f64).sqrt()
}

fn window_delta_rms(edit: &Pcm, release: &Pcm, start_frame: usize, end_frame: usize) -> f64 {
    let (lo, hi) = (start_frame * edit.channels(), end_frame * edit.channels());
    slice_rms_diff(&edit.samples()[lo..hi], &release.samples()[lo..hi])
}

fn signed_delta_cosine(a: &Pcm, b: &Pcm, release: &Pcm, cut_sample: u64) -> Option<f64> {
    let cut = (cut_sample as usize) * a.channels();
    let (mut dot, mut na, mut nb) = (0.0f64, 0.0f64, 0.0f64);
    for i in cut..a.samples().len() {
        let da = f64::from(a.samples()[i] - release.samples()[i]);
        let db = f64::from(b.samples()[i] - release.samples()[i]);
        dot += da * db;
        na += da * da;
        nb += db * db;
    }
    (na > 0.0 && nb > 0.0).then(|| dot / (na.sqrt() * nb.sqrt()))
}

fn step_intervention_specs(control_dim: usize) -> Vec<(&'static str, &'static str, Vec<f32>)> {
    let mut specs = Vec::with_capacity(4);
    for (name, wav, axis, value) in [
        ("step_pos_pc0", "02_step_pos_pc0.wav", 0usize, 2.0f32),
        ("step_neg_pc0", "03_step_neg_pc0.wav", 0usize, -2.0f32),
        ("step_pos_pc1", "02b_step_pos_pc1.wav", 1usize, 2.0f32),
    ] {
        let mut coord = vec![0.0f32; control_dim];
        if axis < control_dim {
            coord[axis] = value;
        }
        specs.push((name, wav, coord));
    }
    if control_dim > 2 {
        let mut pc2 = vec![0.0f32; control_dim];
        pc2[2] = 2.0;
        specs.push(("step_pos_pc2", "02c_step_pos_pc2.wav", pc2));
    }
    specs
}

fn verify_guarded_miss(
    wgpu: Option<ControlCueStatus>,
    cpu: Option<ControlCueStatus>,
) -> Result<(), String> {
    let ok = matches!(
        (wgpu, cpu),
        (
            Some(ControlCueStatus::NoMatch),
            Some(ControlCueStatus::NoMatch)
        )
    );
    ensure!(ok, "guarded miss failed: wgpu={wgpu:?}, cpu={cpu:?}");
    Ok(())
}

fn render_stream_all(
    codec: &VaeCodec,
    surface: &LatentControlSurface,
    trajectory: &ControlTrajectory,
    limits: ControlRuntimeLimits,
) -> Result<Pcm, String> {
    time_fixed_runtime(codec, surface, trajectory, limits, 0, None).map(|(pcm, _)| pcm)
}

fn run_qualify(args: &[String]) -> Result<(), String> {
    let (mut checkpoint, mut recipe_hash, mut active_rank_path, mut out_dir) =
        (None, None, None, None);
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--checkpoint" => checkpoint = Some(PathBuf::from(next_arg(args, i, "--checkpoint")?)),
            "--recipe-hash" => recipe_hash = Some(next_arg(args, i, "--recipe-hash")?.to_owned()),
            "--active-rank" => {
                active_rank_path = Some(PathBuf::from(next_arg(args, i, "--active-rank")?));
            }
            "--out-dir" => out_dir = Some(PathBuf::from(next_arg(args, i, "--out-dir")?)),
            other => return Err(format!("unknown qualify flag: {other}")),
        }
        i += 2;
    }
    let checkpoint = checkpoint.ok_or("missing --checkpoint")?;
    let recipe_str = recipe_hash.ok_or("missing --recipe-hash")?;
    let active_rank_path = active_rank_path.ok_or("missing --active-rank")?;
    let out_dir = out_dir.ok_or("missing --out-dir")?;
    let (mut stage, dest_name) = prepare_staged_output_dir(&out_dir)?;

    validate_vae_inference_backend(VaeInferenceBackend::Wgpu).map_err(err_str)?;
    let recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(recipe_str)).map_err(err_str)?;
    let (rank, active_rank_artifact_fingerprint) = load_active_rank_artifact(&active_rank_path)?;
    let (cpu_device, wgpu_device) = (
        helena_model::cpu_device(),
        helena_model::wgpu_device().map_err(err_str)?,
    );
    let (meta, cpu_vae, pinned) = load_pinned_vae(&checkpoint, &recipe, &cpu_device, None)?;
    let control_dim = validate_active_rank_against_meta(&rank, &meta)?;
    let surface = LatentControlSurface::from_active_rank_parts(
        &rank.mean,
        &rank.components[..control_dim],
        &rank.singular_values,
        rank.observation_count,
    )
    .map_err(err_str)?;
    let (_, wgpu_vae, _) = load_pinned_vae(&checkpoint, &recipe, &wgpu_device, Some(&pinned))?;
    let (channels, latent_dim, stride, upsample, noise_len, hop) = (
        meta.config.synth.channels,
        meta.config.encoder.latent_dim,
        meta.config.encoder.total_stride(),
        cpu_vae.decoder().total_upsample(),
        meta.config.synth.noise_len,
        meta.config.synth.hop,
    );
    let stride_nz =
        NonZeroU32::new(u32::try_from(stride).map_err(|_| "encoder stride overflows u32")?)
            .ok_or("encoder stride must be non-zero")?;
    let qualify_clock = TimeBase::new(
        SampleRate::try_from(meta.config.synth.sample_rate).map_err(err_str)?,
        stride_nz,
    );
    let geom = QualifyGeometry::from_clock(
        qualify_clock,
        channels,
        meta.config.synth.bands,
        &meta.config.decoder,
        noise_len,
        hop,
    )?;

    let coord = |c0: f32, c1: f32| {
        let mut v = vec![0.0f32; control_dim];
        v[0] = c0;
        if control_dim > 1 {
            v[1] = c1;
        }
        v
    };

    let make_lim = |b, h| generous_limits(b, h, control_dim, latent_dim, channels, upsample, hop);

    let load_pinned_pair = |blk: u64| -> Result<(VaeCodec, VaeCodec), String> {
        let (_, cv, _) = load_pinned_vae(&checkpoint, &recipe, &cpu_device, Some(&pinned))?;
        let (_, wv, _) = load_pinned_vae(&checkpoint, &recipe, &wgpu_device, Some(&pinned))?;
        Ok((
            VaeCodec::with_block(cv, cpu_device.clone(), Frames(blk)).map_err(err_str)?,
            VaeCodec::with_block(wv, wgpu_device.clone(), Frames(blk)).map_err(err_str)?,
        ))
    };

    // 0. Measure checkpoint real-time latency across block sizes 1, 2, 3, 6.
    let mut latency_by_block = Vec::new();
    for &block in &BLOCK_SIZES {
        let (c_codec, w_codec) = load_pinned_pair(block)?;
        let horizon = 56 * block;
        let traj = make_trajectory(
            w_codec.time_base(),
            horizon,
            control_dim,
            ControlInterpolation::Linear,
            vec![knot(0, coord(0.0, 0.0)), knot(horizon / 2, coord(2.0, 0.0))],
        )?;
        let ((_, c_lat), (_, w_lat)) = time_fixed_pair(
            &c_codec,
            &w_codec,
            &surface,
            &traj,
            make_lim(block, horizon)?,
            8,
            Some(48),
        )?;
        latency_by_block.push(CheckpointLatencyCell {
            block_frames: block,
            buffer_deadline_ms: w_lat.buffer_deadline_ms,
            wgpu_p50_ms: w_lat.p50_ms,
            wgpu_p95_ms: w_lat.p95_ms,
            wgpu_p99_ms: w_lat.p99_ms,
            wgpu_max_ms: w_lat.max_ms,
            cpu_p50_ms: c_lat.p50_ms,
            cpu_p99_ms: c_lat.p99_ms,
        });
    }

    // Use QUALIFY_BLOCK for expressive qualification renders with clock-derived geometry.
    let cpu_codec = VaeCodec::with_block(cpu_vae, cpu_device.clone(), Frames(QUALIFY_BLOCK))
        .map_err(err_str)?;
    let wgpu_codec = VaeCodec::with_block(wgpu_vae, wgpu_device.clone(), Frames(QUALIFY_BLOCK))
        .map_err(err_str)?;
    let clock = wgpu_codec.time_base();
    let (horizon, slot, cut_frame) = (geom.horizon_frames, geom.slot_frames, geom.cut_frame);
    let cut_sample = geom.cut_sample;
    let lim = make_lim(QUALIFY_BLOCK, horizon)?;

    use ControlInterpolation::{Hold, Linear};
    let mk_traj = |interp, knots| make_trajectory(clock, horizon, control_dim, interp, knots);
    let z0 = coord(0.0, 0.0);
    let project_traj = |traj: &ControlTrajectory| -> Result<FrameSeq, String> {
        let ctrl = traj
            .render(FramePosition::new(0), Frames(horizon))
            .map_err(err_str)?;
        surface.project_path(&ctrl).map_err(err_str)
    };
    let release_traj = mk_traj(Hold, vec![knot(0, z0.clone())])?;
    let release_latents = project_traj(&release_traj)?;
    let release_wgpu = render_stream_all(&wgpu_codec, &surface, &release_traj, lim)?;
    let release_cpu = render_stream_all(&cpu_codec, &surface, &release_traj, lim)?;
    let reversal_ref_traj = mk_traj(Hold, vec![knot(0, z0.clone()), knot(slot, coord(2.0, 0.0))])?;
    let reversal_ref_latents = project_traj(&reversal_ref_traj)?;
    let reversal_ref_wgpu = render_stream_all(&wgpu_codec, &surface, &reversal_ref_traj, lim)?;

    let rel_ref = ("neutral_release", &release_wgpu, &release_latents);
    let rev_ref = (
        "matched_positive_hold",
        &reversal_ref_wgpu,
        &reversal_ref_latents,
    );
    let mut rendered: Vec<(InterventionMetrics, Pcm)> = Vec::new();
    let mut global_peak = peak_abs_pcm(&release_wgpu);
    let mut run_case =
        |name: &str,
         wav_file: &str,
         (reference_name, reference_pcm, reference_latents): (&str, &Pcm, &FrameSeq),
         interp: ControlInterpolation,
         knots: Vec<ControlKnot>,
         nominal_cut: u64|
         -> Result<(), String> {
            let traj = mk_traj(interp, knots)?;
            let wgpu_pcm = render_stream_all(&wgpu_codec, &surface, &traj, lim)?;
            let full_latents = project_traj(&traj)?;
            let latent_seq = Latent::<Continuous>::new(full_latents.clone(), clock);
            // CPU streaming matches CPU offline bit-for-bit on pure-carrier codecs;
            // decoding the full clip avoids quadratic per-push noise-table overhead.
            let cpu_pcm = cpu_codec.decode(&latent_seq).map_err(err_str)?;
            let offline = wgpu_codec.decode(&latent_seq).map_err(err_str)?;
            let obs_report = measure_control_response(
                &wgpu_codec,
                &surface,
                &traj,
                lim,
                &geom.obs_spec,
                &WaveformSummaryDescriptor,
            )
            .map_err(err_str)?;
            let windows = obs_report
                .observations()
                .iter()
                .enumerate()
                .map(|(idx, obs)| WindowSummaryJson {
                    start_sample: obs.window().start().get(),
                    frames: obs.window().frames().get(),
                    values: obs.values().to_vec(),
                    deltas_vs_baseline: (idx > 0)
                        .then(|| obs_report.responses()[idx - 1].delta().to_vec()),
                })
                .collect();
            let first_frame = first_differing_latent_frame(&full_latents, reference_latents);
            let earliest_pcm = first_frame.map(|f| (f * stride as u64).saturating_sub(hop as u64));
            let delta = analyze_delta(&wgpu_pcm, reference_pcm, nominal_cut, earliest_pcm);
            global_peak = global_peak.max(peak_abs_pcm(&wgpu_pcm));
            rendered.push((
                InterventionMetrics {
                    name: name.to_owned(),
                    reference_name: reference_name.to_owned(),
                    nominal_cut_sample: nominal_cut,
                    first_changed_latent_frame: first_frame,
                    onset_threshold_abs: ONSET_ABS_THRESHOLD,
                    delta,
                    wgpu_vs_cpu: pcm_parity(&wgpu_pcm, &cpu_pcm)?,
                    wgpu_stream_vs_offline_max_abs: pcm_parity(&wgpu_pcm, &offline)?.max_abs_diff,
                    windows,
                    wav_file: wav_file.to_owned(),
                    wav_peak_dbfs: 0.0,
                },
                wgpu_pcm,
            ));
            Ok(())
        };
    for (name, wav, target_coord) in step_intervention_specs(control_dim) {
        let knots = vec![knot(0, z0.clone()), knot(cut_frame, target_coord)];
        run_case(name, wav, rel_ref, Hold, knots, cut_sample)?;
    }
    for (name, wav, c0) in [
        ("ramp_pos_pc0", "04_ramp_pos_pc0.wav", 2.0),
        ("ramp_neg_pc0", "05_ramp_neg_pc0.wav", -2.0),
    ] {
        let knots = vec![
            knot(0, z0.clone()),
            knot(cut_frame, z0.clone()),
            knot(cut_frame + slot, coord(c0, 0.0)),
        ];
        run_case(name, wav, rel_ref, Linear, knots, cut_sample)?;
    }
    let rev_knots = vec![
        knot(0, z0.clone()),
        knot(slot, coord(2.0, 0.0)),
        knot(geom.reversal_frame, coord(-2.0, 0.0)),
    ];
    run_case(
        "reversal_pos_to_neg",
        "06_reversal_pos_to_neg.wav",
        rev_ref,
        Hold,
        rev_knots,
        geom.reversal_sample,
    )?;

    // Order-sensitivity AB vs BA across two slots [slot..2*slot) and [2*slot..3*slot) with common neutral suffix.
    let render_ab = |a, b| -> Result<Pcm, String> {
        let knots = vec![
            knot(0, z0.clone()),
            knot(slot, a),
            knot(cut_frame, b),
            knot(geom.reversal_frame, z0.clone()),
        ];
        render_stream_all(&wgpu_codec, &surface, &mk_traj(Hold, knots)?, lim)
    };
    let ab_pcm = render_ab(coord(2.0, 0.0), coord(0.0, 2.0))?;
    let ba_pcm = render_ab(coord(0.0, 2.0), coord(2.0, 0.0))?;
    let ab_vs_ba_delta_rms = pcm_parity(&ab_pcm, &ba_pcm)?.rms_diff;
    let ab_vs_ba_suffix_delta_rms = window_delta_rms(
        &ab_pcm,
        &ba_pcm,
        geom.reversal_sample as usize,
        ab_pcm.frames(),
    );

    // 4. Guarded restrike under ControlRuntime::new_guarded (hit vs miss).
    let attack_release = mk_traj(
        Linear,
        vec![knot(0, coord(1.5, 0.0)), knot(geom.attack_end_frame, z0)],
    )?;
    let restrike_edit = mk_traj(
        Linear,
        vec![knot(0, coord(2.0, 1.0)), knot(slot, coord(-1.0, 0.5))],
    )?;
    let attack_rel_pcm = render_stream_all(&wgpu_codec, &surface, &attack_release, lim)?;
    let cue_region = geom.cue_region;
    let cue_start = cue_region.start().get() as usize;
    let cue_win = geom.cue_window_samples as usize;
    let first_win_mean: f64 = attack_rel_pcm.samples()
        [cue_start * channels..(cue_start + cue_win) * channels]
        .chunks_exact(channels)
        .map(|f| f64::from(f[0]))
        .sum::<f64>()
        / cue_win as f64;
    let hit_spec = ControlCueSpec::new(
        cue_region,
        Samples(geom.cue_window_samples),
        0,
        first_win_mean - 0.05,
    )
    .map_err(err_str)?;
    let miss_spec = ControlCueSpec::new(cue_region, Samples(geom.cue_window_samples), 0, f64::MAX)
        .map_err(err_str)?;
    let run_guarded_pair = |spec| -> Result<_, String> {
        let w = time_guarded_runtime(
            &wgpu_codec,
            &surface,
            &attack_release,
            &restrike_edit,
            spec,
            lim,
            0,
        )?;
        let c = time_guarded_runtime(
            &cpu_codec,
            &surface,
            &attack_release,
            &restrike_edit,
            spec,
            lim,
            0,
        )?;
        Ok((w.pcm, w.status, c.pcm, c.status))
    };
    let (hit_wgpu, hit_wgpu_status, hit_cpu, hit_cpu_status) = run_guarded_pair(hit_spec)?;
    let (miss_wgpu, miss_wgpu_status, miss_cpu, miss_cpu_status) = run_guarded_pair(miss_spec)?;
    let (Some(ControlCueStatus::Selected(w_cue)), Some(ControlCueStatus::Selected(c_cue))) =
        (hit_wgpu_status, hit_cpu_status)
    else {
        return Err("guarded restrike hit did not select a cue".to_owned());
    };
    verify_guarded_miss(miss_wgpu_status, miss_cpu_status)?;
    let prefix_ctrl = attack_release
        .render(FramePosition::new(0), Frames(w_cue.input_cut().get()))
        .map_err(err_str)?;
    let suffix_ctrl = restrike_edit
        .render(
            FramePosition::new(0),
            Frames(horizon - w_cue.input_cut().get()),
        )
        .map_err(err_str)?;
    let offline_edit_ctrl = Tensor::new(
        [horizon as usize, control_dim],
        [prefix_ctrl.data(), suffix_ctrl.data()].concat(),
    )
    .map_err(err_str)?;
    let offline_hit_pcm = decode_offline_controls(&wgpu_codec, &surface, &offline_edit_ctrl)?;
    let hit_vs_offline_max_abs = pcm_parity(&hit_wgpu, &offline_hit_pcm)?.max_abs_diff;
    let miss_vs_release_max_abs = pcm_parity(&miss_wgpu, &attack_rel_pcm)?.max_abs_diff;
    let hit_analysis = analyze_delta(
        &hit_wgpu,
        &miss_wgpu,
        w_cue.input_cut().get() * stride as u64,
        Some(w_cue.finalized_pcm().get()),
    );

    // 5. 8-repetition loop & live timbre rejoin on the validated noise_len geometry.
    let (motif_frames, motif_samples, phase_return) = (geom.motif_frames, geom.motif_samples, 8);
    let warmup_reps = geom.warmup_reps;
    let (loop_cpu_codec, loop_wgpu_codec) = load_pinned_pair(LOOP_BLOCK)?;
    let end_of_return = warmup_reps + phase_return + 1;
    let build_real_loop = |reps: usize| -> Result<ControlTrajectory, String> {
        let mf = motif_frames as u64;
        let mut knots = Vec::with_capacity(reps * 4);
        for rep in 0..reps {
            let base = (rep * motif_frames) as u64;
            knots.push(knot(base, coord(1.5, -0.5)));
            knots.push(knot(base + mf / 3, coord(-1.0, 1.0)));
            knots.push(knot(base + (2 * mf) / 3, coord(0.25, 0.25)));
            // Close the ramp inside each repetition so truncating at a seam keeps the prefix identical.
            knots.push(knot(base + mf - 1, coord(1.5, -0.5)));
        }
        make_trajectory(
            clock,
            (reps * motif_frames) as u64,
            control_dim,
            Linear,
            knots,
        )
    };
    let cont_loop_traj = build_real_loop(end_of_return + 1)?;
    let stop_loop_traj = build_real_loop(end_of_return)?;
    let loop_lim = make_lim(LOOP_BLOCK, cont_loop_traj.span().frames().get())?;
    let loop_wgpu_cont = render_stream_all(&loop_wgpu_codec, &surface, &cont_loop_traj, loop_lim)?;
    let loop_full_ctrl = cont_loop_traj
        .render(FramePosition::new(0), cont_loop_traj.span().frames())
        .map_err(err_str)?;
    let loop_cpu_cont = decode_offline_controls(&loop_cpu_codec, &surface, &loop_full_ctrl)?;
    let loop_wgpu_stop = render_stream_all(&loop_wgpu_codec, &surface, &stop_loop_traj, loop_lim)?;

    let (ref_start, ret_start, len) = (
        warmup_reps * motif_samples * channels,
        (warmup_reps + phase_return) * motif_samples * channels,
        motif_samples * channels,
    );
    let ref_slice = &loop_wgpu_cont.samples()[ref_start..ref_start + len];
    let ret_slice = &loop_wgpu_cont.samples()[ret_start..ret_start + len];
    let (return_max, return_rms) = (
        max_abs_slice_diff(ref_slice, ret_slice),
        slice_rms_diff(ref_slice, ret_slice),
    );
    let min_inter = (1..phase_return)
        .map(|off| {
            let s = (warmup_reps + off) * motif_samples * channels;
            max_abs_slice_diff(ref_slice, &loop_wgpu_cont.samples()[s..s + len])
        })
        .fold(f32::INFINITY, f32::min);
    let end_scalar = end_of_return * motif_samples * channels;
    let held_start = end_scalar - hop * channels;
    let (ls, lc) = (loop_wgpu_stop.samples(), loop_wgpu_cont.samples());
    let stopped_prefix_diff = max_abs_slice_diff(&ls[..held_start], &lc[..held_start]);
    let stopped_seam_diff =
        max_abs_slice_diff(&ls[held_start..end_scalar], &lc[held_start..end_scalar]);

    // Prefix-forgetting live rejoin test: two opposite histories for [0, 64) converging on neutral [64, 512).
    let (join_frame, join_horizon) = (64u64, 512u64);
    let join_lim = make_lim(LOOP_BLOCK, join_horizon)?;
    let mk_join = |c0, c1| {
        make_trajectory(
            clock,
            join_horizon,
            control_dim,
            Hold,
            vec![knot(0, coord(c0, c1)), knot(join_frame, coord(0.0, 0.0))],
        )
    };
    let left_pcm = render_stream_all(&loop_wgpu_codec, &surface, &mk_join(2.0, -1.0)?, join_lim)?;
    let right_pcm = render_stream_all(&loop_wgpu_codec, &surface, &mk_join(-2.0, 1.0)?, join_lim)?;
    let prefix_forget = analyze_prefix_forgetting(
        &left_pcm,
        &right_pcm,
        join_frame,
        join_frame * stride as u64,
        ONSET_ABS_THRESHOLD,
    );

    for pcm in [&hit_wgpu, &miss_wgpu, &loop_wgpu_cont] {
        global_peak = global_peak.max(peak_abs_pcm(pcm));
    }
    let wav_scale = if global_peak > 0.89 {
        0.89 / global_peak
    } else {
        1.0
    };
    for (pcm, name) in [
        (&release_wgpu, "01_release_baseline.wav"),
        (&hit_wgpu, "07_guarded_restrike_hit.wav"),
        (&miss_wgpu, "08_guarded_restrike_miss.wav"),
        (&loop_wgpu_cont, "09_loop_8rep_live_rejoin.wav"),
    ] {
        write_wav_24bit_staged(&mut stage, name, pcm, wav_scale)?;
    }
    let pos_vs_neg_step_cosine =
        signed_delta_cosine(&rendered[0].1, &rendered[1].1, &release_wgpu, cut_sample);
    let interventions = rendered
        .into_iter()
        .map(|(mut m, pcm)| {
            m.wav_peak_dbfs = write_wav_24bit_staged(&mut stage, &m.wav_file, &pcm, wav_scale)?;
            Ok(m)
        })
        .collect::<Result<Vec<_>, String>>()?;

    let report = QualifyReport {
        checkpoint: checkpoint.display().to_string(),
        pinned_checkpoint: pinned,
        active_rank_artifact_fingerprint,
        recipe_hash: recipe_str,
        sample_rate_hz: meta.config.synth.sample_rate,
        channels,
        latent_dim,
        control_dim,
        active_rank: rank.active_rank,
        encoder_stride: stride,
        waveform_descriptor_fields: WAVEFORM_DESCRIPTOR_FIELDS,
        observation_alignment: "pcm_sample_origin_0_nonoverlapping_windows",
        wav_scale,
        release_wgpu_vs_cpu: pcm_parity(&release_wgpu, &release_cpu)?,
        pos_vs_neg_step_cosine,
        ab_vs_ba_delta_rms,
        ab_vs_ba_suffix_delta_rms,
        latency_by_block,
        interventions,
        guarded: GuardedMetrics {
            hit_window_start: w_cue.window().start().get(),
            hit_window_frames: w_cue.window().frames().get(),
            hit_input_cut: w_cue.input_cut().get(),
            hit_finalized_pcm: w_cue.finalized_pcm().get(),
            hit_signed_mean_wgpu: w_cue.signed_mean(),
            hit_signed_mean_cpu: c_cue.signed_mean(),
            cue_exact_match_cpu_wgpu: w_cue.window() == c_cue.window()
                && w_cue.input_cut() == c_cue.input_cut()
                && w_cue.finalized_pcm() == c_cue.finalized_pcm(),
            hit_vs_offline_max_abs,
            hit_wgpu_vs_cpu: pcm_parity(&hit_wgpu, &hit_cpu)?,
            miss_confirmed_wgpu: matches!(miss_wgpu_status, Some(ControlCueStatus::NoMatch)),
            miss_confirmed_cpu: matches!(miss_cpu_status, Some(ControlCueStatus::NoMatch)),
            miss_wgpu_vs_cpu: pcm_parity(&miss_wgpu, &miss_cpu)?,
            miss_vs_release_max_abs,
            hit_vs_miss_onset_samples: hit_analysis.onset_first_diff_from_earliest_samples,
            hit_vs_miss_delta_rms: hit_analysis.delta_rms,
            hit_wav_file: "07_guarded_restrike_hit.wav".to_owned(),
            miss_wav_file: "08_guarded_restrike_miss.wav".to_owned(),
        },
        loop_rejoin: LoopRejoinMetrics {
            motif_latent_frames: motif_frames,
            motif_samples,
            noise_len,
            warmup_repetitions: warmup_reps,
            phase_return_repetitions: phase_return,
            return_max_abs_diff: return_max,
            return_rms_diff: return_rms,
            min_intermediate_max_abs_diff: min_inter,
            stopped_prefix_max_abs_diff: stopped_prefix_diff,
            stopped_seam_held_hop_max_abs_diff: stopped_seam_diff,
            wgpu_vs_cpu: pcm_parity(&loop_wgpu_cont, &loop_cpu_cont)?,
            prefix_forget,
            wav_file: "09_loop_8rep_live_rejoin.wav".to_owned(),
        },
    };
    let report_json = serde_json::to_string_pretty(&report).map_err(err_str)?;
    stage
        .write_new_atomic("qualify-report.json", |f| {
            f.write_all(report_json.as_bytes())
        })
        .map_err(err_str)?;
    stage.publish_new(&dest_name).map_err(err_str)?;
    println!("{report_json}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::{ChannelLayout, SampleRate};

    fn test_meta(step: u64) -> VaeCheckpointMeta {
        let cfg = production_pure_carrier_config(2, 63, NoiseBandExcitation::Shared);
        make_vae_meta("qual-run", step, 'c', PathBuf::from("weights.helw"), cfg)
            .unwrap()
            .1
    }

    fn mono_pcm(samples: Vec<f32>) -> Pcm {
        let rate = SampleRate::try_from(48_000).unwrap();
        Pcm::new(rate, ChannelLayout::Mono, samples).unwrap()
    }

    fn test_rank(meta: &VaeCheckpointMeta, active_rank: usize, comps: usize) -> ActiveRankFile {
        let d = meta.config.encoder.latent_dim;
        ActiveRankFile {
            checkpoint: ActiveRankCheckpointProvenance {
                run_id: meta.provenance.run_id.clone(),
                step: meta.provenance.step,
                recipe_hash: meta.provenance.recipe.to_string(),
            },
            observation_count: 100,
            latent_dim: d,
            active_rank,
            mean: vec![0.0; d],
            singular_values: vec![1.0; comps],
            components: (0..comps)
                .map(|axis| {
                    let mut row = vec![0.0; d];
                    row[axis % d] = 1.0;
                    row
                })
                .collect(),
        }
    }

    #[test]
    fn active_rank_validation_and_bounded_loader_reject_malformed_inputs() {
        let meta = test_meta(1152);
        let d = meta.config.encoder.latent_dim;
        assert_eq!(
            validate_active_rank_against_meta(&test_rank(&meta, 5, d), &meta).unwrap(),
            4
        );
        let cases: [(usize, usize, fn(&mut ActiveRankFile), &str); 12] = [
            (4, d, |r| r.checkpoint.step = 384, "step"),
            (4, d, |r| r.latent_dim -= 1, "latent_dim"),
            (d + 1, d + 1, |_| {}, "exceeds checkpoint latent_dim"),
            (4, d + 1, |_| {}, "exceeding checkpoint latent_dim"),
            (1, d, |_| {}, "active_rank >= 2"),
            (4, 2, |_| {}, "component"),
            (5, d, |r| r.components[4].clear(), "invalid"),
            (5, d, |r| r.singular_values[4] = -1.0, "invalid"),
            (2, d, |r| r.observation_count = 2, "observation_count"),
            (
                2,
                d,
                |r| r.components[1] = r.components[0].clone(),
                "orthogonal",
            ),
            (2, d, |r| r.components[0][0] = 2.0, "unit norm"),
            (2, d, |r| r.singular_values[1] = 2.0, "descending"),
        ];
        for (rank, comps, mutate, needle) in cases {
            let mut r = test_rank(&meta, rank, comps);
            mutate(&mut r);
            let err = validate_active_rank_against_meta(&r, &meta).unwrap_err();
            assert!(err.contains(needle), "expected {needle:?} in {err:?}");
        }

        // Oversized active-rank file must be rejected before deserialization,
        // and valid files must hash raw bytes with sha256_hex.
        let dir = tempfile::tempdir().unwrap();
        let big_path = dir.path().join("oversized.json");
        std::fs::File::create(&big_path)
            .unwrap()
            .set_len(MAX_ACTIVE_RANK_BYTES + 1)
            .unwrap();
        assert!(load_active_rank_artifact(&big_path).is_err());

        let valid_json = format!(
            r#"{{"checkpoint":{{"run_id":"qual-run","step":1152,"recipe_hash":"{}"}},"observation_count":100,"latent_dim":2,"active_rank":2,"mean":[0.0,0.0],"singular_values":[1.0,0.5],"components":[[1.0,0.0],[0.0,1.0]]}}"#,
            meta.provenance.recipe
        );
        let valid_path = dir.path().join("rank.json");
        std::fs::write(&valid_path, valid_json.as_bytes()).unwrap();
        let (_, fp) = load_active_rank_artifact(&valid_path).unwrap();
        assert_eq!(fp, sha256_hex(valid_json.as_bytes()));
        assert!(Fingerprint::try_from(fp).is_ok());
    }

    #[test]
    fn sustained_settling_and_onset_boundaries_match_spec() {
        use ControlInterpolation::{Hold, Linear};
        let mut settled = vec![0.5f32; 256 * 12];
        settled[256 * 2..256 * 3].fill(1.0);
        let z12 = mono_pcm(vec![0.0; 256 * 12]);
        assert_eq!(
            analyze_delta(&mono_pcm(settled), &z12, 0, Some(0)).sustained_settling_10pct_samples,
            Some(256 * 3)
        );
        let onset = |edit, ref_n, cut, ear| {
            let d = analyze_delta(&mono_pcm(edit), &mono_pcm(vec![0.0; ref_n]), cut, ear);
            (
                d.earliest_affected_pcm_sample,
                d.onset_first_diff_from_earliest_samples,
                d.onset_first_diff_signed_from_nominal_samples,
            )
        };
        let mut hop_edit = vec![0.0f32; 64];
        (hop_edit[25], hop_edit[32]) = (0.01, 0.05);
        assert_eq!(
            onset(hop_edit, 64, 32, Some(24)),
            (Some(24), Some(1), Some(-7))
        );
        let mut ramp_edit = vec![0.0f32; 160];
        ramp_edit[89] = 0.02;
        assert_eq!(
            onset(ramp_edit, 160, 64, Some(88)),
            (Some(88), Some(1), Some(25))
        );
        assert_eq!(onset(vec![0.0; 64], 64, 32, None), (None, None, None));

        // f32 projection rounding can delay a shallow ramp or erase a tiny intervention.
        let (m, a, g) = (vec![1.0, 0.0], vec![vec![1.0, 0.0]], vec![1e-6]);
        let surf = LatentControlSurface::with_axis_gains(m, a, g).unwrap();
        let sr = SampleRate::try_from(48_000).unwrap();
        let clk = TimeBase::new(sr, NonZeroU32::new(32).unwrap());
        let proj = |interp, knots| {
            let t = make_trajectory(clk, 376, 1, interp, knots).unwrap();
            let ctrl = t.render(FramePosition::new(0), Frames(376)).unwrap();
            surf.project_path(&ctrl).unwrap()
        };
        let zero_lat = proj(Hold, vec![knot(0, [0.0])]);
        let ramp_lat = proj(Linear, vec![knot(0, [0.0]), knot(375, [2.0])]);
        let first = first_differing_latent_frame(&ramp_lat, &zero_lat).unwrap();
        assert!(first > 1 && first < 375, "expected rounded delay: {first}");
        let erased_lat = proj(Hold, vec![knot(0, [0.0]), knot(10, [1e-3])]);
        assert_eq!(first_differing_latent_frame(&erased_lat, &zero_lat), None);
    }

    fn tiny_pure_carrier_config() -> VaeConfig {
        VaeConfig::new(
            EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
                .with_in_channels(1)
                .with_base_channels(4)
                .with_dilations(vec![1])
                .with_kernel_size(3),
            DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4)
                .with_base_channels(4)
                .with_dilations(vec![1])
                .with_kernel_size(3),
            NoiseBandSynthConfig::new(SAMPLE_RATE_HZ)
                .with_channels(1)
                .with_bands(4)
                .with_filter_taps(17)
                .with_hop(2)
                .with_noise_len(64)
                .with_low_hz(20.0),
        )
    }

    #[test]
    fn profile_short_run_trajectories_and_guarded_cue_work_across_blocks() {
        let cfg = tiny_pure_carrier_config();
        let dev = helena_model::cpu_device();
        dev.seed(11);
        let surface = synthetic_surface(2, 2);
        let (stride, hop) = (cfg.encoder.total_stride() as u64, cfg.synth.hop as u64);
        for (w, it) in [(8, 4), (0, 4), (0, 2), (1, 1), (8, 16)] {
            let blocks: &[u64] = if (w, it) == (8, 16) {
                &[1, 2, 3, 6, 8, 12, 16]
            } else {
                &BLOCK_SIZES
            };
            for &b in blocks {
                let vae = cfg.try_init(&dev).unwrap();
                let codec = VaeCodec::with_block(vae, dev.clone(), Frames(b)).unwrap();
                let (clk, h) = (codec.time_base(), (w + it) as u64 * b);
                let exp = (h * stride) as usize;
                let lim = generous_limits(b, h, 2, 2, 1, 2, hop as usize).unwrap();
                let fixed = build_profile_fixed_trajectory(clk, h, 2).unwrap();
                let (fp, fl) =
                    time_fixed_runtime(&codec, &surface, &fixed, lim, w, Some(it)).unwrap();
                assert_eq!((fp.frames(), fl.samples), (exp, it));
                let (rel, ed) = build_profile_guarded_trajectories(clk, b, h, 2).unwrap();
                let spec =
                    profile_guarded_cue_spec(clk.sample_rate(), b * stride, hop, w, it).unwrap();
                let g = time_guarded_runtime(&codec, &surface, &rel, &ed, spec, lim, w).unwrap();
                assert_eq!((g.pcm.frames(), g.latency.samples), (exp, it));
                assert!(matches!(g.status, Some(ControlCueStatus::Selected(_))));
                let sel = g.cue_selected_push.expect("selected push recorded");
                assert!(sel < w + it);
                if (w, it) == (8, 16) {
                    assert_eq!(sel, w + 2);
                }
            }
        }
        assert!(
            profile_guarded_cue_spec(SampleRate::try_from(48_000).unwrap(), 32, 8, 0, 1).is_err()
        );
    }

    #[test]
    fn qualify_geometry_scales_across_strides_and_warms_decoder_history() {
        let rate = SampleRate::try_from(48_000).unwrap();
        let prod_dec = production_pure_carrier_config(2, 63, NoiseBandExcitation::Shared).decoder;
        let rf = prod_dec.plan().unwrap().receptive_field().unwrap() as usize;
        assert!(rf > 16);
        let clk = |r, s| {
            TimeBase::new(
                SampleRate::try_from(r).unwrap(),
                NonZeroU32::new(s).unwrap(),
            )
        };
        for s in [16u32, 32, 64] {
            let g =
                QualifyGeometry::from_clock(clk(48_000, s), 2, 32, &prod_dec, 262_144, 8).unwrap();
            let (su, tot, w) = (
                u64::from(s),
                g.horizon_frames * u64::from(s),
                g.obs_spec.windows(),
            );
            assert!(
                g.horizon_frames % QUALIFY_BLOCK == 0
                    && (g.cut_sample, g.reversal_sample)
                        == (g.cut_frame * su, g.reversal_frame * su)
            );
            assert!(
                w[0].start().get() + w[0].frames().get() <= g.cut_sample
                    && w[1].start().get() == g.cut_sample
            );
            assert!(w.iter().all(|x| x.start().get() + x.frames().get() <= tot));
            assert!(
                g.cue_region.start().get() + g.cue_region.frames().get()
                    <= tot - QUALIFY_BLOCK * su - 8
            );
            assert!(
                g.motif_frames as u64 % LOOP_BLOCK == 0 && g.warmup_reps * g.motif_frames >= rf
            );
        }
        let c32 = TimeBase::new(rate, NonZeroU32::new(32).unwrap());
        let g32 = QualifyGeometry::from_clock(c32, 2, 32, &prod_dec, 262_144, 8).unwrap();
        assert_eq!(
            (g32.horizon_frames, g32.cut_sample, g32.reversal_sample),
            (2250, 24_000, 36_000)
        );
        assert_eq!(
            (
                g32.cue_region.start().get(),
                g32.cue_window_samples,
                g32.warmup_reps
            ),
            (19_200, 2_400, 1)
        );
        let short = QualifyGeometry::from_clock(c32, 2, 32, &prod_dec, 4096, 8).unwrap();
        assert!(
            short.motif_frames == 16
                && short.warmup_reps > 1
                && short.warmup_reps * short.motif_frames >= rf
        );
        let mk_dec = |stages, bands, base, dil, k| {
            DecoderConfig::new(16, stages, bands)
                .with_base_channels(base)
                .with_dilations(vec![dil])
                .with_kernel_size(k)
        };
        let wide_dec = mk_dec(vec![DecoderStageConfig::new(16, 1)], 1024, 16, 4096, 3);
        let deep_wide_dec = mk_dec(
            vec![
                DecoderStageConfig::new(64, 4),
                DecoderStageConfig::new(128, 8),
                DecoderStageConfig::new(1024, 4),
            ],
            4,
            64,
            1,
            3,
        );
        let padded_dec = mk_dec(vec![DecoderStageConfig::new(900, 4)], 4, 16, 4096, 15);
        assert!(
            checked_offline_decoder_activations(18_000, &padded_dec).unwrap()
                > MAX_OFFLINE_DECODER_ACTIVATION_SCALARS
        );
        for (c, ch, b, dec, nl, h, needle) in [
            (c32, 2, 32, &prod_dec, 100_000, 8, "noise_len"),
            (
                clk(4_000_000_000, 32),
                2,
                32,
                &prod_dec,
                262_144,
                8,
                "ceiling",
            ),
            (clk(1000, 2), 1, 32, &prod_dec, 4_194_304, 2, "ceiling"),
            (clk(48_000, 256), 1, 1024, &wide_dec, 32_768, 256, "ceiling"),
            (
                clk(48_000, 128),
                1,
                4,
                &deep_wide_dec,
                4_194_304,
                1,
                "ceiling",
            ),
            (clk(48_000, 4), 1, 4, &padded_dec, 512, 1, "ceiling"),
        ] {
            let err = QualifyGeometry::from_clock(c, ch, b, dec, nl, h).unwrap_err();
            assert!(err.contains(needle), "expected {needle:?} in {err:?}");
        }
        let sh = NoiseBandExcitation::Shared;
        let ind = NoiseBandExcitation::IndependentPerBand;
        assert!(validate_profile_workload(usize::MAX, 1, &BLOCK_SIZES, 63, sh).is_err());
        assert!(
            validate_profile_workload(0, MAX_PROFILE_PUSHES + 1, &BLOCK_SIZES, 63, sh).is_err()
        );
        assert!(validate_profile_workload(8, 64, &[2, 8, 12, 16], 63, sh).is_ok());
        assert!(validate_profile_workload(8, 64, &[12], 255, sh).is_ok());
        assert!(validate_profile_workload(8, 64, &[12], 511, sh).is_ok());
        assert!(validate_profile_workload(20, 48, &[12], 511, ind).is_ok());
        assert!(validate_profile_workload(8, 64, &[12], 256, sh).is_err());
        assert!(validate_profile_workload(8, 64, &[1], 1023, sh).is_err());
        assert!(validate_profile_workload(8, 64, &[1, 12], 1023, sh).is_err());
        assert!(validate_profile_workload(8, 64, &[0, 8], 63, sh).is_err());
        assert!(validate_profile_workload(8, 64, &[MAX_QUALIFY_HORIZON_FRAMES], 63, sh).is_err());
        assert!(validate_profile_workload(1, 1, &[2_048], 63, sh).is_err());
        assert_eq!(
            parse_block_sizes("2, 8, 12, 16").unwrap(),
            vec![2, 8, 12, 16]
        );
        assert!(
            parse_block_sizes("").is_err()
                && parse_block_sizes("0").is_err()
                && parse_block_sizes("8,8").is_err()
        );
    }

    #[test]
    fn parse_profile_args_validates_target_combinations() {
        let sv = |xs: &[&str]| xs.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        let def = parse_profile_args(&sv(&[])).unwrap();
        assert_eq!(
            def,
            ProfileArgs {
                warmup: 8,
                iters: 48,
                blocks: BLOCK_SIZES.to_vec(),
                target: ProfileTarget::Synthetic {
                    filter_taps: 63,
                    excitation: NoiseBandExcitation::Shared,
                },
            }
        );
        let ind = parse_profile_args(&sv(&[
            "--warmup",
            "20",
            "--iters",
            "48",
            "--blocks",
            "12",
            "--filter-taps",
            "511",
            "--excitation",
            "independent_per_band",
        ]))
        .unwrap();
        assert_eq!(
            ind.target,
            ProfileTarget::Synthetic {
                filter_taps: 511,
                excitation: NoiseBandExcitation::IndependentPerBand,
            }
        );
        let ckpt = parse_profile_args(&sv(&[
            "--checkpoint",
            "/tmp/ckpt",
            "--recipe-hash",
            "sha256:abcd",
            "--active-rank",
            "/tmp/ar.json",
            "--blocks",
            "12",
        ]))
        .unwrap();
        assert_eq!(
            ckpt.target,
            ProfileTarget::Checkpoint {
                dir: PathBuf::from("/tmp/ckpt"),
                recipe_hash: "sha256:abcd".to_owned(),
                active_rank: Some(PathBuf::from("/tmp/ar.json")),
            }
        );
        for bad in [
            &["--excitation", "bogus"][..],
            &["--checkpoint", "/tmp/ckpt"][..],
            &["--recipe-hash", "sha256:abcd"][..],
            &["--active-rank", "/tmp/ar.json"][..],
            &[
                "--checkpoint",
                "/tmp/ckpt",
                "--recipe-hash",
                "sha256:abcd",
                "--filter-taps",
                "63",
            ][..],
            &[
                "--checkpoint",
                "/tmp/ckpt",
                "--recipe-hash",
                "sha256:abcd",
                "--excitation",
                "shared",
            ][..],
        ] {
            assert!(
                parse_profile_args(&sv(bad)).is_err(),
                "expected error for {bad:?}"
            );
        }
    }

    #[test]
    fn count_wrap_pushes_matches_streaming_held_frame_geometry() {
        let w = |a, h, n, wa, t| {
            let c = count_wrap_pushes(a, h, n, wa, t).unwrap();
            (c.warmup_wrap_pushes, c.timed_wrap_pushes)
        };
        // Block 12, upsample 4 (48 amp frames/push), hop 8, noise_len 6,144:
        // push 15 ends at 5,752 + 392 = 6,144 (no wrap); push 16 wraps at 6,136 + 392 > 6,144.
        assert_eq!(w(48, 8, 6_144, 16, 1), (0, 1));
        assert_eq!(w(48, 8, 6_144, 17, 15), (1, 0));
        assert_eq!(w(48, 8, 6_144, 20, 48), (1, 3));
        // Block 12, noise_len 262,144: first wrap at push 682, second at push 1365.
        assert_eq!(w(48, 8, 262_144, 682, 1), (0, 1));
        assert_eq!(w(48, 8, 262_144, 690, 700), (1, 1));
        // Single amp frame per push: push 0 renders 0 frames (held only); push 1 starts at 0.
        assert_eq!(w(1, 8, 16, 2, 1), (0, 1));
        assert!(count_wrap_pushes(0, 8, 6_144, 1, 1).is_err());
        assert!(count_wrap_pushes(48, 0, 6_144, 1, 1).is_err());
        assert!(count_wrap_pushes(48, 8, 0, 1, 1).is_err());
    }

    #[test]
    fn checkpoint_rejoin_plan_accepts_divisible_block_and_explains_non_divisible() {
        let cfg = production_pure_carrier_config(2, 511, NoiseBandExcitation::IndependentPerBand);
        // noise_len = 262,144 is divisible by 8 * (16 * 32) = 4,096.
        let plan16 = plan_checkpoint_rejoin(&cfg, 16, 16 * 32, 20, 48).unwrap();
        assert_eq!(
            (
                plan16.motif_frames,
                plan16.motif_samples,
                plan16.phase_return
            ),
            (1_024, 32_768, 8)
        );
        // noise_len = 262,144 is not divisible by 8 * (12 * 32) = 3,072.
        let err12 = plan_checkpoint_rejoin(&cfg, 12, 12 * 32, 20, 48).unwrap_err();
        assert!(err12.contains("not divisible"), "unexpected err: {err12}");
        // Block 1 divides noise_len (262,144 / 256 = 1,024 motif frames), but 11 reps = 11,264
        // pushes exceeds MAX_PROFILE_PUSHES (4,096).
        let err1 = plan_checkpoint_rejoin(&cfg, 1, 32, 20, 48).unwrap_err();
        assert!(
            err1.contains("exceeds profile ceilings"),
            "unexpected err: {err1}"
        );
    }

    #[test]
    fn decoder_streaming_cache_budget_rejects_cache_bomb_and_oversized_topologies() {
        let mut cfg = VaeConfig::new(
            EncoderConfig::new(
                16,
                vec![EncoderStageConfig::new(32, 4).with_downsample_kernel_size(8); 4],
            )
            .with_in_channels(2)
            .with_base_channels(32)
            .with_dilations(vec![1])
            .with_kernel_size(3),
            DecoderConfig::new(16, vec![DecoderStageConfig::new(32, 2); 8], 64)
                .with_base_channels(32)
                .with_kernel_size(255)
                .with_dilations(vec![4096; 16]),
            NoiseBandSynthConfig::new(SAMPLE_RATE_HZ)
                .with_channels(2)
                .with_bands(32)
                .with_filter_taps(63)
                .with_hop(1)
                .with_noise_len(262_144)
                .with_low_hz(20.0)
                .with_excitation(NoiseBandExcitation::IndependentPerBand),
        );
        assert!(cfg.validate().is_ok());
        assert!(
            checked_offline_decoder_activations(4, &cfg.decoder).unwrap()
                <= MAX_OFFLINE_DECODER_ACTIVATION_SCALARS
        );
        let cache = checked_streaming_decoder_cache_scalars(&cfg.decoder).unwrap();
        assert!(
            cache > MAX_STREAMING_DECODER_CACHE_SCALARS,
            "expected cache bomb {cache} > {MAX_STREAMING_DECODER_CACHE_SCALARS}"
        );
        let err = validate_profile_workload_for_config(1, 1, &[1], &cfg, false).unwrap_err();
        assert!(err.contains("ceiling"), "unexpected error: {err}");
        // Oversized stage/dilation vectors must fail structural validation before traversing
        // stages * dilations.
        cfg.decoder.stages = vec![DecoderStageConfig::new(32, 1); 100];
        cfg.decoder.dilations = vec![1; 100];
        assert!(checked_streaming_decoder_cache_scalars(&cfg.decoder).is_err());
        assert!(validate_profile_workload_for_config(1, 1, &[1], &cfg, false).is_err());
        // Production decoder cache sits well under the streaming cache budget.
        let prod = production_pure_carrier_config(2, 511, NoiseBandExcitation::IndependentPerBand);
        assert_eq!(
            checked_streaming_decoder_cache_scalars(&prod.decoder).unwrap(),
            5_792
        );
        // Short noise table with long horizon must fail carrier concatenation segment ceiling.
        let seg_bomb = VaeConfig::new(
            EncoderConfig::new(
                4,
                vec![EncoderStageConfig::new(8, 8).with_downsample_kernel_size(16); 3],
            )
            .with_in_channels(1)
            .with_base_channels(8)
            .with_dilations(vec![1])
            .with_kernel_size(3),
            DecoderConfig::new(4, vec![DecoderStageConfig::new(8, 2)], 1)
                .with_base_channels(8)
                .with_dilations(vec![1])
                .with_kernel_size(3),
            NoiseBandSynthConfig::new(SAMPLE_RATE_HZ)
                .with_channels(1)
                .with_bands(1)
                .with_filter_taps(3)
                .with_hop(256)
                .with_noise_len(3)
                .with_low_hz(20.0),
        );
        assert!(seg_bomb.validate().is_ok());
        assert!(validate_profile_workload_for_config(0, 4096, &[16], &seg_bomb, false).is_err());
        // Exact inclusive phase-zero offline segment boundary: 4096 * 16 * 4 / 64 = 4096 segments.
        let mut exact_cap = tiny_pure_carrier_config();
        assert_eq!(
            (
                exact_cap.encoder.total_stride(),
                exact_cap.synth.noise_len,
                (4096 * 16 * 4) / 64
            ),
            (4, 64, MAX_CARRIER_CAT_SEGMENTS)
        );
        assert!(validate_profile_workload_for_config(0, 4096, &[16], &exact_cap, false).is_ok());
        exact_cap.synth.noise_len = 63;
        assert!(validate_profile_workload_for_config(0, 4096, &[16], &exact_cap, false).is_err());
        // Preflight rejects 2-push block=1 upsample=1 where held hop leaves zero editable PCM.
        let mut tiny_up = seg_bomb;
        tiny_up.encoder.stages =
            vec![EncoderStageConfig::new(8, 8).with_downsample_kernel_size(16)];
        tiny_up.decoder.stages = vec![DecoderStageConfig::new(8, 1)];
        tiny_up.synth.hop = 8;
        tiny_up.synth.noise_len = 64;
        assert!(tiny_up.validate().is_ok());
        assert!(validate_profile_workload_for_config(1, 1, &[1], &tiny_up, false).is_err());
        // Verify checkpoint ProfileReport serialization exposes provenance, wraps, and omissions.
        let lat = summarize_latency(1.0, vec![1.0], 8.0);
        let par = ParityStats {
            max_abs_diff: 0.0,
            rms_diff: 0.0,
            signal_rms: 0.1,
        };
        let report = ProfileReport {
            source: "checkpoint",
            pinned_checkpoint: Some(PinnedCheckpointIdentity {
                run_id: "r".to_owned(),
                step: 1,
                recipe_hash: "sha256:0".to_owned(),
                metadata_fingerprint: "sha256:1".to_owned(),
                weights_fingerprint: "sha256:2".to_owned(),
            }),
            active_rank_artifact_fingerprint: Some("sha256:3".to_owned()),
            sample_rate_hz: 48_000,
            encoder_stride: 32,
            latent_dim: 16,
            base_channels: 256,
            filter_taps: 511,
            excitation: NoiseBandExcitation::IndependentPerBand,
            warmup_pushes: 20,
            timed_pushes: 48,
            rss_kib_start: None,
            rss_kib_end: None,
            cells: vec![ProfileCell {
                layout: "stereo",
                block_frames: 12,
                block_samples: 384,
                noise_len: 262_144,
                mode: "control_runtime",
                wrap_pushes: WrapPushCounts {
                    warmup_wrap_pushes: 1,
                    timed_wrap_pushes: 2,
                },
                cpu_latency: summarize_latency(2.0, vec![2.0], 8.0),
                wgpu_latency: lat,
                wgpu_vs_cpu: par,
                wgpu_stream_vs_offline_max_abs: Some(0.0),
                cue_match: None,
                cue_selected_push: None,
                rejoin_return_max_abs: None,
                rejoin_seam_diff_max_abs: None,
            }],
            omitted_rejoin_cells: vec![OmittedRejoinCell {
                layout: "stereo",
                block_frames: 12,
                noise_len: 262_144,
                reason: "not divisible".to_owned(),
            }],
        };
        let j = serde_json::to_value(&report).unwrap();
        assert_eq!(j["source"], "checkpoint");
        assert_eq!(j["excitation"], "independent_per_band");
        assert_eq!(j["pinned_checkpoint"]["step"], 1);
        assert_eq!(j["cells"][0]["warmup_wrap_pushes"], 1);
        assert_eq!(j["cells"][0]["timed_wrap_pushes"], 2);
        assert_eq!(j["omitted_rejoin_cells"][0]["block_frames"], 12);
    }

    #[test]
    fn step_intervention_specs_conditionally_include_isolated_pc2() {
        let d2 = step_intervention_specs(2);
        let names2: Vec<&str> = d2.iter().map(|(n, _, _)| *n).collect();
        assert_eq!(names2, vec!["step_pos_pc0", "step_neg_pc0", "step_pos_pc1"]);
        assert!(d2.iter().all(|(_, _, v)| v.len() == 2));

        for dim in [3usize, 4usize] {
            let specs = step_intervention_specs(dim);
            let names: Vec<&str> = specs.iter().map(|(n, _, _)| *n).collect();
            assert_eq!(
                names,
                vec![
                    "step_pos_pc0",
                    "step_neg_pc0",
                    "step_pos_pc1",
                    "step_pos_pc2"
                ]
            );
            let (_, wav, pc2) = &specs[3];
            assert_eq!(*wav, "02c_step_pos_pc2.wav");
            assert_eq!(pc2.len(), dim);
            assert_eq!(pc2[2], 2.0);
            assert!(
                pc2.iter()
                    .enumerate()
                    .all(|(idx, &val)| idx == 2 || val == 0.0)
            );
        }
    }

    #[test]
    fn staged_listening_set_publishes_atomically_and_cleans_up_on_late_failure() {
        let dir = tempfile::tempdir().unwrap();
        let existing = dir.path().join("existing");
        std::fs::create_dir(&existing).unwrap();
        assert!(prepare_staged_output_dir(&existing).is_err());
        let failed_dest = dir.path().join("failed-run");
        #[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
        assert!(prepare_staged_output_dir(&failed_dest).is_err());
        #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
        {
            let sample = mono_pcm(vec![0.1, -0.1, 0.05, -0.05]);
            {
                let (mut stage, _dest) = prepare_staged_output_dir(&failed_dest).unwrap();
                write_wav_24bit_staged(&mut stage, "01_a.wav", &sample, 1.0).unwrap();
                assert!(write_wav_24bit_staged(&mut stage, "01_a.wav", &sample, 1.0).is_err());
            }
            assert!(!failed_dest.exists());
            assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
            let ok_dest = dir.path().join("ok-run");
            let (mut stage, dest_name) = prepare_staged_output_dir(&ok_dest).unwrap();
            write_wav_24bit_staged(&mut stage, "01_a.wav", &sample, 1.0).unwrap();
            write_wav_24bit_staged(&mut stage, "02_b.wav", &sample, 1.0).unwrap();
            stage.publish_new(&dest_name).unwrap();
            assert!(ok_dest.join("01_a.wav").is_file() && ok_dest.join("02_b.wav").is_file());
        }
    }

    #[test]
    fn signed_delta_cosine_and_guarded_miss_fail_closed() {
        let base = mono_pcm(vec![0.0; 4]);
        let a = mono_pcm(vec![0.0, 0.0, 1.0, 0.0]);
        let ortho = mono_pcm(vec![0.0, 0.0, 0.0, 1.0]);
        let anti = mono_pcm(vec![0.0, 0.0, -1.0, 0.0]);
        assert_eq!(signed_delta_cosine(&base, &a, &base, 2), None);
        assert_eq!(signed_delta_cosine(&base, &base, &base, 2), None);
        assert_eq!(signed_delta_cosine(&a, &ortho, &base, 2), Some(0.0));
        assert_eq!(signed_delta_cosine(&a, &anti, &base, 2), Some(-1.0));
        let nomatch = Some(ControlCueStatus::NoMatch);
        assert!(verify_guarded_miss(nomatch, nomatch).is_ok());
        assert!(verify_guarded_miss(None, nomatch).is_err());
        assert!(verify_guarded_miss(nomatch, None).is_err());
    }

    #[test]
    fn prefix_forgetting_reports_join_context_and_suffix_relative_delay() {
        let zero = mono_pcm(vec![0.0; 3000]);
        let run =
            |a: &Pcm, b: &Pcm, jf, js| analyze_prefix_forgetting(a, b, jf, js, ONSET_ABS_THRESHOLD);
        let id = run(&zero, &zero, 64, 2048);
        assert_eq!(id.status, PrefixForgetStatus::IdenticalThroughout);
        assert_eq!((id.join_latent_frame, id.join_pcm_sample), (64, 2048));

        let mut settled = vec![0.0; 3000];
        settled[2586] = 0.1;
        let rep = run(&mono_pcm(settled), &zero, 64, 2048);
        assert_eq!(
            rep.status,
            PrefixForgetStatus::Settled {
                sample: 2587,
                samples_after_join: 539,
                settled_suffix_frames: 413
            }
        );
        let j = serde_json::to_value(rep).unwrap();
        assert_eq!(
            j["sample"].as_u64().unwrap() - j["join_pcm_sample"].as_u64().unwrap(),
            j["samples_after_join"].as_u64().unwrap()
        );

        // Differences exclusively before the join settle at join_pcm_sample with zero suffix delay.
        let mut early = vec![0.0; 3000];
        early[100] = 0.1;
        assert_eq!(
            run(&mono_pcm(early), &zero, 64, 2048).status,
            PrefixForgetStatus::Settled {
                sample: 2048,
                samples_after_join: 0,
                settled_suffix_frames: 952
            }
        );

        let mut unres = vec![0.0; 16];
        unres[15] = 0.1;
        let ur = run(&mono_pcm(unres), &mono_pcm(vec![0.0; 16]), 1, 8);
        assert_eq!(
            ur.status,
            PrefixForgetStatus::Unresolved {
                last_diff_sample: 15
            }
        );
    }

    #[test]
    fn pinned_checkpoint_reload_rejects_modified_step() {
        let dir = tempfile::tempdir().unwrap();
        let dev = helena_model::cpu_device();
        let cfg = tiny_pure_carrier_config();
        let (recipe, mut meta) =
            write_test_checkpoint(dir.path(), cfg, "pin-test", 7, 'd').unwrap();
        let (_, _, pin) = load_pinned_vae(dir.path(), &recipe, &dev, None).unwrap();
        assert!(load_pinned_vae(dir.path(), &recipe, &dev, Some(&pin)).is_ok());
        meta.provenance.step = 2;
        meta.save(dir.path().join(VAE_META_FILE)).unwrap();
        let err = load_pinned_vae(dir.path(), &recipe, &dev, Some(&pin))
            .err()
            .expect("step drift must be rejected");
        assert!(err.contains("drifted"), "unexpected error: {err}");
    }
}

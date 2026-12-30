use std::fs;
use std::io::Write;
use std::num::NonZeroUsize;

use helena::{Clocked, Continuous, Error, Latent, Result};
use helena_infer::{
    BatchedAudioCodec, VaeInferenceRuntime, load_trained_vae_codec_with_runtime, write_wav,
};
use helena_model::VaeCheckpointMeta;

use crate::commands::VaePreviewArgs;
use crate::commands::active_rank_artifact::load_checkpoint_bound_active_rank;
use crate::commands::shared::{parse_recipe_fingerprint, write_json};

mod controls;
mod report;

use controls::{PreviewControlPlan, PreviewControlRequest};
use report::{VaePreviewReportSpec, vae_preview_report};

const DEFAULT_MAX_PREVIEW_LATENT_FRAMES: usize = 65_536;

pub(super) fn vae_preview(args: VaePreviewArgs, stdout: &mut impl Write) -> Result<()> {
    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    helena_infer::validate_vae_inference_backend(runtime.backend())?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = VaeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.config.validate()?;
    let active_rank = load_checkpoint_bound_active_rank(&args.active_rank, &checkpoint_meta)?;
    let max_latent_frames = args
        .max_latent_frames
        .unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_MAX_PREVIEW_LATENT_FRAMES)
                .expect("default preview latent-frame cap is non-zero")
        })
        .get();
    let control_plan = PreviewControlPlan::new(
        PreviewControlRequest {
            path: args.path,
            axis: args.axis,
            amplitude: args.amplitude,
            duration_seconds: args.duration_seconds,
            sample_rate: checkpoint_meta.config.synth.sample_rate,
            audio_frames_per_latent: checkpoint_meta.config.encoder.total_stride(),
            max_latent_frames,
        },
        &active_rank.surface,
    )?;

    fs::create_dir_all(&args.out)?;
    let (_loaded_meta, codec) =
        load_trained_vae_codec_with_runtime(&args.checkpoint, &recipe, runtime)?;
    let seq = active_rank.surface.project_path(control_plan.controls())?;
    let latent = Latent::<Continuous>::new(seq, codec.time_base());
    let mut waveforms = codec.decode_batch(std::slice::from_ref(&latent))?;
    let waveform = waveforms
        .pop()
        .ok_or_else(|| Error::validation("VAE preview decode returned no waveform"))?;
    let wav_path = args.out.join(control_plan.filename());
    write_wav(&waveform, &wav_path)?;

    let report = vae_preview_report(VaePreviewReportSpec {
        checkpoint: &args.checkpoint,
        recipe_hash: args.recipe_hash,
        active_rank: &args.active_rank,
        checkpoint_meta: &checkpoint_meta,
        backend: runtime.backend().as_str(),
        batch_size: runtime.batch_size().get(),
        latent_dim: active_rank.surface.latent_dim(),
        control_dim: active_rank.surface.control_dim(),
        control_plan: &control_plan,
        control_amplitude: args.amplitude,
        requested_duration_seconds: args.duration_seconds,
        max_latent_frames,
        wav_path: &wav_path,
    });
    write_json(stdout, &report)
}

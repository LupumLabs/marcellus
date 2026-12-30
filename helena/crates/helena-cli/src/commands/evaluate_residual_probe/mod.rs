use std::io::Write;
use std::num::NonZeroUsize;

use helena::{ChannelLayout, Clocked, Continuous, Error, FrameSeq, Latent, Pcm, Result};
use helena_infer::{
    ResidualProbeCodec, ResidualProbeDecodeAttribution, VaeInferenceRuntime,
    load_trained_residual_probe_codec_with_runtime,
};
use helena_model::ResidualProbeCheckpointMeta;
use helena_train::{
    ResidualProbeBatch, ResidualProbeCorpusRuntime,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
};

use crate::commands::EvaluateResidualProbeArgs;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::StderrResidualProbeCorpusProgress;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{EvaluateResidualProbeReport, ResidualProbeSourceReport};

mod controls;
pub(in crate::commands) mod metrics;

use controls::{ResidualProbeControl, apply_control};
use metrics::{
    attribution_report, control_report, reconstructions, streaming_report, target_residuals,
};

pub(super) fn evaluate_residual_probe(
    args: EvaluateResidualProbeArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    if args.max_windows.get() < 2 {
        return Err(Error::validation(
            "evaluate-residual-probe needs at least two windows for held-out controls",
        ));
    }
    let experiment = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = ResidualProbeCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta.verify_source_checkpoint(&args.source_checkpoint)?;
    if checkpoint_meta.source_vae.config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "residual probe source sample rate {} does not match experiment sample rate {}",
            checkpoint_meta.source_vae.config.synth.sample_rate,
            experiment.sample_rate().get()
        )));
    }

    // Evaluation has no reconstruction objective. Encoder stride is the minimum
    // required to preserve exact latent and waveform framing.
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: args.max_windows,
            command: "evaluate-residual-probe",
            purpose: "held-out residual-probe evaluation",
            regions: None,
        },
        &experiment,
        &checkpoint_meta.source_vae,
        checkpoint_meta.source_vae.config.encoder.total_stride(),
    )?;
    if data.windows() < 2 {
        return Err(Error::validation(
            "held-out residual-probe evaluation assembled fewer than two windows",
        ));
    }

    let corpus_runtime = match args.backend {
        crate::commands::VaeDecodeBackend::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        crate::commands::VaeDecodeBackend::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(args.batch_size)
        }
    };
    let freeze_progress =
        StderrResidualProbeCorpusProgress::for_command("evaluate-residual-probe", corpus_runtime);
    let corpus = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &checkpoint_meta.source_vae.provenance.recipe,
        data.batches(),
        corpus_runtime,
        &freeze_progress,
    )?;
    let inference_runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    let (loaded_meta, codec) = load_trained_residual_probe_codec_with_runtime(
        &args.checkpoint,
        &recipe,
        &args.source_checkpoint,
        inference_runtime,
    )?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "residual probe metadata changed during evaluator startup".to_owned(),
        ));
    }

    let windows = evaluation_windows(&corpus, codec.time_base(), experiment.sample_rate())?;
    let latents = windows
        .iter()
        .map(|window| window.latent.clone())
        .collect::<Vec<_>>();
    let originals = windows
        .iter()
        .map(|window| window.target.clone())
        .collect::<Vec<_>>();
    let carriers = windows
        .iter()
        .map(|window| window.carrier.clone())
        .collect::<Vec<_>>();
    let target_residuals = target_residuals(&originals, &carriers)?;

    let identity_residuals = decode_chunks(&codec, &latents, args.batch_size)?;
    let identity_attribution = decode_attribution_chunks(&codec, &latents, args.batch_size)?;
    let attributed_residuals = identity_attribution
        .iter()
        .map(|attribution| attribution.residual().clone())
        .collect::<Vec<_>>();
    let mut controls = Vec::with_capacity(ResidualProbeControl::ALL.len());
    for control in ResidualProbeControl::ALL {
        let controlled = apply_control(control, &latents)?;
        let residuals = if control == ResidualProbeControl::Identity {
            identity_residuals.clone()
        } else {
            decode_chunks(&codec, &controlled, args.batch_size)?
        };
        let reconstructed = reconstructions(&carriers, &residuals)?;
        controls.push(control_report(
            control,
            &originals,
            &target_residuals,
            &reconstructed,
            &residuals,
        )?);
    }

    let bias_only = identity_attribution
        .iter()
        .map(|attribution| attribution.bias_only().clone())
        .collect::<Vec<_>>();
    let weight_conditioned_effect = identity_attribution
        .iter()
        .map(|attribution| attribution.weight_conditioned_effect().clone())
        .collect::<Vec<_>>();
    let attribution = attribution_report(
        &target_residuals,
        &attributed_residuals,
        &bias_only,
        &weight_conditioned_effect,
    )?;
    let streamed =
        decode_streaming_chunks(&codec, &latents, args.batch_size, args.stream_block_frames)?;
    let streaming = streaming_report(
        args.stream_block_frames.get(),
        &identity_residuals,
        &streamed,
    )?;

    let checkpoint_weights = loaded_meta
        .provenance
        .weights_fingerprint(&args.checkpoint)?;
    let source = corpus.source_vae();
    let report = EvaluateResidualProbeReport {
        project: experiment.project().to_owned(),
        experiment_name: experiment.experiment_name().to_owned(),
        backend: args.backend.as_str().to_owned(),
        batch_size: args.batch_size.get(),
        stream_block_frames: args.stream_block_frames.get(),
        audio_files: data.digests().len(),
        windows: data.windows(),
        max_windows: args.max_windows.get(),
        sample_rate: experiment.sample_rate().get(),
        channels: source.config.synth.channels,
        checkpoint_dir: path_string(&args.checkpoint),
        recipe_hash: recipe.to_string(),
        checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
        checkpoint_step: loaded_meta.provenance.step,
        checkpoint_weights: checkpoint_weights.to_string(),
        source: ResidualProbeSourceReport {
            checkpoint_dir: path_string(&args.source_checkpoint),
            recipe_hash: source.provenance.recipe.to_string(),
            run_id: source.provenance.run_id.clone(),
            step: source.provenance.step,
            weights_file: path_string(&source.provenance.weights_file),
            weights_fingerprint: corpus.source_weights().to_string(),
        },
        input_audio: audio_input_digest_reports(data.digests()),
        controls,
        attribution,
        streaming,
    };
    write_json(stdout, &report)
}

struct EvaluationWindow {
    latent: Latent<Continuous>,
    carrier: Pcm,
    target: Pcm,
}

fn evaluation_windows(
    corpus: &helena_train::FrozenResidualProbeCorpus,
    time_base: helena::TimeBase,
    sample_rate: helena::SampleRate,
) -> Result<Vec<EvaluationWindow>> {
    corpus
        .batches()
        .iter()
        .map(|batch| evaluation_window(batch, time_base, sample_rate))
        .collect()
}

fn evaluation_window(
    batch: &ResidualProbeBatch,
    time_base: helena::TimeBase,
    sample_rate: helena::SampleRate,
) -> Result<EvaluationWindow> {
    let mut frame_major = Vec::with_capacity(batch.latent().len());
    for frame in 0..batch.latent_frames() {
        for dim in 0..batch.latent_dim() {
            frame_major.push(batch.latent()[dim * batch.latent_frames() + frame]);
        }
    }
    let latent = Latent::new(
        FrameSeq::new(batch.latent_frames(), batch.latent_dim(), frame_major)?,
        time_base,
    );
    let layout = ChannelLayout::from_channels(batch.channels() as usize)?;
    Ok(EvaluationWindow {
        latent,
        carrier: Pcm::new(sample_rate, layout, batch.carrier().to_vec())?,
        target: Pcm::new(sample_rate, layout, batch.target().to_vec())?,
    })
}

fn decode_chunks(
    codec: &ResidualProbeCodec,
    latents: &[Latent<Continuous>],
    batch_size: NonZeroUsize,
) -> Result<Vec<Pcm>> {
    let mut out = Vec::with_capacity(latents.len());
    for chunk in latents.chunks(batch_size.get()) {
        out.extend(codec.decode_batch(chunk)?);
    }
    Ok(out)
}

fn decode_attribution_chunks(
    codec: &ResidualProbeCodec,
    latents: &[Latent<Continuous>],
    batch_size: NonZeroUsize,
) -> Result<Vec<ResidualProbeDecodeAttribution>> {
    let mut out = Vec::with_capacity(latents.len());
    for chunk in latents.chunks(batch_size.get()) {
        out.extend(codec.decode_attribution_batch(chunk)?);
    }
    Ok(out)
}

fn decode_streaming_chunks(
    codec: &ResidualProbeCodec,
    latents: &[Latent<Continuous>],
    batch_size: NonZeroUsize,
    block_frames: NonZeroUsize,
) -> Result<Vec<Pcm>> {
    let mut out = Vec::with_capacity(latents.len());
    for chunk in latents.chunks(batch_size.get()) {
        out.extend(codec.decode_streaming_batch(chunk, block_frames)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use std::num::NonZeroU32;

    use helena::{SampleRate, TimeBase};
    use helena_train::ResidualProbeBatch;

    use super::*;

    #[test]
    fn frozen_channel_major_latent_becomes_frame_major() {
        let batch = ResidualProbeBatch::new(
            2,
            3,
            vec![1.0, 2.0, 3.0, 10.0, 20.0, 30.0],
            1,
            vec![0.0; 6],
            vec![0.0; 6],
        )
        .unwrap();
        let rate = SampleRate::try_from(48_000).unwrap();
        let window = evaluation_window(
            &batch,
            TimeBase::new(rate, NonZeroU32::new(2).unwrap()),
            rate,
        )
        .unwrap();

        assert_eq!(
            window.latent.repr().values(),
            &[1.0, 10.0, 2.0, 20.0, 3.0, 30.0]
        );
    }
}

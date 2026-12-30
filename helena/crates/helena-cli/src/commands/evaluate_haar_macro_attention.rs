use std::fs;
use std::io::Write;
use std::path::Path;

use helena::{ChannelLayout, Error, Pcm, Result};
use helena_data::audio::SegmentFrames;
use helena_infer::{
    VaeInferenceRuntime, load_trained_haar_macro_attention_codec_with_runtime, slice_pcm, write_wav,
};
use helena_model::HaarMacroAttentionCheckpointMeta;
use helena_train::{
    HaarMacroAttentionLossTokens, HaarMacroAttentionTrainerConfig, ResidualProbeCorpusRuntime,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
};

use crate::commands::EvaluateHaarMacroAttentionArgs;
use crate::commands::evaluate_residual_probe::metrics::{
    named_control_report, reconstructions, target_residuals,
};
use crate::commands::haar_detail_split::{HaarDetailEvaluationCoordinate, HaarDetailFrameSplit};
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_haar_macro_attention::validate_source_sample_rate;
use crate::commands::train_haar_macro_attention::{MacroExcerptLayout, source_report};
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::StderrResidualProbeCorpusProgress;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    EvaluateHaarMacroAttentionReport, HaarDetailPreviewFileReport, HaarMacroAttentionPreviewReport,
};

const COMMAND: &str = "evaluate-haar-macro-attention";
const MAX_EXCERPTS: usize = 18;

pub(super) fn evaluate_haar_macro_attention(
    args: EvaluateHaarMacroAttentionArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    if args.max_windows.get() < 3 || args.max_windows.get() > MAX_EXCERPTS {
        return Err(Error::validation(format!(
            "{COMMAND} needs 3..={MAX_EXCERPTS} excerpts"
        )));
    }
    let experiment = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = HaarMacroAttentionCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta
        .source
        .verify_checkpoint(&args.teacher_checkpoint)?;
    checkpoint_meta
        .source
        .probe()
        .verify_source_checkpoint(&args.source_checkpoint)?;
    let source_meta = checkpoint_meta.source.probe().source.vae();
    validate_source_sample_rate(
        source_meta.config.synth.sample_rate,
        experiment.sample_rate().get(),
    )?;
    let segment_frames = SegmentFrames::new(
        experiment.sample_rate(),
        experiment.target_audio().segmentation().window_seconds(),
        experiment.target_audio().segmentation().overlap_seconds(),
    )?;
    let layout = MacroExcerptLayout::validate(&experiment, &segment_frames)?;
    let loss_tokens = HaarMacroAttentionLossTokens::new(args.training_loss_tokens.get())?;
    if loss_tokens.get() >= layout.tokens {
        return Err(Error::validation(
            "macro attention evaluation suffix must leave at least one prefix token",
        ));
    }
    let trainer =
        HaarMacroAttentionTrainerConfig::new(experiment.training().learning_rate(), loss_tokens);
    let split = HaarDetailFrameSplit::load(
        &args.split,
        experiment.sample_rate().get(),
        segment_frames.window_frames(),
        segment_frames.hop_frames(),
    )?;
    let recomputed_recipe = split.macro_attention_recipe(
        &experiment,
        &checkpoint_meta.source,
        trainer,
        args.training_max_windows.get(),
    )?;
    if recomputed_recipe != recipe {
        return Err(Error::validation(format!(
            "macro split, suffix, or training cap derives recipe {recomputed_recipe}, but the checkpoint requires {recipe}"
        )));
    }
    let evaluation_regions = split.evaluation_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "macro-attention evaluation",
            regions: Some(&evaluation_regions),
        },
        &experiment,
        source_meta,
        layout.samples,
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_source_coverage(
        data.batches()
            .iter()
            .map(helena_train::WaveformBatch::source),
        split.source_count(),
        COMMAND,
    )?;
    let coordinates = evaluation_coordinates(&split, data.batches())?;

    let source_runtime = match args.backend {
        crate::commands::VaeDecodeBackend::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        crate::commands::VaeDecodeBackend::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(args.batch_size)
        }
    };
    let progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, source_runtime);
    let source_recipe = checkpoint_meta
        .source
        .probe()
        .source
        .vae()
        .provenance
        .recipe;
    let corpus = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &source_recipe,
        data.batches(),
        source_runtime,
        &progress,
    )?;
    checkpoint_meta
        .source
        .probe()
        .source
        .verify_loaded_vae(corpus.source_vae(), corpus.source_weights())?;
    let (originals, carriers) = frozen_waveforms(&corpus, experiment.sample_rate())?;
    let targets = target_residuals(&originals, &carriers)?;
    let runtime = VaeInferenceRuntime::new(args.backend.into(), args.batch_size);
    let (loaded_meta, codec) = load_trained_haar_macro_attention_codec_with_runtime(
        &args.checkpoint,
        &recipe,
        &args.teacher_checkpoint,
        &args.source_checkpoint,
        runtime,
    )?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "macro attention metadata changed during evaluator startup".to_owned(),
        ));
    }
    let evaluated = targets
        .iter()
        .map(|target| codec.evaluate(target))
        .collect::<Result<Vec<_>>>()?;
    let identities = evaluated
        .iter()
        .map(|item| item.teacher_identity().clone())
        .collect::<Vec<_>>();
    let contextual = evaluated
        .iter()
        .map(|item| item.macro_context().clone())
        .collect::<Vec<_>>();

    let scored_originals = suffixes(&originals, layout, loss_tokens)?;
    let scored_carriers = suffixes(&carriers, layout, loss_tokens)?;
    let scored_targets = suffixes(&targets, layout, loss_tokens)?;
    let scored_identities = suffixes(&identities, layout, loss_tokens)?;
    let scored_contextual = suffixes(&contextual, layout, loss_tokens)?;
    let identity_reconstructions = reconstructions(&scored_carriers, &scored_identities)?;
    let contextual_reconstructions = reconstructions(&scored_carriers, &scored_contextual)?;
    let controls = vec![
        named_control_report(
            "four_channel_identity",
            "accepted four-channel teacher without macro correction, scored on the suffix",
            &scored_originals,
            &scored_targets,
            &identity_reconstructions,
            &scored_identities,
        )?,
        named_control_report(
            "macro_context",
            "source-bound macro correction with the identical excerpt and scored suffix",
            &scored_originals,
            &scored_targets,
            &contextual_reconstructions,
            &scored_contextual,
        )?,
    ];
    let previews = export_previews(
        args.preview_out.as_deref(),
        &coordinates,
        &originals,
        &carriers,
        &identities,
        &contextual,
    )?;
    let report = EvaluateHaarMacroAttentionReport {
        project: experiment.project().to_owned(),
        experiment_name: experiment.experiment_name().to_owned(),
        backend: args.backend.as_str().to_owned(),
        batch_size: args.batch_size.get(),
        audio_files: data.digests().len(),
        excerpts: data.windows(),
        excerpt_samples: layout.samples,
        excerpt_tokens: layout.tokens,
        selection_hop_samples: layout.hop_samples,
        loss_tokens: loss_tokens.get(),
        scored_samples: layout.scored_samples(loss_tokens),
        context_samples: layout.context_samples(loss_tokens),
        sample_rate: experiment.sample_rate().get(),
        channels: source_meta.config.synth.channels,
        checkpoint_dir: path_string(&args.checkpoint),
        recipe_hash: recipe.to_string(),
        checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
        checkpoint_step: loaded_meta.provenance.step,
        checkpoint_weights: loaded_meta.weights.to_string(),
        source: source_report(
            &loaded_meta.source,
            &args.source_checkpoint,
            &args.teacher_checkpoint,
        ),
        frame_split: split.report(&args.split)?,
        input_audio: audio_input_digest_reports(data.digests()),
        controls,
        previews,
    };
    write_json(stdout, &report)
}

pub(super) fn suffixes(
    waveforms: &[Pcm],
    layout: MacroExcerptLayout,
    loss_tokens: HaarMacroAttentionLossTokens,
) -> Result<Vec<Pcm>> {
    waveforms
        .iter()
        .map(|pcm| {
            slice_pcm(
                pcm,
                layout.context_samples(loss_tokens),
                layout.scored_samples(loss_tokens),
            )
        })
        .collect()
}

pub(super) fn frozen_waveforms(
    corpus: &helena_train::FrozenResidualProbeCorpus,
    sample_rate: helena::SampleRate,
) -> Result<(Vec<Pcm>, Vec<Pcm>)> {
    let mut originals = Vec::with_capacity(corpus.batches().len());
    let mut carriers = Vec::with_capacity(corpus.batches().len());
    for batch in corpus.batches() {
        let layout = ChannelLayout::from_channels(usize::from(batch.channels()))?;
        originals.push(Pcm::new(sample_rate, layout, batch.target().to_vec())?);
        carriers.push(Pcm::new(sample_rate, layout, batch.carrier().to_vec())?);
    }
    Ok((originals, carriers))
}

pub(super) fn evaluation_coordinates(
    split: &HaarDetailFrameSplit,
    batches: &[helena_train::WaveformBatch],
) -> Result<Vec<HaarDetailEvaluationCoordinate>> {
    batches
        .iter()
        .map(|batch| {
            let source = batch.source().ok_or_else(|| {
                Error::validation("macro attention excerpt has no source coordinates")
            })?;
            let end_frame = source
                .start_frame
                .checked_add(batch.frames())
                .ok_or_else(|| Error::validation("macro excerpt end overflows usize"))?;
            split.evaluation_coordinate(source.item_index, source.start_frame, end_frame)
        })
        .collect()
}

fn export_previews(
    out: Option<&Path>,
    coordinates: &[HaarDetailEvaluationCoordinate],
    originals: &[Pcm],
    carriers: &[Pcm],
    identities: &[Pcm],
    contextual: &[Pcm],
) -> Result<Vec<HaarMacroAttentionPreviewReport>> {
    let Some(out) = out else {
        return Ok(Vec::new());
    };
    let count = coordinates.len();
    if [
        originals.len(),
        carriers.len(),
        identities.len(),
        contextual.len(),
    ]
    .into_iter()
    .any(|len| len != count)
    {
        return Err(Error::validation(
            "macro attention preview inputs do not share one excerpt count",
        ));
    }
    fs::create_dir(out).map_err(|error| {
        if error.kind() == std::io::ErrorKind::AlreadyExists {
            Error::validation(format!(
                "macro attention preview output already exists: {}",
                out.display()
            ))
        } else {
            Error::Io(error)
        }
    })?;
    let identity_reconstructions = reconstructions(carriers, identities)?;
    let contextual_reconstructions = reconstructions(carriers, contextual)?;
    coordinates
        .iter()
        .enumerate()
        .map(|(index, coordinate)| {
            let mut files = Vec::with_capacity(3);
            for (control, pcm) in [
                ("original", &originals[index]),
                ("four-channel-identity", &identity_reconstructions[index]),
                ("macro-context", &contextual_reconstructions[index]),
            ] {
                let path = out.join(format!(
                    "excerpt-{index:02}-source-{:02}-block-{:02}-{control}.wav",
                    coordinate.source_index, coordinate.block_index
                ));
                write_wav(pcm, &path)?;
                let bytes = fs::read(&path)?;
                files.push(HaarDetailPreviewFileReport {
                    control: control.to_owned(),
                    path: path_string(&path),
                    sha256: helena::provenance::sha256_hex(&bytes),
                });
            }
            Ok(HaarMacroAttentionPreviewReport {
                index,
                source_index: coordinate.source_index,
                block_index: coordinate.block_index,
                start_frame: coordinate.start_frame,
                end_frame: coordinate.end_frame,
                files,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::*;

    #[test]
    fn cli_binds_training_suffix_and_matched_source_chain() {
        let cli = crate::commands::Cli::try_parse_from([
            "helena",
            COMMAND,
            "--config",
            "experiment.toml",
            "--checkpoint",
            "macro",
            "--recipe-hash",
            &format!("sha256:{}", "a".repeat(64)),
            "--source-checkpoint",
            "vae",
            "--teacher-checkpoint",
            "teacher",
            "--split",
            "frame-split.json",
            "--training-max-windows",
            "384",
            "--training-loss-tokens",
            "32",
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
            "--max-windows",
            "6",
        ])
        .unwrap();
        let crate::commands::Command::EvaluateHaarMacroAttention(args) = cli.command else {
            panic!("parsed the wrong command");
        };
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.training_loss_tokens.get(), 32);
        assert_eq!(args.batch_size.get(), 1);
    }
}

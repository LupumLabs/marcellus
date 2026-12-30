use std::fs;
use std::io::Write;
use std::num::{NonZeroU64, NonZeroUsize};
use std::time::Instant;

use helena::{Error, ExperimentSpec, RecipeFingerprint, Result};
use helena_data::audio::SegmentFrames;
use helena_model::{
    HaarDetailProbeCheckpointMeta, HaarMacroAttentionConfig, HaarMacroAttentionSource,
    VaeCheckpointMeta,
};
use helena_train::runtime::{
    FrozenHaarMacroAttentionCorpus, HaarMacroAttentionCorpusRuntime, HaarMacroAttentionCorpusSpec,
    HaarMacroAttentionTrainSpec,
    freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress,
    train_haar_macro_attention_with_progress,
};
use helena_train::{
    CheckpointSchedule, HaarMacroAttentionLossTokens, HaarMacroAttentionTrainerConfig,
    ResidualProbeCorpusRuntime, RunMetrics, VaeTrainingBackend,
};

use crate::commands::TrainHaarMacroAttentionArgs;
use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_residual_probe::corpus_runtime;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::{
    StderrResidualProbeCorpusProgress, StderrResidualProbeProgress,
};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    BestCheckpointReport, HaarMacroAttentionSourceReport, ResidualProbeSourceReport,
    TrainHaarMacroAttentionReport,
};

pub(super) const COMMAND: &str = "train-haar-macro-attention";
pub(super) const EXCERPT_TOKENS: usize = 192;
const SAMPLE_RATE: u32 = 48_000;
const LOG_EVERY: NonZeroU64 = NonZeroU64::new(100).unwrap();

#[derive(Clone, Copy)]
pub(super) struct MacroExcerptLayout {
    pub(super) samples: usize,
    pub(super) tokens: usize,
    pub(super) hop_samples: usize,
}

impl MacroExcerptLayout {
    pub(super) fn validate(
        experiment: &ExperimentSpec,
        segment_frames: &SegmentFrames,
    ) -> Result<Self> {
        Self::new(
            experiment.sample_rate().get(),
            segment_frames.window_frames().get(),
            segment_frames.hop_frames().get(),
        )
    }

    fn new(sample_rate: u32, window_samples: usize, hop_samples: usize) -> Result<Self> {
        let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
        let samples = token_samples
            .checked_mul(EXCERPT_TOKENS)
            .ok_or_else(|| Error::validation("macro excerpt length overflows usize"))?;
        let expected_hop_samples = samples / 2;
        if sample_rate != SAMPLE_RATE
            || window_samples != samples
            || hop_samples != expected_hop_samples
        {
            return Err(Error::validation(format!(
                "macro attention requires {samples}-frame excerpts with a {expected_hop_samples}-frame hop at {SAMPLE_RATE} Hz"
            )));
        }
        Ok(Self {
            samples,
            tokens: EXCERPT_TOKENS,
            hop_samples: expected_hop_samples,
        })
    }

    pub(super) fn scored_samples(self, loss_tokens: HaarMacroAttentionLossTokens) -> usize {
        loss_tokens.get() * HaarMacroAttentionConfig::default().token_waveform_samples()
    }

    pub(super) fn context_samples(self, loss_tokens: HaarMacroAttentionLossTokens) -> usize {
        self.samples - self.scored_samples(loss_tokens)
    }
}

pub(super) fn train_haar_macro_attention(
    args: TrainHaarMacroAttentionArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    let experiment = load_spec(&args.config)?;
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not supported for macro attention; set batch_size = 1",
            experiment.training().batch_size()
        )));
    }
    let backend = VaeTrainingBackend::from(args.backend);
    helena_train::validate_vae_training_backend(backend)?;
    let source_runtime = corpus_runtime(backend, args.freeze_batch_size)?;
    let teacher_runtime = match backend {
        VaeTrainingBackend::Cpu => HaarMacroAttentionCorpusRuntime::Cpu,
        VaeTrainingBackend::Wgpu => HaarMacroAttentionCorpusRuntime::Wgpu,
    };
    let source_recipe = parse_recipe_fingerprint(&args.source_recipe_hash)?;
    let teacher_recipe = parse_recipe_fingerprint(&args.teacher_recipe_hash)?;
    let source_meta = VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?;
    source_meta.provenance.verify_recipe(&source_recipe)?;
    validate_source_sample_rate(
        source_meta.config.synth.sample_rate,
        experiment.sample_rate().get(),
    )?;
    let teacher_meta = HaarDetailProbeCheckpointMeta::load_from_dir(&args.teacher_checkpoint)?;
    teacher_meta.provenance.verify_recipe(&teacher_recipe)?;
    teacher_meta.verify_source_checkpoint(&args.source_checkpoint)?;

    let segment_frames = SegmentFrames::new(
        experiment.sample_rate(),
        experiment.target_audio().segmentation().window_seconds(),
        experiment.target_audio().segmentation().overlap_seconds(),
    )?;
    let layout = MacroExcerptLayout::validate(&experiment, &segment_frames)?;
    let loss_tokens = HaarMacroAttentionLossTokens::new(args.loss_tokens.get())?;
    if loss_tokens.get() >= layout.tokens {
        return Err(Error::validation(
            "macro attention loss suffix must leave at least one prefix token",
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
    let training_regions = split.training_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "macro-attention training",
            regions: Some(&training_regions),
        },
        &experiment,
        &source_meta,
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

    let source_progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, source_runtime);
    let teacher_progress_runtime = match teacher_runtime {
        HaarMacroAttentionCorpusRuntime::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        HaarMacroAttentionCorpusRuntime::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(NonZeroUsize::new(1).unwrap())
        }
    };
    let teacher_progress =
        StderrResidualProbeCorpusProgress::for_command(COMMAND, teacher_progress_runtime);
    let freeze_started = Instant::now();
    let corpus = freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress(
        HaarMacroAttentionCorpusSpec {
            source_vae_dir: &args.source_checkpoint,
            source_vae_recipe: &source_recipe,
            teacher_dir: &args.teacher_checkpoint,
            teacher_recipe: &teacher_recipe,
            data: data.batches(),
            source_runtime,
            teacher_runtime,
        },
        &source_progress,
        &teacher_progress,
    )?;
    let freeze_seconds = freeze_started.elapsed().as_secs_f64();
    trainer.validate_batches(corpus.batches())?;
    let recipe = split.macro_attention_recipe(
        &experiment,
        corpus.source(),
        trainer,
        args.max_windows.get(),
    )?;
    let max_steps = experiment.training().max_steps();
    let checkpoint_every = args.checkpoint_every.unwrap_or(max_steps);
    fs::create_dir_all(&args.out)?;
    let checkpoints =
        CheckpointSchedule::new(&args.out, checkpoint_every, recipe)?.with_best_epoch_mean_loss();
    let progress = StderrResidualProbeProgress::for_command(COMMAND, backend.as_str());
    let metrics = train_haar_macro_attention_with_progress(
        HaarMacroAttentionTrainSpec {
            corpus: &corpus,
            teacher_dir: &args.teacher_checkpoint,
            trainer,
            max_steps,
            log_every: LOG_EVERY,
            seed: experiment.training().seed(),
            backend,
            checkpoints,
            run_id: experiment.experiment_name().to_owned(),
        },
        &progress,
    )?;
    write_json(
        stdout,
        &build_report(
            &args,
            &experiment,
            &split,
            &data,
            &corpus,
            layout,
            loss_tokens,
            source_runtime,
            teacher_runtime,
            freeze_seconds,
            recipe,
            metrics,
        )?,
    )
}

#[allow(clippy::too_many_arguments)]
fn build_report(
    args: &TrainHaarMacroAttentionArgs,
    experiment: &ExperimentSpec,
    split: &HaarDetailFrameSplit,
    data: &ResidualProbeData,
    corpus: &FrozenHaarMacroAttentionCorpus,
    layout: MacroExcerptLayout,
    loss_tokens: HaarMacroAttentionLossTokens,
    source_runtime: ResidualProbeCorpusRuntime,
    teacher_runtime: HaarMacroAttentionCorpusRuntime,
    freeze_seconds: f64,
    recipe: RecipeFingerprint,
    metrics: RunMetrics,
) -> Result<TrainHaarMacroAttentionReport> {
    Ok(TrainHaarMacroAttentionReport {
        project: experiment.project().to_owned(),
        experiment_name: experiment.experiment_name().to_owned(),
        backend: VaeTrainingBackend::from(args.backend).as_str().to_owned(),
        source_freeze: source_runtime_name(source_runtime),
        teacher_freeze: teacher_runtime_name(teacher_runtime).to_owned(),
        corpus_freeze_seconds: freeze_seconds,
        audio_files: data.digests().len(),
        excerpts: data.windows(),
        excerpt_samples: layout.samples,
        excerpt_tokens: layout.tokens,
        selection_hop_samples: layout.hop_samples,
        loss_tokens: loss_tokens.get(),
        scored_samples: layout.scored_samples(loss_tokens),
        context_samples: layout.context_samples(loss_tokens),
        sample_rate: experiment.sample_rate().get(),
        channels: corpus.source().probe().source.vae().config.synth.channels,
        topology: HaarMacroAttentionConfig::default(),
        source: source_report(
            corpus.source(),
            &args.source_checkpoint,
            &args.teacher_checkpoint,
        ),
        frame_split: split.report(&args.split)?,
        max_windows: args.max_windows.get(),
        input_audio: audio_input_digest_reports(data.digests()),
        max_steps: experiment.training().max_steps().get(),
        steps: metrics.steps,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        best_checkpoint: metrics
            .best_checkpoint
            .as_ref()
            .map(BestCheckpointReport::from),
        loss_samples: metrics.loss_samples,
        checkpoint_dir: path_string(&args.out),
        experiment_config_hash: experiment.config_fingerprint()?.to_string(),
        recipe_hash: recipe.to_string(),
    })
}

pub(super) fn source_report(
    source: &HaarMacroAttentionSource,
    source_checkpoint: &std::path::Path,
    teacher_checkpoint: &std::path::Path,
) -> HaarMacroAttentionSourceReport {
    let probe = source.probe();
    let vae = probe.source.vae();
    HaarMacroAttentionSourceReport {
        vae: ResidualProbeSourceReport {
            checkpoint_dir: path_string(source_checkpoint),
            recipe_hash: vae.provenance.recipe.to_string(),
            run_id: vae.provenance.run_id.clone(),
            step: vae.provenance.step,
            weights_file: path_string(&vae.provenance.weights_file),
            weights_fingerprint: probe.source.weights().to_string(),
        },
        teacher_checkpoint_dir: path_string(teacher_checkpoint),
        teacher_recipe_hash: probe.provenance.recipe.to_string(),
        teacher_run_id: probe.provenance.run_id.clone(),
        teacher_step: probe.provenance.step,
        teacher_weights: source.probe_weights().to_string(),
        normalization_fingerprint: probe.normalization.fingerprint().to_string(),
    }
}

pub(super) fn source_runtime_name(runtime: ResidualProbeCorpusRuntime) -> String {
    match runtime {
        ResidualProbeCorpusRuntime::CpuParallel => "cpu_parallel".to_owned(),
        ResidualProbeCorpusRuntime::Wgpu { batch_size } => {
            format!("wgpu_batched:{}", batch_size.get())
        }
    }
}

pub(super) fn teacher_runtime_name(runtime: HaarMacroAttentionCorpusRuntime) -> &'static str {
    match runtime {
        HaarMacroAttentionCorpusRuntime::Cpu => "cpu_sequential",
        HaarMacroAttentionCorpusRuntime::Wgpu => "wgpu_sequential",
    }
}

pub(super) fn validate_source_sample_rate(source_rate: u32, experiment_rate: u32) -> Result<()> {
    if source_rate != experiment_rate {
        return Err(Error::validation(format!(
            "macro attention source VAE sample rate {source_rate} does not match experiment sample rate {experiment_rate}"
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::*;

    #[test]
    fn cli_requires_explicit_suffix_and_source_chain() {
        let cli = crate::commands::Cli::try_parse_from([
            "helena",
            COMMAND,
            "--config",
            "experiment.toml",
            "--source-checkpoint",
            "vae",
            "--source-recipe-hash",
            &format!("sha256:{}", "a".repeat(64)),
            "--teacher-checkpoint",
            "teacher",
            "--teacher-recipe-hash",
            &format!("sha256:{}", "b".repeat(64)),
            "--split",
            "frame-split.json",
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
            "--out",
            "macro",
            "--max-windows",
            "3",
            "--loss-tokens",
            "32",
        ])
        .unwrap();
        let crate::commands::Command::TrainHaarMacroAttention(args) = cli.command else {
            panic!("parsed the wrong command");
        };
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.loss_tokens.get(), 32);
    }

    #[test]
    fn excerpt_layout_is_exact_and_rejects_geometry_drift() {
        let layout = MacroExcerptLayout::new(48_000, 196_608, 98_304).unwrap();
        let suffix = HaarMacroAttentionLossTokens::new(32).unwrap();
        assert_eq!(layout.tokens, 192);
        assert_eq!(layout.context_samples(suffix), 163_840);
        assert_eq!(layout.scored_samples(suffix), 32_768);
        assert!(MacroExcerptLayout::new(44_100, 196_608, 98_304).is_err());
        assert!(MacroExcerptLayout::new(48_000, 196_607, 98_304).is_err());
        assert!(MacroExcerptLayout::new(48_000, 196_608, 98_303).is_err());
    }

    #[test]
    fn source_vae_must_share_the_experiment_audio_clock() {
        assert!(validate_source_sample_rate(48_000, 48_000).is_ok());
        assert!(validate_source_sample_rate(44_100, 48_000).is_err());
    }
}

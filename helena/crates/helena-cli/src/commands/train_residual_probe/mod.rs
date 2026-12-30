use std::fs;
use std::io::Write;
use std::num::{NonZeroU64, NonZeroUsize};
use std::time::Instant;

use helena::{Error, Result};
use helena_model::{ResidualProbeCheckpointMeta, VaeCheckpointMeta};
use helena_train::{
    CheckpointSchedule, ResidualProbeCorpusRuntime, ResidualProbeTrainSpec,
    ResidualProbeTrainerConfig, VaeReconstructionSpec, VaeTrainingBackend,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
    train_residual_probe_with_progress,
};

use crate::commands::TrainResidualProbeArgs;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, write_json};

mod config;
pub(in crate::commands) mod data;
pub(in crate::commands) mod progress;
mod recipe;
mod report;

use config::ResidualProbeRunConfig;
use data::{ResidualProbeData, ResidualProbeDataSpec};
use progress::{StderrResidualProbeCorpusProgress, StderrResidualProbeProgress};
use recipe::{ResidualProbeRecipeSpec, residual_probe_recipe};
use report::{ResidualProbeReportSpec, build_residual_probe_report};

const LOG_EVERY: NonZeroU64 = NonZeroU64::new(100).unwrap();
const DEFAULT_WGPU_FREEZE_BATCH_SIZE: NonZeroUsize = NonZeroUsize::new(16).unwrap();

pub(super) fn train_residual_probe(
    args: TrainResidualProbeArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    let experiment = load_spec(&args.config)?;
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not yet supported for residual-probe training; set batch_size = 1",
            experiment.training().batch_size()
        )));
    }
    let backend = VaeTrainingBackend::from(args.backend);
    helena_train::validate_vae_training_backend(backend)?;
    let corpus_runtime = corpus_runtime(backend, args.freeze_batch_size)?;
    let source_recipe = parse_recipe_fingerprint(&args.source_recipe_hash)?;
    let source_meta = VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?;
    source_meta.provenance.verify_recipe(&source_recipe)?;
    if source_meta.config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "source VAE sample rate {} does not match experiment sample rate {}",
            source_meta.config.synth.sample_rate,
            experiment.sample_rate().get()
        )));
    }

    let run = ResidualProbeRunConfig::load(&args.probe_config)?;
    let experiment_config_hash = experiment.config_fingerprint()?.to_string();
    let probe_config_hash = run.fingerprint()?.to_string();
    let probe_config = serde_json::to_value(&run)?;
    let decoder = run.decoder()?;
    ResidualProbeCheckpointMeta::validate_composition(&decoder, &source_meta)?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: args.manifest.as_deref(),
            root: args.root.as_deref(),
            audio: &args.audio,
            max_windows: args.max_windows,
            command: "train-residual-probe",
            purpose: "residual-probe training",
            regions: None,
        },
        &experiment,
        &source_meta,
        run.max_window(),
    )?;
    let freeze_progress = StderrResidualProbeCorpusProgress::new(corpus_runtime);
    let freeze_started = Instant::now();
    let corpus = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &source_recipe,
        data.batches(),
        corpus_runtime,
        &freeze_progress,
    )?;
    let corpus_freeze_seconds = freeze_started.elapsed().as_secs_f64();
    ResidualProbeCheckpointMeta::validate_composition(&decoder, corpus.source_vae())?;

    let recipe = residual_probe_recipe(ResidualProbeRecipeSpec {
        experiment: &experiment,
        probe: &run,
        source_vae: corpus.source_vae(),
        source_weights: corpus.source_weights(),
        audio: data.digests(),
        max_windows: args.max_windows,
    })?;
    let max_steps = experiment.training().max_steps();
    let checkpoint_every = args.checkpoint_every.unwrap_or(max_steps);
    fs::create_dir_all(&args.out)?;
    let checkpoints =
        CheckpointSchedule::new(&args.out, checkpoint_every, recipe)?.with_best_epoch_mean_loss();
    let resolutions = run.resolution_pairs();
    let reconstruction = VaeReconstructionSpec::new(
        &resolutions,
        run.waveform_l1()?,
        run.complex_stft()?,
        run.residual_l1()?,
    );
    let progress = StderrResidualProbeProgress::new(backend.as_str());
    let metrics = train_residual_probe_with_progress(
        ResidualProbeTrainSpec {
            config: &decoder,
            corpus: &corpus,
            trainer: ResidualProbeTrainerConfig::new(experiment.training().learning_rate()),
            reconstruction,
            max_steps,
            log_every: LOG_EVERY,
            seed: experiment.training().seed(),
            backend,
            checkpoints,
            run_id: experiment.experiment_name().to_owned(),
        },
        &progress,
    )?;
    let report = build_residual_probe_report(
        ResidualProbeReportSpec {
            args: &args,
            experiment: &experiment,
            corpus: &corpus,
            data: &data,
            backend,
            recipe: &recipe,
            probe_config,
            experiment_config_hash,
            probe_config_hash,
            corpus_runtime,
            corpus_freeze_seconds,
        },
        metrics,
    );
    write_json(stdout, &report)
}

pub(in crate::commands) fn corpus_runtime(
    backend: VaeTrainingBackend,
    freeze_batch_size: Option<NonZeroUsize>,
) -> Result<ResidualProbeCorpusRuntime> {
    match (backend, freeze_batch_size) {
        (VaeTrainingBackend::Cpu, None) => Ok(ResidualProbeCorpusRuntime::cpu_parallel()),
        (VaeTrainingBackend::Cpu, Some(_)) => Err(Error::validation(
            "--freeze-batch-size is only valid with --backend wgpu; CPU freezing uses Rayon",
        )),
        (VaeTrainingBackend::Wgpu, batch_size) => Ok(ResidualProbeCorpusRuntime::wgpu(
            batch_size.unwrap_or(DEFAULT_WGPU_FREEZE_BATCH_SIZE),
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpu_corpus_runtime_rejects_wgpu_batch_policy() {
        let error = corpus_runtime(VaeTrainingBackend::Cpu, NonZeroUsize::new(4)).unwrap_err();

        assert!(matches!(error, Error::Validation(_)), "got {error:?}");
    }

    #[test]
    fn wgpu_corpus_runtime_has_a_bounded_default() {
        assert_eq!(
            corpus_runtime(VaeTrainingBackend::Wgpu, None).unwrap(),
            ResidualProbeCorpusRuntime::wgpu(DEFAULT_WGPU_FREEZE_BATCH_SIZE)
        );
    }
}

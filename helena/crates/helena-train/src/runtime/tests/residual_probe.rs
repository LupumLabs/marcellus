use super::*;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Default)]
struct RecordingCorpusProgress {
    started: AtomicUsize,
    completed: Mutex<Vec<usize>>,
    finished: AtomicUsize,
}

impl crate::runtime::ResidualProbeCorpusProgress for RecordingCorpusProgress {
    fn started(&self, total_batches: usize) {
        self.started.store(total_batches, Ordering::Relaxed);
    }

    fn batches_frozen(&self, completed_batches: usize, _total_batches: usize) {
        self.completed.lock().unwrap().push(completed_batches);
    }

    fn finished(&self, total_batches: usize) {
        self.finished.store(total_batches, Ordering::Relaxed);
    }
}

fn residual_config() -> CausalResidualDecoderConfig {
    CausalResidualDecoderConfig::new(
        2,
        vec![
            CausalResidualDecoderStageConfig::new(4, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(4)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1])
}

#[test]
fn residual_probe_freezes_on_cpu_trains_and_records_source_checkpoint() {
    let source_dir = tempdir().unwrap();
    let probe_dir = tempdir().unwrap();
    let source_config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();

    let corpus =
        freeze_trained_vae_residual_probe_corpus(source_dir.path(), &recipe(), &data).unwrap();
    let config = residual_config();
    let probe_recipe = other_recipe();
    let metrics = train_residual_probe(ResidualProbeTrainSpec {
        config: &config,
        corpus: &corpus,
        trainer: ResidualProbeTrainerConfig::new(1e-3),
        reconstruction: VaeReconstructionSpec::spectral(&VAE_RESOLUTIONS),
        max_steps: nz(2),
        log_every: nz(1),
        seed: 9,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(probe_dir.path(), nz(2), probe_recipe).unwrap(),
        run_id: "probe-run".into(),
    })
    .unwrap();

    assert_eq!(metrics.steps, 2);
    assert!(probe_dir.path().join(RESIDUAL_PROBE_META_FILE).exists());
    let meta = helena_model::ResidualProbeCheckpointMeta::load_from_dir(probe_dir.path()).unwrap();
    assert_eq!(meta.provenance.recipe, probe_recipe);
    assert_eq!(meta.provenance.run_id, "probe-run");
    assert_eq!(meta.source_vae.provenance.recipe, recipe());
    assert_eq!(meta.source_vae.provenance.run_id, "vae-run");
    assert_eq!(meta.source_weights, corpus.source_weights());
    assert!(meta.verify_source_checkpoint(source_dir.path()).is_ok());
}

#[test]
fn cpu_parallel_freeze_reports_each_completed_window() {
    let source_dir = tempdir().unwrap();
    let source_config = vae_config();
    let mut data = vae_data();
    data.extend(vae_data());
    data.extend(vae_data());
    train_vae(vae_spec(
        &source_config,
        &data[..1],
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let progress = RecordingCorpusProgress::default();

    let corpus =
        crate::runtime::freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
            source_dir.path(),
            &recipe(),
            &data,
            crate::runtime::ResidualProbeCorpusRuntime::cpu_parallel(),
            &progress,
        )
        .unwrap();

    let mut completed = progress.completed.lock().unwrap().clone();
    completed.sort_unstable();
    assert_eq!(corpus.batches().len(), 3);
    assert_eq!(progress.started.load(Ordering::Relaxed), 3);
    assert_eq!(completed, vec![1, 2, 3]);
    assert_eq!(progress.finished.load(Ordering::Relaxed), 3);
}

#[test]
fn residual_probe_rejects_wrong_source_recipe_before_freezing() {
    let source_dir = tempdir().unwrap();
    let source_config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();

    let error =
        match freeze_trained_vae_residual_probe_corpus(source_dir.path(), &other_recipe(), &data) {
            Ok(_) => panic!("source recipe mismatch must fail"),
            Err(error) => error,
        };

    assert!(matches!(error, Error::Checkpoint(_)));
}

#[test]
fn residual_probe_rejects_clock_mismatch_before_checkpoint_write() {
    let source_dir = tempdir().unwrap();
    let probe_dir = tempdir().unwrap();
    let source_config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let corpus =
        freeze_trained_vae_residual_probe_corpus(source_dir.path(), &recipe(), &data).unwrap();
    let mut mismatched = residual_config();
    mismatched.samples_per_frame = 1;
    let probe_recipe = other_recipe();

    let result = train_residual_probe(ResidualProbeTrainSpec {
        config: &mismatched,
        corpus: &corpus,
        trainer: ResidualProbeTrainerConfig::new(1e-3),
        reconstruction: VaeReconstructionSpec::spectral(&VAE_RESOLUTIONS),
        max_steps: nz(1),
        log_every: nz(1),
        seed: 9,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(probe_dir.path(), nz(1), probe_recipe).unwrap(),
        run_id: "probe-run".into(),
    });
    let error = match result {
        Ok(_) => panic!("clock mismatch must fail"),
        Err(error) => error,
    };

    assert!(matches!(error, Error::Shape { .. }));
    assert!(!probe_dir.path().join(RESIDUAL_PROBE_META_FILE).exists());
}

#[test]
fn residual_probe_rejects_objective_clock_before_checkpoint_write() {
    let source_dir = tempdir().unwrap();
    let probe_dir = tempdir().unwrap();
    let source_config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let corpus =
        freeze_trained_vae_residual_probe_corpus(source_dir.path(), &recipe(), &data).unwrap();
    let config = residual_config();
    let reconstruction = VaeReconstructionSpec::spectral(&VAE_RESOLUTIONS)
        .with_frame_energy_variation(FrameEnergyVariationLoss::new(1.0, 4, 1e-4).unwrap());
    let probe_recipe = other_recipe();

    let result = train_residual_probe(ResidualProbeTrainSpec {
        config: &config,
        corpus: &corpus,
        trainer: ResidualProbeTrainerConfig::new(1e-3),
        reconstruction,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 9,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(probe_dir.path(), nz(1), probe_recipe).unwrap(),
        run_id: "probe-run".into(),
    });
    let error = match result {
        Ok(_) => panic!("objective clock mismatch must fail"),
        Err(error) => error,
    };

    assert!(matches!(error, Error::Validation(_)));
    assert!(!probe_dir.path().join(RESIDUAL_PROBE_META_FILE).exists());
}

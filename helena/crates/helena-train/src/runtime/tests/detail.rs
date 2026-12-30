use super::*;

struct ReplaceTeacherOnSourceFinish {
    sidecar: std::path::PathBuf,
    replacement: helena_model::HaarDetailProbeCheckpointMeta,
}

impl ResidualProbeCorpusProgress for ReplaceTeacherOnSourceFinish {
    fn finished(&self, _total_batches: usize) {
        self.replacement.save(&self.sidecar).unwrap();
    }
}

#[test]
fn haar_detail_probe_freezes_trains_and_authenticates_source() {
    let source_dir = tempdir().unwrap();
    let probe_dir = tempdir().unwrap();
    let source_config = haar_detail_source_config();
    let source_data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &source_data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let data = vec![
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.17).sin() * 0.3)
                .collect(),
        )
        .unwrap(),
        WaveformBatch::mono(
            (0..32)
                .map(|index| (index as f32 * 0.31 + 0.4).cos() * 0.2)
                .collect(),
        )
        .unwrap(),
    ];
    let corpus =
        freeze_trained_vae_haar_detail_corpus(source_dir.path(), &recipe(), &data).unwrap();
    let probe_recipe = other_recipe();

    let metrics = train_haar_detail_probe(HaarDetailProbeTrainSpec {
        corpus: &corpus,
        trainer: crate::HaarDetailProbeTrainerConfig::new(
            1e-3,
            helena_model::HaarDetailProbeConfig::default(),
        ),
        max_steps: nz(2),
        log_every: nz(1),
        seed: 9,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(probe_dir.path(), nz(2), probe_recipe).unwrap(),
        run_id: "haar-detail-run".into(),
    })
    .unwrap();

    assert_eq!(metrics.steps, 2);
    let meta =
        helena_model::HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir.path()).unwrap();
    assert_eq!(meta.provenance.recipe, probe_recipe);
    assert_eq!(meta.provenance.run_id, "haar-detail-run");
    assert_eq!(&meta.normalization, corpus.normalization());
    assert!(meta.verify_source_checkpoint(source_dir.path()).is_ok());
}

#[test]
fn transient_probe_preflights_every_batch_before_checkpointing() {
    let source_dir = tempdir().unwrap();
    let output_root = tempdir().unwrap();
    let probe_dir = output_root.path().join("probe");
    let source_config = haar_detail_source_config();
    let source_data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &source_data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let data = vec![
        WaveformBatch::mono(
            (0..512)
                .map(|index| (index as f32 * 0.17).sin() * 0.3)
                .collect(),
        )
        .unwrap(),
        WaveformBatch::mono(
            (0..480)
                .map(|index| (index as f32 * 0.31 + 0.4).cos() * 0.2)
                .collect(),
        )
        .unwrap(),
    ];
    let corpus =
        freeze_trained_vae_haar_detail_corpus(source_dir.path(), &recipe(), &data).unwrap();
    let error = train_haar_detail_probe(HaarDetailProbeTrainSpec {
        corpus: &corpus,
        trainer: crate::HaarDetailProbeTrainerConfig::new(
            1e-3,
            helena_model::HaarDetailProbeConfig::default(),
        )
        .with_objective(helena_model::HaarDetailProbeObjectiveProfile::TransientSpectralV1),
        max_steps: nz(2),
        log_every: nz(1),
        seed: 9,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(&probe_dir, nz(1), other_recipe()).unwrap(),
        run_id: "haar-detail-transient-run".into(),
    })
    .unwrap_err();

    assert!(error.to_string().contains("training batch 1"));
    assert!(!probe_dir.exists());
}

#[test]
fn haar_detail_freeze_rejects_direct_carrier_before_loading_weights() {
    let source_dir = tempdir().unwrap();
    let source_config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let source_meta = helena_model::VaeCheckpointMeta::load_from_dir(source_dir.path()).unwrap();
    std::fs::remove_file(
        source_meta
            .provenance
            .resolve_weights(source_dir.path())
            .unwrap(),
    )
    .unwrap();

    let error = match freeze_trained_vae_haar_detail_corpus(source_dir.path(), &recipe(), &data) {
        Ok(_) => panic!("direct carrier must not define a Haar detail corpus"),
        Err(error) => error,
    };

    assert!(matches!(error, Error::Validation(_)));
}

#[test]
fn haar_detail_adapter_freezes_trains_and_checkpoints_authenticated_sources() {
    let vae_dir = tempdir().unwrap();
    let probe_dir = tempdir().unwrap();
    let adapter_dir = tempdir().unwrap();
    let config = haar_detail_adapter_source_config();
    let data = haar_detail_adapter_data();
    train_vae(vae_spec(&config, &data, checkpoints(vae_dir.path()))).unwrap();

    let probe_corpus =
        freeze_trained_vae_haar_detail_corpus(vae_dir.path(), &recipe(), &data).unwrap();
    train_haar_detail_probe(HaarDetailProbeTrainSpec {
        corpus: &probe_corpus,
        trainer: crate::HaarDetailProbeTrainerConfig::new(
            1e-3,
            helena_model::HaarDetailProbeConfig::default(),
        ),
        max_steps: nz(1),
        log_every: nz(1),
        seed: 11,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(probe_dir.path(), nz(1), other_recipe()).unwrap(),
        run_id: "teacher-run".into(),
    })
    .unwrap();

    let adapter_corpus = freeze_trained_haar_detail_adapter_corpus(
        vae_dir.path(),
        &recipe(),
        probe_dir.path(),
        &other_recipe(),
        &data,
        helena_model::HaarDetailAdapterInputPath::CarrierHaar,
    )
    .unwrap();
    let metrics = train_haar_detail_adapter(HaarDetailAdapterTrainSpec {
        corpus: &adapter_corpus,
        trainer: crate::HaarDetailAdapterTrainerConfig::new(1e-3),
        max_steps: nz(2),
        log_every: nz(1),
        seed: 13,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(adapter_dir.path(), nz(2), third_recipe()).unwrap(),
        run_id: "adapter-run".into(),
    })
    .unwrap();

    assert_eq!(metrics.steps, 2);
    assert_eq!(
        adapter_corpus.config().input_path(),
        helena_model::HaarDetailAdapterInputPath::CarrierHaar
    );
    let meta =
        helena_model::HaarDetailAdapterCheckpointMeta::load_from_dir(adapter_dir.path()).unwrap();
    assert_eq!(meta.provenance.recipe, third_recipe());
    assert_eq!(meta.provenance.run_id, "adapter-run");
    assert_eq!(meta.config.latent_dim(), 2);
    assert_eq!(
        meta.config.input_path(),
        helena_model::HaarDetailAdapterInputPath::CarrierHaar
    );
    assert!(
        meta.source
            .verify_checkpoints(vae_dir.path(), probe_dir.path())
            .is_ok()
    );
}

#[test]
fn macro_attention_freezes_independent_residuals_and_checkpoints_exact_teacher() {
    let source_dir = tempdir().unwrap();
    let teacher_dir = tempdir().unwrap();
    let macro_dir = tempdir().unwrap();
    let prior_dir = tempdir().unwrap();
    let decoded_prior_dir = tempdir().unwrap();
    let deployed_prior_dir = tempdir().unwrap();
    let physical_prior_dir = tempdir().unwrap();
    let factorized_prior_dir = tempdir().unwrap();
    let stochastic_prior_dir = tempdir().unwrap();
    let variogram_prior_dir = tempdir().unwrap();
    let first_difference_prior_dir = tempdir().unwrap();
    let local_innovation_prior_dir = tempdir().unwrap();
    let source_config = haar_detail_source_config();
    let source_data = vae_data();
    train_vae(vae_spec(
        &source_config,
        &source_data,
        checkpoints(source_dir.path()),
    ))
    .unwrap();
    let teacher_data = vec![
        WaveformBatch::mono(
            (0..2_048)
                .map(|index| (index as f32 * 0.17).sin() * 0.3)
                .collect(),
        )
        .unwrap(),
    ];
    let probe_corpus =
        freeze_trained_vae_haar_detail_corpus(source_dir.path(), &recipe(), &teacher_data).unwrap();
    train_haar_detail_probe(HaarDetailProbeTrainSpec {
        corpus: &probe_corpus,
        trainer: crate::HaarDetailProbeTrainerConfig::new(
            1e-3,
            helena_model::HaarDetailProbeConfig::four_channel_v1(),
        ),
        max_steps: nz(1),
        log_every: nz(1),
        seed: 17,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(teacher_dir.path(), nz(1), other_recipe()).unwrap(),
        run_id: "macro-teacher".into(),
    })
    .unwrap();
    let macro_data = vec![
        WaveformBatch::mono(
            (0..2_048)
                .map(|index| {
                    let time = index as f32;
                    (time * 0.11).sin() * 0.2 + (time * 0.29).cos() * 0.04
                })
                .collect(),
        )
        .unwrap(),
    ];
    let source_recipe = recipe();
    let teacher_recipe = other_recipe();
    let drifted_source_dir = tempdir().unwrap();
    let mut drifted_source =
        helena_model::VaeCheckpointMeta::load_from_dir(source_dir.path()).unwrap();
    drifted_source.provenance.run_id = "drifted-source".into();
    drifted_source
        .save(drifted_source_dir.path().join(VAE_META_FILE))
        .unwrap();
    let error = match freeze_trained_vae_haar_macro_attention_corpus(HaarMacroAttentionCorpusSpec {
        source_vae_dir: drifted_source_dir.path(),
        source_vae_recipe: &source_recipe,
        teacher_dir: teacher_dir.path(),
        teacher_recipe: &teacher_recipe,
        data: &macro_data,
        source_runtime: ResidualProbeCorpusRuntime::wgpu(std::num::NonZeroUsize::MIN),
        teacher_runtime: HaarMacroAttentionCorpusRuntime::Wgpu,
    }) {
        Ok(_) => panic!("source metadata drift must fail before selecting WGPU"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("metadata no longer matches"));

    let swapped_teacher_dir = tempdir().unwrap();
    let teacher_meta =
        helena_model::HaarDetailProbeCheckpointMeta::load_from_dir(teacher_dir.path()).unwrap();
    let teacher_weights = teacher_meta
        .provenance
        .resolve_weights(teacher_dir.path())
        .unwrap();
    std::fs::copy(
        teacher_weights,
        swapped_teacher_dir
            .path()
            .join(&teacher_meta.provenance.weights_file),
    )
    .unwrap();
    teacher_meta
        .save(
            swapped_teacher_dir
                .path()
                .join(helena_model::HAAR_DETAIL_PROBE_META_FILE),
        )
        .unwrap();
    let mut replacement = teacher_meta;
    replacement.source =
        helena_model::HaarDetailProbeSource::new(drifted_source, replacement.source.weights())
            .unwrap();
    let swap_progress = ReplaceTeacherOnSourceFinish {
        sidecar: swapped_teacher_dir
            .path()
            .join(helena_model::HAAR_DETAIL_PROBE_META_FILE),
        replacement,
    };
    let error = match freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress(
        HaarMacroAttentionCorpusSpec {
            source_vae_dir: source_dir.path(),
            source_vae_recipe: &source_recipe,
            teacher_dir: swapped_teacher_dir.path(),
            teacher_recipe: &teacher_recipe,
            data: &macro_data,
            source_runtime: ResidualProbeCorpusRuntime::default(),
            teacher_runtime: HaarMacroAttentionCorpusRuntime::default(),
        },
        &swap_progress,
        &NoResidualProbeCorpusProgress,
    ) {
        Ok(_) => panic!("a teacher swap must not accept residuals from another source VAE"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("metadata no longer matches"));

    let corpus = freeze_trained_vae_haar_macro_attention_corpus(HaarMacroAttentionCorpusSpec {
        source_vae_dir: source_dir.path(),
        source_vae_recipe: &source_recipe,
        teacher_dir: teacher_dir.path(),
        teacher_recipe: &teacher_recipe,
        data: &macro_data,
        source_runtime: ResidualProbeCorpusRuntime::default(),
        teacher_runtime: HaarMacroAttentionCorpusRuntime::default(),
    })
    .unwrap();
    let rejected_root = tempdir().unwrap();
    let rejected_dir = rejected_root.path().join("macro");
    let error = train_haar_macro_attention(HaarMacroAttentionTrainSpec {
        corpus: &corpus,
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroAttentionTrainerConfig::new(
            1e-3,
            crate::HaarMacroAttentionLossTokens::new(3).unwrap(),
        ),
        max_steps: nz(1),
        log_every: nz(1),
        seed: 19,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(&rejected_dir, nz(1), third_recipe()).unwrap(),
        run_id: "rejected-macro-run".into(),
    })
    .unwrap_err();
    assert!(error.to_string().contains("retain a prefix"));
    assert!(!rejected_dir.exists());
    let macro_recipe = third_recipe();
    let metrics = train_haar_macro_attention(HaarMacroAttentionTrainSpec {
        corpus: &corpus,
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroAttentionTrainerConfig::new(
            1e-3,
            crate::HaarMacroAttentionLossTokens::new(1).unwrap(),
        ),
        max_steps: nz(1),
        log_every: nz(1),
        seed: 19,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(macro_dir.path(), nz(1), macro_recipe).unwrap(),
        run_id: "macro-run".into(),
    })
    .unwrap();

    assert_eq!(metrics.steps, 1);
    let meta =
        helena_model::HaarMacroAttentionCheckpointMeta::load_from_dir(macro_dir.path()).unwrap();
    assert_eq!(meta.provenance.recipe, macro_recipe);
    assert_eq!(meta.provenance.run_id, "macro-run");
    corpus
        .source()
        .verify_loaded_source(meta.source.probe(), meta.source.probe_weights())
        .unwrap();
    let device = helena_model::cpu_device();
    helena_model::load_haar_macro_attention(
        macro_dir.path(),
        &macro_recipe,
        corpus.source(),
        &device,
    )
    .unwrap();

    let prior_corpus = freeze_trained_haar_macro_prior_corpus(
        macro_dir.path(),
        &macro_recipe,
        &corpus,
        crate::HaarMacroPriorTargetTokens::new(1).unwrap(),
    )
    .unwrap();
    assert_eq!(prior_corpus.batches().len(), 1);
    let drifted_attention_dir = tempdir().unwrap();
    std::fs::copy(
        meta.provenance.resolve_weights(macro_dir.path()).unwrap(),
        drifted_attention_dir
            .path()
            .join(&meta.provenance.weights_file),
    )
    .unwrap();
    let mut drifted_attention = meta.clone();
    drifted_attention.provenance.run_id = "drifted-attention".into();
    drifted_attention
        .save(
            drifted_attention_dir
                .path()
                .join(helena_model::HAAR_MACRO_ATTENTION_META_FILE),
        )
        .unwrap();
    let rejected_prior_root = tempdir().unwrap();
    let rejected_prior_dir = rejected_prior_root.path().join("prior");
    let error = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: drifted_attention_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::gaussian_64_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::GaussianNllV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 23,
        backend: VaeTrainingBackend::Wgpu,
        checkpoints: CheckpointSchedule::new(&rejected_prior_dir, nz(1), recipe()).unwrap(),
        run_id: "rejected-macro-prior-run".into(),
    })
    .unwrap_err();
    assert!(error.to_string().contains("metadata no longer matches"));
    assert!(!rejected_prior_dir.exists());

    let prior_recipe = recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::gaussian_64_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::GaussianNllV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 23,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(prior_dir.path(), nz(1), prior_recipe).unwrap(),
        run_id: "macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    let prior_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(prior_meta.provenance.recipe, prior_recipe);
    assert_eq!(prior_meta.provenance.run_id, "macro-prior-run");
    assert_eq!(
        prior_meta.source.identity().unwrap(),
        prior_corpus.source().identity().unwrap()
    );

    let decoded_recipe = third_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::deterministic_location_mlp_256_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 29,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(decoded_prior_dir.path(), nz(1), decoded_recipe)
            .unwrap(),
        run_id: "decoded-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    let decoded_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(decoded_prior_dir.path())
            .unwrap();
    assert_eq!(
        decoded_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
    );

    let deployed_recipe = other_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::deterministic_location_mlp_256_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 31,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(deployed_prior_dir.path(), nz(1), deployed_recipe)
            .unwrap(),
        run_id: "deployed-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    let deployed_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(deployed_prior_dir.path())
            .unwrap();
    assert_eq!(
        deployed_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
    );

    let physical_recipe = third_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 37,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(physical_prior_dir.path(), nz(1), physical_recipe)
            .unwrap(),
        run_id: "physical-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    assert!(
        metrics.loss_samples[0]
            .scalars
            .contains_key(crate::HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS)
    );
    let physical_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(physical_prior_dir.path())
            .unwrap();
    assert_eq!(
        physical_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
    );
    assert_eq!(
        physical_meta.config,
        HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
    );

    let factorized_recipe = other_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 41,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(factorized_prior_dir.path(), nz(1), factorized_recipe)
            .unwrap(),
        run_id: "factorized-physical-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    assert!(
        metrics.loss_samples[0]
            .scalars
            .contains_key(crate::HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS)
    );
    let factorized_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(factorized_prior_dir.path())
            .unwrap();
    assert_eq!(
        factorized_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
    );
    assert_eq!(
        factorized_meta.config,
        HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
    );

    let stochastic_recipe = third_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 43,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(stochastic_prior_dir.path(), nz(1), stochastic_recipe)
            .unwrap(),
        run_id: "stochastic-physical-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    assert!(
        metrics.loss_samples[0]
            .scalars
            .contains_key(crate::HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS)
    );
    let stochastic_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(stochastic_prior_dir.path())
            .unwrap();
    assert_eq!(
        stochastic_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
    );
    assert_eq!(
        stochastic_meta.config,
        HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
    );

    let variogram_recipe = other_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 47,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(variogram_prior_dir.path(), nz(1), variogram_recipe)
            .unwrap(),
        run_id: "stochastic-variogram-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    for metric in [
        crate::HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS,
        crate::HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION,
    ] {
        assert!(metrics.loss_samples[0].scalars.contains_key(metric));
    }
    let variogram_meta =
        helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(variogram_prior_dir.path())
            .unwrap();
    assert_eq!(
        variogram_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
    );
    assert_eq!(
        variogram_meta.config,
        HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
    );

    let first_difference_recipe = third_recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config: HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1(),
        objective:
            helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 53,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(
            first_difference_prior_dir.path(),
            nz(1),
            first_difference_recipe,
        )
        .unwrap(),
        run_id: "stochastic-first-difference-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    for metric in [
        crate::HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS,
        crate::HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
        crate::HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
    ] {
        assert!(metrics.loss_samples[0].scalars.contains_key(metric));
    }
    let first_difference_meta = helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(
        first_difference_prior_dir.path(),
    )
    .unwrap();
    assert_eq!(
        first_difference_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
    );
    assert_eq!(
        first_difference_meta.config,
        HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
    );

    let local_recipe = recipe();
    let metrics = train_haar_macro_prior(HaarMacroPriorTrainSpec {
        corpus: &prior_corpus,
        attention_dir: macro_dir.path(),
        teacher_dir: teacher_dir.path(),
        trainer: crate::HaarMacroPriorTrainerConfig::new(1e-3),
        prior_config:
            HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1(),
        objective: helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1,
        max_steps: nz(1),
        log_every: nz(1),
        seed: 59,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(
            local_innovation_prior_dir.path(),
            nz(1),
            local_recipe,
        )
        .unwrap(),
        run_id: "stochastic-local-innovation-macro-prior-run".into(),
    })
    .unwrap();
    assert_eq!(metrics.steps, 1);
    let local_meta = helena_model::HaarMacroPriorCheckpointMeta::load_from_dir(
        local_innovation_prior_dir.path(),
    )
    .unwrap();
    assert_eq!(
        local_meta.objective,
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
    );
    assert_eq!(
        local_meta.config,
        HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1()
    );
}

#[test]
fn macro_attention_corpus_preflights_extents_before_loading_a_teacher() {
    let empty_teacher_dir = tempdir().unwrap();
    let residuals = vec![crate::HaarDetailResidualBatch::new(1, vec![0.0; 1_024]).unwrap()];

    let error = match freeze_trained_haar_macro_attention_corpus(
        empty_teacher_dir.path(),
        &other_recipe(),
        &residuals,
    ) {
        Ok(_) => panic!("one macro token must fail before loading a teacher"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("residual 0"));
    assert!(error.to_string().contains("at least one context token"));
}

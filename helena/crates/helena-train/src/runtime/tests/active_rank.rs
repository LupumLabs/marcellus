use super::*;

#[test]
fn vae_active_rank_reloads_checkpoint_and_reports_subspace() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap();

    let report = analyze_trained_vae_active_rank(VaeActiveRankSpec {
        checkpoint_dir: dir.path(),
        recipe: &recipe(),
        data: &data,
        config: ActiveRankConfig::new(0.99).unwrap(),
    })
    .unwrap();

    assert_eq!(report.latent_dim(), 2);
    assert_eq!(report.observation_count(), 2);
    assert!(report.active_rank() <= report.latent_dim());
    assert_eq!(report.components().len(), report.latent_dim());
    assert_eq!(report.mean_kl().len(), report.latent_dim());
    let checkpoint = report.checkpoint().expect("checkpoint-backed report");
    assert_eq!(checkpoint.run_id(), "vae-run");
    assert_eq!(checkpoint.step(), 1);
    assert_eq!(checkpoint.recipe_hash(), recipe_display());
    assert!(
        serde_json::to_value(&report)
            .unwrap()
            .get("checkpoint")
            .is_some()
    );
}

#[test]
fn vae_active_rank_cpu_runtime_batches_analysis_windows() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap();
    let analysis_data = vec![data[0].clone(), data[0].clone()];

    let report = analyze_trained_vae_active_rank_with_runtime(
        VaeActiveRankSpec {
            checkpoint_dir: dir.path(),
            recipe: &recipe(),
            data: &analysis_data,
            config: ActiveRankConfig::new(0.99).unwrap(),
        },
        VaeActiveRankRuntime::new(VaeInferenceBackend::Cpu, NonZeroUsize::new(2).unwrap()),
    )
    .unwrap();

    assert_eq!(report.observation_count(), 4);
    assert_eq!(report.latent_dim(), 2);
    assert_eq!(report.checkpoint().unwrap().recipe_hash(), recipe_display());
}

#[test]
fn vae_active_rank_rejects_checkpoint_recipe_mismatch() {
    let dir = tempdir().unwrap();
    let config = vae_config();
    let data = vae_data();
    train_vae(vae_spec(&config, &data, checkpoints(dir.path()))).unwrap();

    let err = analyze_trained_vae_active_rank(VaeActiveRankSpec {
        checkpoint_dir: dir.path(),
        recipe: &other_recipe(),
        data: &data,
        config: ActiveRankConfig::default(),
    })
    .unwrap_err();

    assert!(matches!(err, Error::Checkpoint(_)), "got {err:?}");
}

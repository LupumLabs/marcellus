use super::fixture::{train_tiny_frame_conditioned_vae, train_tiny_vae};
use super::*;
use crate::commands::tests::vae_reconstruct::fixture::train_tiny_residual_split_vae;

#[test]
fn active_rank_writes_checkpoint_bound_artifact() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = train_tiny_vae(dir.path());
    let artifact = dir.path().join("reports/active-rank.json");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::ActiveRank(ActiveRankArgs {
                config: config.clone(),
                checkpoint: checkpoint.clone(),
                recipe_hash: recipe_hash.clone(),
                manifest: None,
                root: None,
                audio: vec![audio.clone()],
                out: artifact.clone(),
                energy_fraction: None,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                backend: ActiveRankBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let summary: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(summary["checkpoint"], checkpoint.display().to_string());
    assert_eq!(summary["recipe_hash"], recipe_hash);
    assert_eq!(summary["out"], artifact.display().to_string());
    assert_eq!(summary["sample_rate"], 8);
    assert_eq!(summary["channels"], 1);
    assert_eq!(summary["backend"], "cpu");
    assert_eq!(summary["batch_size"], 1);
    assert_eq!(summary["latent_dim"], 2);
    assert_eq!(summary["energy_fraction"], 0.99);
    assert_eq!(summary["audio_files"], 1);
    assert_eq!(summary["windows"], 1);
    assert_eq!(summary["observation_count"], 2);
    assert_eq!(summary["latent_layout"]["type"], "shared");
    let active_rank = summary["active_rank"].as_u64().unwrap() as f64;
    let latent_dim = summary["latent_dim"].as_u64().unwrap() as f64;
    assert_eq!(
        summary["active_rank_fraction"].as_f64().unwrap(),
        active_rank / latent_dim
    );
    assert!(
        summary["input_audio"][0]["sha256"]
            .as_str()
            .unwrap()
            .starts_with("sha256:")
    );
    let timings = summary["timings_seconds"].as_object().unwrap();
    for key in [
        "setup",
        "input",
        "runtime_load",
        "encode",
        "spectrum",
        "analysis",
        "artifact_write",
        "total",
    ] {
        let value = timings[key].as_f64().unwrap();
        assert!(value.is_finite() && value >= 0.0, "{key} = {value}");
    }
    assert!(timings["analysis"].as_f64().unwrap() >= timings["encode"].as_f64().unwrap());

    let artifact_json: serde_json::Value =
        serde_json::from_slice(&fs::read(&artifact).unwrap()).unwrap();
    assert_eq!(artifact_json["checkpoint"]["run_id"], "fixture");
    assert_eq!(artifact_json["checkpoint"]["step"], 1);
    assert_eq!(
        artifact_json["checkpoint"]["recipe_hash"],
        summary["recipe_hash"]
    );
    assert_eq!(artifact_json["observation_count"], 2);
    assert_eq!(artifact_json["latent_dim"], 2);
    assert!(artifact_json["components"].as_array().unwrap().len() == 2);
    assert_eq!(
        artifact_json["posterior_mean_variance"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(
        artifact_json["mean_posterior_variance"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(artifact_json["latent_layout"]["type"], "shared");

    let checkpoint_meta = helena_model::VaeCheckpointMeta::load_from_dir(&checkpoint).unwrap();
    crate::commands::active_rank_artifact::load_checkpoint_bound_active_rank(
        &artifact,
        &checkpoint_meta,
    )
    .unwrap();

    let partial_artifact = dir.path().join("reports/partial-active-rank.json");
    let mut partial_json = artifact_json;
    partial_json
        .as_object_mut()
        .unwrap()
        .remove("mean_posterior_variance");
    fs::write(
        &partial_artifact,
        serde_json::to_vec(&partial_json).unwrap(),
    )
    .unwrap();
    let error = crate::commands::active_rank_artifact::load_checkpoint_bound_active_rank(
        &partial_artifact,
        &checkpoint_meta,
    )
    .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("posterior diagnostics must include")
    );
}

#[test]
fn active_rank_preserves_checkpoint_residual_split_partitions() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = train_tiny_residual_split_vae(dir.path());
    let artifact = dir.path().join("reports/active-rank.json");

    run(
        Cli {
            command: Command::ActiveRank(ActiveRankArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: artifact.clone(),
                energy_fraction: None,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                backend: ActiveRankBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&fs::read(artifact).unwrap()).unwrap();
    let layout = &report["latent_layout"];
    assert_eq!(layout["type"], "residual_split");
    assert_eq!(layout["body"]["start_dim"], 0);
    assert_eq!(layout["body"]["latent_dim"], 2);
    assert_eq!(layout["residual"]["start_dim"], 2);
    assert_eq!(layout["residual"]["latent_dim"], 2);
    assert!(layout["body"]["signal_to_noise_ratio"].is_number());
    assert!(layout["residual"]["signal_to_noise_ratio"].is_number());
}

#[test]
fn active_rank_writes_frame_conditioned_checkpoint_artifact() {
    let dir = tempfile::tempdir().unwrap();
    let (config, checkpoint, recipe_hash, audio) = train_tiny_frame_conditioned_vae(dir.path());
    let artifact = dir.path().join("reports/active-rank.json");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::ActiveRank(ActiveRankArgs {
                config,
                checkpoint,
                recipe_hash,
                manifest: None,
                root: None,
                audio: vec![audio],
                out: artifact.clone(),
                energy_fraction: None,
                max_windows: Some(std::num::NonZeroUsize::new(1).unwrap()),
                backend: ActiveRankBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let summary: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(summary["latent_dim"], 2);
    assert_eq!(summary["observation_count"], 2);
    assert!(artifact.is_file());
}

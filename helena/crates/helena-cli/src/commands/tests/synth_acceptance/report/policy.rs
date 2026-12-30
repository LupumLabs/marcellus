use super::*;

#[test]
fn synth_acceptance_reports_configured_policy_thresholds() {
    let dir = tempfile::tempdir().unwrap();
    let (checkpoint, recipe_hash) = train_tiny_vae(dir.path());
    let active_rank = write_active_rank(dir.path(), &recipe_hash);
    let acceptance_config = write_acceptance_config_with_thresholds(
        dir.path(),
        &active_rank,
        "audio/a.wav",
        r#"
[thresholds]
min_active_rank = 2
min_active_rank_fraction = 0.75
max_active_rank_fraction = 0.75
min_top_active_kl_fraction = 1.0
"#,
    );

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::SynthAcceptance(SynthAcceptanceArgs {
                checkpoint,
                recipe_hash,
                acceptance_config,
                preview_out: None,
                backend: VaeDecodeBackend::Cpu,
                batch_size: std::num::NonZeroUsize::new(1).unwrap(),
            }),
        },
        &mut out,
    )
    .unwrap();

    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    let policy = &report["policy"];
    assert_eq!(policy["passed"], false);
    let checks = policy["checks"].as_array().unwrap();
    assert_eq!(checks.len(), 4);
    assert_eq!(checks[0]["name"], "active.active_rank");
    assert_eq!(checks[0]["comparator"], ">=");
    assert_eq!(checks[0]["metric"].as_f64().unwrap(), 1.0);
    assert_eq!(checks[0]["threshold"].as_f64().unwrap(), 2.0);
    assert_eq!(checks[0]["passed"], false);
    assert_eq!(checks[1]["name"], "active.active_rank_fraction");
    assert_eq!(checks[1]["comparator"], ">=");
    assert_eq!(checks[1]["metric"].as_f64().unwrap(), 0.5);
    assert_eq!(checks[1]["threshold"].as_f64().unwrap(), 0.75);
    assert_eq!(checks[1]["passed"], false);
    assert_eq!(checks[2]["name"], "active.active_rank_fraction");
    assert_eq!(checks[2]["comparator"], "<=");
    assert_eq!(checks[2]["metric"].as_f64().unwrap(), 0.5);
    assert_eq!(checks[2]["threshold"].as_f64().unwrap(), 0.75);
    assert_eq!(checks[2]["passed"], true);
    assert_eq!(checks[3]["name"], "active.top_active_kl_fraction");
    assert_eq!(checks[3]["comparator"], ">=");
    assert_eq!(checks[3]["metric"].as_f64().unwrap(), 1.0);
    assert_eq!(checks[3]["threshold"].as_f64().unwrap(), 1.0);
    assert_eq!(checks[3]["passed"], true);
}

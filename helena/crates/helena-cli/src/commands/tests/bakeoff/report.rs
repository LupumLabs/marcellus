use super::*;

#[test]
fn bakeoff_reports_both_decision_curves() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let report = run_bakeoff_cmd(bakeoff_args(&config, checkpoint));
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["items"], 2);
    assert_eq!(report["per_snr_targets"], 3);

    let per_snr = &report["per_snr"];
    assert_eq!(per_snr["snr_seed"], 0);
    let gammas = per_snr["gammas"].as_array().unwrap();
    assert_eq!(gammas.len(), 16);
    assert_eq!(gammas[0].as_f64().unwrap(), 0.0);
    assert_eq!(gammas.last().unwrap().as_f64().unwrap(), 1.0);
    assert_eq!(per_snr["observation_count"], 48);
    let bins = per_snr["bins"].as_array().unwrap();
    assert_eq!(bins.len(), 8);
    for (i, bin) in bins.iter().enumerate() {
        let (lo, hi) = (bin["lo"].as_f64().unwrap(), bin["hi"].as_f64().unwrap());
        assert!((lo - i as f64 / 8.0).abs() < 1e-6, "bin {i} lo {lo}");
        assert!(hi > lo);
        if bin["count"].as_u64().unwrap() > 0 {
            let mean = bin["mean_loss"].as_f64().unwrap();
            assert!(mean >= 0.0);
            let ci = &bin["ci"];
            assert!(
                (ci["point"].as_f64().unwrap() - mean).abs() < 1e-9,
                "bin {i}"
            );
            assert!(ci["lo"].as_f64().unwrap() <= ci["hi"].as_f64().unwrap());
        } else {
            assert!(
                bin["ci"].is_null(),
                "empty bin {i} should carry no interval"
            );
        }
    }

    let bootstrap = &report["bootstrap"];
    assert_eq!(bootstrap["resamples"], 1000);
    assert_eq!(bootstrap["confidence"].as_f64().unwrap(), 0.95);
    assert_eq!(bootstrap["seed"], 0);

    let few = &report["few_step"];
    assert_eq!(few["reference_steps"], 64);
    assert_eq!(few["seeds"], serde_json::json!([0, 1, 2, 3]));
    let gaps = few["gaps"].as_array().unwrap();
    let budgets: Vec<u64> = gaps.iter().map(|g| g["steps"].as_u64().unwrap()).collect();
    assert_eq!(budgets, vec![4, 8, 16]);
    for g in gaps {
        let gap = g["gap"].as_f64().unwrap();
        assert!(gap >= 0.0);
        let ci = &g["ci"];
        assert!((ci["point"].as_f64().unwrap() - gap).abs() < 1e-6);
        assert!(ci["lo"].as_f64().unwrap() <= ci["hi"].as_f64().unwrap());
    }
}

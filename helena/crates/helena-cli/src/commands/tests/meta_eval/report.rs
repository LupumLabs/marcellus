use super::*;

#[test]
fn meta_eval_reports_rank_agreement_and_soft_pairwise_accuracy() {
    let dir = tempfile::tempdir().unwrap();
    let judgments = fixtures::write_meta_eval_judgments(dir.path());
    let scores = fixtures::write_metric_scores(dir.path());

    let report = run_meta_eval_cmd(meta_eval_args(judgments, scores));

    assert_eq!(report["metric"], "listening_distance");
    assert_eq!(report["higher_is_better"], false);
    assert_eq!(
        report["systems"],
        serde_json::json!(["alpha", "beta", "gamma"])
    );
    assert_eq!(report["items"], 4);
    assert_eq!(report["raters"], 2);
    assert_eq!(report["judgment_count"], 24);
    assert_eq!(report["score_count"], 12);

    let rank = &report["rank_agreement"];
    assert_eq!(rank["units"], 12);
    assert!(rank["kendall_tau"]["point"].as_f64().unwrap() > 0.9);
    assert!(rank["spearman_rho"]["point"].as_f64().unwrap() > 0.9);
    assert!(
        rank["kendall_tau"]["lo"].as_f64().unwrap() <= rank["kendall_tau"]["hi"].as_f64().unwrap()
    );

    let spa = &report["soft_pairwise_accuracy"];
    assert_eq!(spa["pairs"], 3);
    assert_eq!(spa["units"], 12);
    assert!(spa["score"]["point"].as_f64().unwrap() > 0.8);
    assert!(spa["score"]["lo"].as_f64().unwrap() <= spa["score"]["hi"].as_f64().unwrap());

    assert_eq!(report["permutation"]["resamples"], 128);
    assert_eq!(report["permutation"]["seed"], 7);
    assert_eq!(report["bootstrap"]["resamples"], 16);
    assert_eq!(report["bootstrap"]["confidence"].as_f64().unwrap(), 0.80);
    assert_eq!(report["bootstrap"]["seed"], 3);
}

use super::*;

#[test]
fn meta_eval_rejects_scores_for_unjudged_items() {
    let dir = tempfile::tempdir().unwrap();
    let judgments = fixtures::write_meta_eval_judgments(dir.path());
    let scores = dir.path().join("scores.toml");
    fs::write(
        &scores,
        r#"
[[scores]]
item = "clip-z"
system = "alpha"
value = 1.0
"#,
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::MetaEval(meta_eval_args(judgments, scores)),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn meta_eval_rejects_an_out_of_range_confidence() {
    let dir = tempfile::tempdir().unwrap();
    let judgments = fixtures::write_meta_eval_judgments(dir.path());
    let scores = fixtures::write_metric_scores(dir.path());
    let mut args = meta_eval_args(judgments, scores);
    args.confidence = Some(1.0);

    let err = run(
        Cli {
            command: Command::MetaEval(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

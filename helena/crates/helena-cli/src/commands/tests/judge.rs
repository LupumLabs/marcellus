use super::*;

fn write_judgments(dir: &Path) -> PathBuf {
    let path = dir.join("judgments.toml");
    fs::write(
        &path,
        r#"
systems = ["alpha", "beta", "gamma"]

[[judgments]]
item = "clip-a"
rater = "r1"
a = "alpha"
b = "beta"
outcome = "a_wins"

[[judgments]]
item = "clip-a"
rater = "r2"
a = "alpha"
b = "beta"
outcome = "tie"

[[judgments]]
item = "clip-b"
rater = "r1"
a = "beta"
b = "gamma"
outcome = "a_wins"

[[judgments]]
item = "clip-b"
rater = "r2"
a = "beta"
b = "gamma"
outcome = "tie"

[[judgments]]
item = "clip-c"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "a_wins"

[[judgments]]
item = "clip-c"
rater = "r2"
a = "alpha"
b = "gamma"
outcome = "tie"
"#,
    )
    .unwrap();
    path
}

fn run_judge_cmd(judgments: PathBuf) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Judge(JudgeArgs { judgments }),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

#[test]
fn judge_reports_ranking_and_reliability() {
    let dir = tempfile::tempdir().unwrap();
    let report = run_judge_cmd(write_judgments(dir.path()));

    assert_eq!(
        report["systems"],
        serde_json::json!(["alpha", "beta", "gamma"])
    );
    assert_eq!(report["items"], 3);
    assert_eq!(report["raters"], 2);
    assert_eq!(report["judgment_count"], 6);
    assert_eq!(
        report["bradley_terry"]["ranking"],
        serde_json::json!(["alpha", "beta", "gamma"])
    );

    let strengths = report["bradley_terry"]["strengths"].as_array().unwrap();
    assert_eq!(strengths.len(), 3);
    assert_eq!(strengths[0]["system"], "alpha");
    assert_eq!(strengths[0]["rank"], 1);
    let sum = strengths
        .iter()
        .map(|s| s["strength"].as_f64().unwrap())
        .sum::<f64>();
    assert!((sum - 1.0).abs() < 1e-9);

    let reliability = &report["reliability"];
    assert_eq!(reliability["units"], 3);
    assert_eq!(reliability["ratings"], 6);
    assert!(
        reliability["krippendorff_alpha"]
            .as_f64()
            .unwrap()
            .is_finite()
    );
}

#[test]
fn judge_rejects_unknown_system_name() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("judgments.toml");
    fs::write(
        &path,
        r#"
systems = ["alpha", "beta"]

[[judgments]]
item = "clip-a"
rater = "r1"
a = "alpha"
b = "gamma"
outcome = "a_wins"
"#,
    )
    .unwrap();

    let err = run(
        Cli {
            command: Command::Judge(JudgeArgs { judgments: path }),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

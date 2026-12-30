use super::*;

#[test]
fn evaluate_rejects_a_missing_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");

    let err = run(
        Cli {
            command: Command::Evaluate(evaluate_args(&config, dir.path().join("absent"))),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(
        matches!(err, helena::Error::Io(_) | helena::Error::Checkpoint(_)),
        "got {err:?}"
    );
}

use super::*;

#[test]
fn ingest_profiles_and_encodes_sources() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");

    let mut out = Vec::new();
    run(
        Cli {
            command: Command::Ingest(IngestArgs {
                config,
                manifest: None,
                root: None,
            }),
        },
        &mut out,
    )
    .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(report["manifest"]["items"], 2);
    assert_eq!(report["encoder"], "vector");
    assert_eq!(report["codec"]["kind"], "pcm");
    assert_eq!(
        report["conditioning"]["z_global"],
        serde_json::json!([2, 2])
    );
    assert_eq!(
        report["profile"]["shapes"]["uniform_shape"],
        serde_json::json!([2])
    );
}

#[test]
fn ingest_rejects_config_manifest_source_type_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "time_series", "temporal", 2);
    write_manifest(dir.path(), "tabular");

    assert!(
        run(
            Cli {
                command: Command::Ingest(IngestArgs {
                    config,
                    manifest: None,
                    root: None,
                }),
            },
            &mut Vec::new(),
        )
        .is_err()
    );
}

use super::*;

#[test]
fn init_creates_project_without_overwrite() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("demo");
    let mut out = Vec::new();
    run(
        Cli {
            command: Command::Init(InitArgs {
                path: project.clone(),
            }),
        },
        &mut out,
    )
    .unwrap();
    assert!(project.join("config.toml").is_file());
    assert!(project.join("data/manifest.json").is_file());
    assert!(
        run(
            Cli {
                command: Command::Init(InitArgs { path: project }),
            },
            &mut Vec::new(),
        )
        .is_err(),
        "init must not overwrite an existing starter config"
    );
}

#[test]
fn init_checks_manifest_before_writing_config() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("demo");
    fs::create_dir_all(project.join("data")).unwrap();
    fs::write(project.join("data/manifest.json"), "{}").unwrap();

    assert!(
        run(
            Cli {
                command: Command::Init(InitArgs {
                    path: project.clone(),
                }),
            },
            &mut Vec::new(),
        )
        .is_err()
    );
    assert!(
        !project.join("config.toml").exists(),
        "init must not leave a new config after discovering a manifest collision"
    );
}

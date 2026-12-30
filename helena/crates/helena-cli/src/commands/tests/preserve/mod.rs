use super::*;

mod determinism;
mod fixtures;
mod report;
mod validation;

fn preserve_args(config: &Path, checkpoint: PathBuf) -> PreserveArgs {
    PreserveArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        checkpoint,
        control_dim: 0,
        neighbors: Some(NonZeroUsize::new(1).unwrap()),
        steps: None,
        seed: 0,
        duration: None,
    }
}

fn run_preserve(args: PreserveArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Preserve(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

fn expect_err(args: PreserveArgs) -> helena::Error {
    run(
        Cli {
            command: Command::Preserve(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

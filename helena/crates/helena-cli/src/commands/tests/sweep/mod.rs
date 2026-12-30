use super::*;

mod determinism;
mod report;
mod validation;

fn sweep_args(config: &Path, checkpoint: PathBuf) -> SweepArgs {
    SweepArgs {
        config: config.to_path_buf(),
        checkpoint,
        control_dim: 0,
        low: -1.0,
        high: 1.0,
        sweep_steps: NonZeroUsize::new(3).unwrap(),
        steps: None,
        seed_count: None,
        base_seed: 0,
        duration: None,
    }
}

fn run_sweep(args: SweepArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Sweep(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

fn run_sweep_err(args: SweepArgs) -> helena::Error {
    run(
        Cli {
            command: Command::Sweep(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

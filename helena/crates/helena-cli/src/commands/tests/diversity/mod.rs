use super::*;

mod bootstrap;
mod determinism;
mod report;
mod validation;

fn diversity_args(config: &Path, checkpoint: PathBuf) -> DiversityArgs {
    DiversityArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        checkpoint,
        steps: None,
        seed_count: None,
        base_seed: 0,
        duration: None,
        bootstrap_resamples: None,
        confidence: None,
        bootstrap_seed: 0,
    }
}

fn run_diversity(args: DiversityArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Diversity(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

fn expect_diversity_err(args: DiversityArgs) -> helena::Error {
    run(
        Cli {
            command: Command::Diversity(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

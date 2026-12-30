use super::*;

mod determinism;
mod report;
mod validation;

fn bakeoff_args(config: &Path, checkpoint: PathBuf) -> BakeoffArgs {
    BakeoffArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        checkpoint,
        bins: None,
        gamma_steps: None,
        snr_seed: 0,
        seed_count: None,
        base_seed: 0,
        steps: Vec::new(),
        reference_steps: None,
        duration: None,
        bootstrap_resamples: None,
        confidence: None,
        bootstrap_seed: 0,
    }
}

fn run_bakeoff_cmd(args: BakeoffArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Bakeoff(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

fn expect_bakeoff_err(args: BakeoffArgs) -> helena::Error {
    run(
        Cli {
            command: Command::Bakeoff(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

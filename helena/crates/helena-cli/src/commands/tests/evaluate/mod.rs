use super::*;

mod quality;
mod reload;
mod spectral;
mod validation;

fn evaluate_args(config: &Path, checkpoint: PathBuf) -> EvaluateArgs {
    EvaluateArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        checkpoint,
        steps: None,
        seed: Some(0),
        duration: None,
        noise_window: None,
        bootstrap_resamples: None,
        confidence: None,
        bootstrap_seed: 0,
    }
}

fn run_evaluate(config: &Path, checkpoint: PathBuf) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::Evaluate(evaluate_args(config, checkpoint)),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

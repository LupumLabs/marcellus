use super::*;

mod fixtures;
mod outputs;
mod validation;

fn eval_baselines_args(config: &Path, out: PathBuf) -> EvalBaselinesArgs {
    EvalBaselinesArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        out,
        system: Vec::new(),
        random_seed: 0,
    }
}

fn run_eval_baselines(args: EvalBaselinesArgs) -> serde_json::Value {
    let mut stdout = Vec::new();
    run(
        Cli {
            command: Command::EvalBaselines(args),
        },
        &mut stdout,
    )
    .unwrap();
    serde_json::from_slice(&stdout).unwrap()
}

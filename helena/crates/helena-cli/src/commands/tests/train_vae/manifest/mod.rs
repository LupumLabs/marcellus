use super::*;

mod max_windows;
mod report;
mod validation;

fn train_vae_manifest_args(config: PathBuf, vae_config: PathBuf, out: PathBuf) -> TrainVaeArgs {
    TrainVaeArgs {
        config,
        vae_config,
        manifest: None,
        root: None,
        audio: Vec::new(),
        out,
        checkpoint_every: None,
        backend: TrainVaeBackend::Cpu,
        max_windows: None,
        timing_warmup_steps: None,
        resume_from: None,
        resume_recipe_hash: None,
    }
}

fn run_train_vae_manifest(args: TrainVaeArgs) -> serde_json::Value {
    let mut out = Vec::new();
    run(
        Cli {
            command: Command::TrainVae(args),
        },
        &mut out,
    )
    .unwrap();
    serde_json::from_slice(&out).unwrap()
}

fn expect_train_vae_manifest_err(args: TrainVaeArgs) -> helena::Error {
    run(
        Cli {
            command: Command::TrainVae(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

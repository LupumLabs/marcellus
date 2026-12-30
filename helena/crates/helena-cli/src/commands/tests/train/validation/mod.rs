use super::*;

mod config;
mod targets;

fn train_args(config: PathBuf, latents: PathBuf, out: PathBuf) -> TrainArgs {
    TrainArgs {
        config,
        manifest: None,
        root: None,
        latents,
        normalization: None,
        out,
        checkpoint_every: None,
    }
}

fn expect_train_err(args: TrainArgs) -> helena::Error {
    run(
        Cli {
            command: Command::Train(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

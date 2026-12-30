use super::*;

mod decoder;
mod normalization;
mod sample_rate;
mod unknown_fields;

fn train_vae_pre_audio_error(dir: &Path, config: PathBuf, vae_config: PathBuf) -> helena::Error {
    run(
        Cli {
            command: Command::TrainVae(TrainVaeArgs {
                config,
                vae_config,
                manifest: None,
                root: None,
                audio: vec![dir.join("missing.wav")],
                out: dir.join("vae-ckpt"),
                checkpoint_every: None,
                backend: TrainVaeBackend::Cpu,
                max_windows: None,
                timing_warmup_steps: None,
                resume_from: None,
                resume_recipe_hash: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap_err()
}

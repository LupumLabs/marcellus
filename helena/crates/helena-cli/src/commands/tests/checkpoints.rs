use super::*;

pub(super) fn encode(dir: &Path, config: &Path) -> PathBuf {
    let out = dir.join("latents");
    run(
        Cli {
            command: Command::EncodeAudio(EncodeAudioArgs {
                config: config.to_path_buf(),
                manifest: None,
                root: None,
                out: out.clone(),
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();
    out
}

pub(super) fn train_mlp(dir: &Path, config: &Path) -> PathBuf {
    let latents = encode(dir, config);
    let out = dir.join("ckpt");
    run(
        Cli {
            command: Command::Train(TrainArgs {
                config: config.to_path_buf(),
                manifest: None,
                root: None,
                latents,
                normalization: None,
                out: out.clone(),
                checkpoint_every: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();
    out
}

pub(super) fn train_diffusion(dir: &Path, config: &Path) -> PathBuf {
    let latents = encode(dir, config);
    let normalization = dir.join("norm.json");
    run(
        Cli {
            command: Command::FitStats(FitStatsArgs {
                latents: latents.clone(),
                out: normalization.clone(),
                eps: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();
    let out = dir.join("ckpt");
    run(
        Cli {
            command: Command::Train(TrainArgs {
                config: config.to_path_buf(),
                manifest: None,
                root: None,
                latents,
                normalization: Some(normalization),
                out: out.clone(),
                checkpoint_every: None,
            }),
        },
        &mut Vec::new(),
    )
    .unwrap();
    out
}

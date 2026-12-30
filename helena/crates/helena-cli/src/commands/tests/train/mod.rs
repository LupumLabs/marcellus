use super::*;

mod diffusion;
mod mlp;
mod validation;

fn encode(dir: &Path, config: &Path) -> PathBuf {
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

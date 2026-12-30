use super::*;

mod guidance;
mod outputs;
mod reload;
mod validation;

fn generate_args(config: &Path, checkpoint: PathBuf, out: PathBuf) -> GenerateArgs {
    GenerateArgs {
        config: config.to_path_buf(),
        manifest: None,
        root: None,
        checkpoint,
        out,
        steps: None,
        seed: Some(0),
        duration: None,
        temperature: None,
        guidance_scale: None,
        guidance_schedule: None,
    }
}

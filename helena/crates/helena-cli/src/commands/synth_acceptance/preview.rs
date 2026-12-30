use std::fs;
use std::num::NonZeroUsize;
use std::path::Path;

use helena::{Clocked, Continuous, Error, Latent, Result};
use helena_infer::{
    BatchedAudioCodec, GeneratedDecodeConditioning, LatentControlSurface, RuntimeProbe, write_wav,
};

use crate::commands::shared::path_string;

pub(super) fn export_runtime_previews(
    preview_out: Option<&Path>,
    codec: &(impl BatchedAudioCodec + Clocked),
    surface: &LatentControlSurface,
    runtime: &RuntimeProbe,
    generated_conditioning: GeneratedDecodeConditioning,
    batch_size: NonZeroUsize,
) -> Result<Vec<String>> {
    let Some(dir) = preview_out else {
        return Ok(Vec::new());
    };
    fs::create_dir_all(dir)?;
    let mut wavs = Vec::with_capacity(runtime.paths().len());
    let mut latents = Vec::with_capacity(runtime.paths().len());
    for path in runtime.paths() {
        // Bind the projected `FrameSeq` to the codec's latent clock.
        let seq = surface.project_path(path.tensor())?;
        latents.push(Latent::<Continuous>::new(seq, codec.time_base()));
    }
    let mut start = 0;
    while start < latents.len() {
        let shape = continuous_latent_shape(&latents[start]);
        let mut end = start + 1;
        while end < latents.len()
            && end - start < batch_size.get()
            && continuous_latent_shape(&latents[end]) == shape
        {
            end += 1;
        }
        let waveforms =
            codec.decode_generated_batch(&latents[start..end], generated_conditioning)?;
        if waveforms.len() != end - start {
            return Err(Error::validation(format!(
                "batched VAE preview decode returned {} waveform(s), expected {}",
                waveforms.len(),
                end - start
            )));
        }
        for (offset, waveform) in waveforms.into_iter().enumerate() {
            let index = start + offset;
            let wav = dir.join(format!("runtime-{index:06}.wav"));
            write_wav(&waveform, &wav)?;
        }
        start = end;
    }
    for index in 0..runtime.paths().len() {
        let wav = dir.join(format!("runtime-{index:06}.wav"));
        wavs.push(path_string(&wav));
    }
    Ok(wavs)
}

fn continuous_latent_shape(latent: &Latent<Continuous>) -> (usize, usize) {
    let seq = latent.repr();
    (seq.frames(), seq.dim())
}

use helena::{Error, Result};

pub(super) fn preview_latent_frames(
    duration_seconds: f64,
    sample_rate: u32,
    audio_frames_per_latent: usize,
    max_latent_frames: usize,
) -> Result<usize> {
    if !duration_seconds.is_finite() || duration_seconds <= 0.0 {
        return Err(Error::validation(format!(
            "preview duration_seconds must be finite and positive, got {duration_seconds}"
        )));
    }
    let latent_frames = duration_seconds * f64::from(sample_rate) / audio_frames_per_latent as f64;
    if !latent_frames.is_finite() || latent_frames > usize::MAX as f64 {
        return Err(Error::validation(format!(
            "preview duration_seconds {duration_seconds} overflows a latent-frame count"
        )));
    }
    let latent_frames = latent_frames.ceil() as usize;
    if latent_frames == 0 {
        return Err(Error::validation(
            "preview duration_seconds yields fewer than one latent frame",
        ));
    }
    if latent_frames > max_latent_frames {
        return Err(Error::validation(format!(
            "preview path expands to {latent_frames} latent frame(s), limit is {max_latent_frames}"
        )));
    }
    Ok(latent_frames)
}

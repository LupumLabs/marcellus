use helena::{Error, Result, Tensor};

use super::path::PreviewPathPlan;

pub(super) fn build_preview_controls(
    path: PreviewPathPlan,
    amplitude: f32,
    latent_frames: usize,
    control_dim: usize,
) -> Result<Tensor> {
    if !amplitude.is_finite() || amplitude < 0.0 {
        return Err(Error::validation(format!(
            "preview amplitude must be finite and non-negative, got {amplitude}"
        )));
    }
    let len = latent_frames
        .checked_mul(control_dim)
        .ok_or_else(|| Error::validation("preview control path shape overflows usize"))?;
    let mut data = vec![0.0; len];
    match path {
        PreviewPathPlan::Center => {}
        PreviewPathPlan::SweepAxis { axis } => {
            for frame in 0..latent_frames {
                data[frame * control_dim + axis] = sweep_value(frame, latent_frames, amplitude);
            }
        }
        PreviewPathPlan::LoopAxis { axis } => {
            for frame in 0..latent_frames {
                data[frame * control_dim + axis] = loop_value(frame, latent_frames, amplitude);
            }
        }
    }
    Tensor::new([latent_frames, control_dim], data)
}

fn sweep_value(frame: usize, frames: usize, amplitude: f32) -> f32 {
    if frames == 1 {
        return -amplitude;
    }
    let phase = frame as f32 / (frames - 1) as f32;
    -amplitude + 2.0 * amplitude * phase
}

fn loop_value(frame: usize, frames: usize, amplitude: f32) -> f32 {
    if frames == 1 {
        return -amplitude;
    }
    let phase = frame as f32 / (frames - 1) as f32;
    if phase <= 0.5 {
        -amplitude + 4.0 * amplitude * phase
    } else {
        amplitude - 4.0 * amplitude * (phase - 0.5)
    }
}

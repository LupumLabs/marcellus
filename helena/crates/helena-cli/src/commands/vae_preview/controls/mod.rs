use helena::{Result, Tensor};
use helena_infer::LatentControlSurface;

use crate::commands::VaePreviewPath;

mod frames;
mod path;
mod trajectory;

#[cfg(test)]
mod tests;

use frames::preview_latent_frames;
use path::PreviewPathPlan;
use trajectory::build_preview_controls;

pub(super) struct PreviewControlRequest {
    pub(super) path: VaePreviewPath,
    pub(super) axis: Option<usize>,
    pub(super) amplitude: f32,
    pub(super) duration_seconds: f64,
    pub(super) sample_rate: u32,
    pub(super) audio_frames_per_latent: usize,
    pub(super) max_latent_frames: usize,
}

pub(super) struct PreviewControlPlan {
    path: PreviewPathPlan,
    latent_frames: usize,
    controls: Tensor,
}

impl PreviewControlPlan {
    pub(super) fn new(
        request: PreviewControlRequest,
        surface: &LatentControlSurface,
    ) -> Result<Self> {
        let latent_frames = preview_latent_frames(
            request.duration_seconds,
            request.sample_rate,
            request.audio_frames_per_latent,
            request.max_latent_frames,
        )?;
        let path = PreviewPathPlan::resolve(request.path, request.axis, surface)?;
        let controls = build_preview_controls(
            path,
            request.amplitude,
            latent_frames,
            surface.control_dim(),
        )?;
        Ok(Self {
            path,
            latent_frames,
            controls,
        })
    }

    pub(super) fn controls(&self) -> &Tensor {
        &self.controls
    }

    pub(super) fn axis(&self) -> Option<usize> {
        self.path.axis()
    }

    pub(super) fn latent_frames(&self) -> usize {
        self.latent_frames
    }

    pub(super) fn filename(&self) -> String {
        self.path.filename()
    }

    pub(super) fn path_label(&self) -> &'static str {
        self.path.label()
    }
}

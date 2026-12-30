use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct SynthAcceptanceInputReport {
    pub encoder_stride: usize,
    pub generated_conditioning: GeneratedDecodeConditioningReport,
    pub ood_kl_window_frames: usize,
    pub ood_kl_max_windows_per_file: usize,
    pub sweep_count: usize,
    pub sensitivity_points: usize,
    pub runtime_paths: usize,
    pub runtime_hold_latent_frames: usize,
    pub runtime_path_latent_frames: Vec<usize>,
    pub in_domain_audio: Vec<AudioFileReport>,
    pub probe_audio: Vec<AudioFileReport>,
}

#[derive(Clone, Copy, Debug, Serialize)]
#[serde(tag = "type", rename_all = "snake_case")]
pub(crate) enum GeneratedDecodeConditioningReport {
    LatentOnly,
    FrameEnergyConstant { channels: usize, value: f32 },
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct AudioFileReport {
    pub path: String,
    pub sha256: String,
    pub sample_rate: u32,
    pub channels: u16,
    /// Decoded frames before acceptance-boundary normalization.
    pub frames: usize,
    /// Frames available after stride alignment.
    pub analysis_frames: usize,
    /// Trailing frames dropped to preserve exact VAE decode length.
    pub dropped_trailing_frames: usize,
    /// Number of OOD-KL windows emitted from this file.
    pub ood_kl_windows: usize,
    /// Frames sampled by the emitted OOD-KL windows.
    pub sampled_frames: usize,
    /// Stride-aligned frames not sampled because of windowing or the per-file cap.
    pub unsampled_analysis_frames: usize,
}

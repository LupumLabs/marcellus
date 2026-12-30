use std::num::NonZeroU64;

use helena::{Pcm, SampleRate};

use crate::metrics::RunMetrics;
use crate::vae::WaveformBatch;
use crate::waveform::{
    WaveformAutoDecoderFrameContext, WaveformAutoDecoderTrainerConfig, WaveformMlpFrameContext,
    WaveformMlpSampling, WaveformMlpTrainerConfig,
};

use super::super::WaveformTrainingBackend;

/// A direct coordinate-MLP overfit run over one waveform target.
pub struct WaveformMlpOverfitSpec<'a> {
    /// Single concatenated waveform target. One batch is a deliberate invariant:
    /// the model's time coordinate spans this whole target exactly once.
    pub target: &'a WaveformBatch,
    /// Output sample rate for the rendered reconstruction.
    pub sample_rate: SampleRate,
    /// Model and optimizer settings.
    pub trainer: WaveformMlpTrainerConfig,
    /// Full-target or bounded sampled-coordinate training policy.
    pub sampling: WaveformMlpSampling,
    /// Optional per-frame local/global coordinate context.
    pub frame_context: Option<&'a WaveformMlpFrameContext>,
    /// Extra targets rendered after training without optimizer updates.
    pub evaluations: &'a [WaveformMlpEvaluationSpec<'a>],
    /// Total optimization steps (nonzero at the type level).
    pub max_steps: NonZeroU64,
    /// Record a loss sample every `log_every` steps (nonzero at the type level).
    pub log_every: NonZeroU64,
    /// Seed for backend weight initialization.
    pub seed: u64,
    /// Concrete training backend.
    pub backend: WaveformTrainingBackend,
    /// Run identifier recorded in metrics.
    pub run_id: String,
}

/// A post-training render target for direct waveform overfit probes.
#[derive(Clone, Copy, Debug)]
pub struct WaveformMlpEvaluationSpec<'a> {
    /// Concatenated target used only for layout and external metric comparison.
    pub target: &'a WaveformBatch,
    /// Coordinate context for the rendered target.
    pub frame_context: Option<&'a WaveformMlpFrameContext>,
}

/// Result of a direct waveform overfit run.
pub struct WaveformMlpOverfit {
    /// Training metrics from the shared loop.
    pub metrics: RunMetrics,
    /// Reconstruction rendered by the final in-memory model.
    pub reconstruction: Pcm,
    /// Extra reconstructions rendered by the final in-memory model.
    pub evaluations: Vec<Pcm>,
}

/// A direct waveform auto-decoder run over one waveform target.
pub struct WaveformAutoDecoderOverfitSpec<'a> {
    /// Single concatenated waveform target.
    pub target: &'a WaveformBatch,
    /// Output sample rate for the rendered reconstruction.
    pub sample_rate: SampleRate,
    /// Model, latent-table, and optimizer settings.
    pub trainer: WaveformAutoDecoderTrainerConfig,
    /// Full-target or bounded sampled-coordinate training policy.
    pub sampling: WaveformMlpSampling,
    /// Per-frame local/global coordinates plus train-latent row indices.
    pub frame_context: &'a WaveformAutoDecoderFrameContext,
    /// Extra targets rendered after fitting fresh latents against the frozen decoder.
    pub evaluations: &'a [WaveformAutoDecoderEvaluationSpec<'a>],
    /// Optimization steps for each held-out latent-only fit.
    pub latent_fit_steps: NonZeroU64,
    /// Optional train-window latent-only refit audit against the frozen decoder.
    pub train_latent_fit_steps: Option<NonZeroU64>,
    /// Record a loss sample every `log_every` steps (nonzero at the type level).
    pub log_every: NonZeroU64,
    /// Total joint decoder+latent optimization steps.
    pub max_steps: NonZeroU64,
    /// Seed for backend weight initialization and latent-table initialization.
    pub seed: u64,
    /// Concrete training backend.
    pub backend: WaveformTrainingBackend,
    /// Run identifier recorded in metrics.
    pub run_id: String,
}

/// A post-training latent-fit target for direct waveform auto-decoder probes.
#[derive(Clone, Copy, Debug)]
pub struct WaveformAutoDecoderEvaluationSpec<'a> {
    /// Concatenated target used for latent fitting and external metric comparison.
    pub target: &'a WaveformBatch,
    /// Coordinate context plus held-out latent row indices for the rendered target.
    pub frame_context: &'a WaveformAutoDecoderFrameContext,
}

/// Result of a direct waveform auto-decoder run.
pub struct WaveformAutoDecoderOverfit {
    /// Joint decoder+latent training metrics from the shared loop.
    pub metrics: RunMetrics,
    /// Reconstruction rendered by the final in-memory decoder and train latents.
    pub reconstruction: Pcm,
    /// Held-out reconstructions rendered after fitting fresh latents.
    pub evaluations: Vec<Pcm>,
    /// Metrics from each held-out latent-only fit.
    pub evaluation_fit_metrics: Vec<RunMetrics>,
    /// Post-training probes that test whether the learned latent input is usable.
    pub latent_audits: WaveformAutoDecoderLatentAudits,
}

/// Cheap and optional probes over the trained auto-decoder.
pub struct WaveformAutoDecoderLatentAudits {
    /// Train reconstruction rendered with every latent vector replaced by zero.
    pub zero_latents: Pcm,
    /// Train reconstruction rendered with each window using the next window's latent row.
    pub permuted_latents: Option<Pcm>,
    /// Train reconstruction after fitting fresh latent rows through the frozen decoder.
    pub train_latent_fit: Option<WaveformAutoDecoderLatentFitAudit>,
}

/// Result of fitting fresh train-window latents through a frozen decoder.
pub struct WaveformAutoDecoderLatentFitAudit {
    /// Metrics from the latent-only fit.
    pub metrics: RunMetrics,
    /// Reconstruction rendered with the fitted fresh latents.
    pub reconstruction: Pcm,
}

use helena::{Conditioning, Continuous, Latent};
use serde::{Deserialize, Serialize};

use crate::metrics::RunMetrics;

/// One paired training example: the conditional-generator batch (conditioning -> target).
///
/// The target is a [`Latent<Continuous>`]: the kind is a *type parameter*, not the
/// old runtime `AudioLatent` enum, so a token target is not merely rejected; it is
/// unrepresentable, and the "non-continuous target" runtime check the diffusion
/// trainer once carried is gone with the enum that hosted it.
#[derive(Clone, Debug)]
pub struct TrainBatch {
    pub conditioning: Conditioning,
    pub target: Latent<Continuous>,
}

/// Stable source coordinates for a windowed training example.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct TrainingBatchSource {
    pub item_index: usize,
    pub window_index: usize,
    pub start_frame: usize,
}

impl TrainingBatchSource {
    /// Coordinates of a waveform window within a manifest item at the training sample rate.
    pub const fn waveform_window(
        item_index: usize,
        window_index: usize,
        start_frame: usize,
    ) -> Self {
        Self {
            item_index,
            window_index,
            start_frame,
        }
    }
}

/// How a batch type contributes to a run's pooled input/output latent statistics.
///
/// The generic training loop pools these once over the whole dataset before stepping,
/// as best-effort observability (FR-051). It lives on the batch rather than the loop so
/// each objective's batch decides what it can summarize: the conditional-generator
/// [`TrainBatch`] pools its conditioning and target latents, while a self-supervised
/// batch with no such latents pools nothing (an empty default).
pub trait PoolMetrics {
    /// Pool per-run statistics from `data` into `metrics`. Best-effort: an
    /// implementation reports what it can and must not fail the run over observability.
    ///
    /// Defaults to pooling nothing, the right behavior for a batch with no
    /// conditioning/target latents to summarize (a self-supervised waveform batch is a
    /// blank `impl PoolMetrics`); the conditional-generator [`TrainBatch`] overrides it.
    fn pool(data: &[Self], metrics: &mut RunMetrics)
    where
        Self: Sized,
    {
        let _ = (data, metrics);
    }

    /// Optional stable identity for a training example.
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        None
    }
}

impl PoolMetrics for TrainBatch {
    fn pool(data: &[Self], metrics: &mut RunMetrics) {
        metrics.set_input_latents_pooled(data.iter().map(|b| &b.conditioning));
        // Targets are continuous by type now, so the pool cannot mix kinds; it is still
        // best-effort (a degenerate summary must never fail the run over observability).
        if let Err(error) = metrics.set_output_latents_pooled(data.iter().map(|b| &b.target)) {
            tracing::warn!(%error, "skipping output-latent statistics for this run");
        }
    }
}

//! Post-hoc active-subspace analysis for the causal VAE (`SYNTH-7`).
//!
//! The VAE trains a deliberately-wide latent, then the control surface exposes only the
//! informative subspace. This module measures that subspace after training: encode the
//! waveform dataset, collect the posterior means as a frame matrix `X`, compute the
//! centered right-singular spectrum via `X^T X`, and report the smallest principal-axis
//! prefix that captures a configured fraction of variance. The per-dimension KL is
//! aggregated beside it so callers can also see which original latent coordinates carried
//! information during training.

mod encoding;
mod spectrum;
mod stats;

pub use encoding::{
    analyze_vae_active_rank, analyze_vae_active_rank_batched_with_progress,
    analyze_vae_active_rank_with_progress,
};
pub use spectrum::{
    ActiveRankCheckpoint, ActiveRankConfig, ActiveRankLatentLayout, ActiveRankReport,
    ActiveRankSubspaceReport,
};

#[cfg(test)]
use encoding::{
    EncodedActiveRankBatch, combine_active_rank_batches, encode_active_rank_batches,
    encode_active_rank_batches_batched, encode_active_rank_batches_serial,
    encode_active_rank_stats_batched, finish_active_rank_report, tensor_kl_vec_exact,
    validate_active_rank_batches,
};
#[cfg(test)]
use spectrum::{report_from_observations, report_from_sufficient_stats, sorted_eigenpairs};
#[cfg(test)]
use stats::ActiveRankStats;

/// Progress sink for long active-rank analyses.
///
/// Implementations must be thread-safe because batch-encoding progress is reported
/// from Rayon workers.
pub trait ActiveRankProgress: Sync {
    /// Called after trust-boundary validation and before parallel encoding starts.
    fn encoding_started(&self, _total_batches: usize) {}

    /// Called after one batch has encoded successfully.
    fn batch_encoded(&self, _completed_batches: usize, _total_batches: usize) {}

    /// Called before serial spectrum/report assembly starts.
    fn spectrum_started(&self, _observation_count: usize, _latent_dim: usize) {}

    /// Called after report assembly succeeds.
    fn finished(&self, _active_rank: usize, _latent_dim: usize) {}
}

pub(crate) struct NoActiveRankProgress;

impl ActiveRankProgress for NoActiveRankProgress {}

#[cfg(test)]
mod tests;

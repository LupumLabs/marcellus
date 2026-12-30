//! Causal fixed-size block autoregressive temporal prior over continuous VAE latents.
//!
//! Implements the v2 boundary in `docs/target_arch/temporal-prior.adoc`:
//! - Fixed-size block factorization `X_n = x_[nB, (n + 1)B)` over original
//!   continuous `[frames, latent_dim]` blocks with runtime dimensions as values.
//! - Bounded committed-block history with exact FIFO eviction and matched
//!   parallel block-causal training vs. streaming inference.
//! - Transactional proposal advancing model state and owned RNG atomically only
//!   when [`ProposedBlock`] validates into [`AcceptedBlock`].
//! - Matched conditional heads (`DeterministicHuber`, `DiagonalGaussian`,
//!   `EnergyDistance`) behind one shared causal backbone.

mod checkpoint;
mod config;
mod model;
mod state;

pub use checkpoint::{
    TEMPORAL_PRIOR_META_FILE, TEMPORAL_PRIOR_SIDECAR_SCHEMA, TemporalPriorCheckpointMeta,
    load_temporal_prior, save_temporal_prior,
};
pub use config::{
    MAX_PRIOR_BLOCK_FRAMES, MAX_PRIOR_HEADS, MAX_PRIOR_HISTORY_BLOCKS, MAX_PRIOR_LATENT_DIM,
    MAX_PRIOR_LOCAL_CHANNELS, MAX_PRIOR_LOG_STD, MAX_PRIOR_MLP_CHANNELS, MAX_PRIOR_MODEL_CHANNELS,
    MAX_PRIOR_NOISE_DIM, MAX_PRIOR_PARAMETER_ELEMENTS, MIN_PRIOR_LOG_STD, MIN_PRIOR_MODEL_CHANNELS,
    TemporalPriorConfig, TemporalPriorHead,
};
pub use model::{
    DiagonalGaussianPrediction, ENERGY_DISTANCE_EPS, MAX_PRIOR_ENERGY_SAMPLES,
    MAX_PRIOR_LOSS_INPUT_ABS, MAX_PRIOR_WORKLOAD_ELEMENTS, TemporalPrior,
    temporal_prior_energy_distance, temporal_prior_gaussian_nll, temporal_prior_huber_loss,
};
pub use state::{
    AcceptedBlock, MAX_PRIOR_RNG_DRAW_ELEMENTS, PriorProposal, PriorRngState, ProposedBlock,
    TemporalPriorSession,
};

#[cfg(test)]
mod tests;

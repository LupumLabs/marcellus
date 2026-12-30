//! The causal VAE's training: objectives, trainer, and checkpoint (PRD §15.2, §15.3,
//! §11.4, NFR-011; roadmap SYNTH-5, SYNTH-6).
//!
//! [`VaeObjective`] is the β-VAE objective for the causal continuous-latent backbone: a
//! differentiable multi-resolution STFT reconstruction term ([`mrstft`](crate::mrstft),
//! SYNTH-2), optional sample-domain terms for the final waveform and deterministic
//! fine-detail stratum, and a KL regularizer pulling the latent posterior toward the
//! standard-normal prior. The KL shapes the compact, navigable control manifold the
//! streaming synthesizer needs (a slightly over-regularized latent gives stable control
//! sweeps); reconstruction alone would leave the latent unconstrained. *No GAN in v1*:
//! the RAVE stage-1 objective is plausibly the whole recipe, and adversarial training is
//! realism-only and fragile on scarce data, so it is deferred (SYNTH-10).
//!
//! Fine-detail latent-skip correction has two mutually exclusive policies. The
//! original term scores the full post-bound correction. The frame-centered term
//! preserves each direct-waveform sample offset while subtracting its mean across
//! decoder frames from prediction and target, removing pressure to learn a repeated
//! input-independent template. This centering exists only in the auxiliary objective;
//! ordinary decoding remains causal and unchanged.
//!
//! [`FrameEnergyVariationLoss`] supervises the final waveform's signed temporal RMS
//! profile at the latent frame rate. Prediction and target are centered independently
//! per example and channel, then normalized by target mean RMS plus an explicit silence
//! floor. A frame-constant response cannot satisfy a varying target, while global level
//! remains the responsibility of the ordinary reconstruction terms.
//!
//! [`InterpolationConsistency`] (SYNTH-6) makes *smoothness a training objective*, not just a
//! diagnostic: it penalizes non-smooth decoder interpolation along a short latent step, so
//! moving the control surface produces smooth timbre morphs (the streaming deliverable).
//! [`VaeLatentSpread`](helena_model::VaeLatentSpread) is the active-subspace countermeasure:
//! it penalizes posterior-mean coordinates whose within-window standard deviation falls below
//! a configured floor.
//!
//! Both objectives are total, deterministic functions of decoded waveforms and posteriors,
//! owning no RNG, optimizer, or checkpoint (the objective/effect split the diffusion path
//! also draws). [`VaeTrainer`] (SYNTH-5b) owns those effects: it drives the objectives over a
//! self-supervised [`WaveformBatch`] through the shared generic [`Trainer`](crate::Trainer)
//! loop and (SYNTH-5c) checkpoints the learned networks, reassembling a validated
//! [`Vae`](helena_model::Vae) on reload.
//!
//! # One RNG model (refoundation A9)
//!
//! The reparameterization sample `z = µ + σ·ε` and the smoothness probe direction `δ` no
//! longer draw from the process-global *backend* RNG. [`VaeTrainer`] owns a host-side
//! [`StdRng`](rand::rngs::StdRng) seeded at construction, generates `ε` and `δ` host-side
//! in a fixed draw order (documented on
//! [`TrainStep::train_step`](crate::trainer::TrainStep::train_step)), and uploads them via
//! [`TensorData`](burn::tensor::TensorData). The latent is compact, so the cost is negligible.
//! Replay is therefore a *local* property of the trainer that owns the seed, and two
//! same-seeded runs produce bit-identical loss curves even under parallel `cargo test` (the
//! flake the old backend-RNG design could not avoid, and the invariant
//! `vae_run_is_reproducible_under_seed`
//! now pins). Diffusion's host-RNG model is unchanged.

pub use helena_model::VaeParams;

mod batch;
mod diagnostics;
pub mod metrics;
mod objective;
mod reconstruction;
mod residual_probe;
mod smoothness;
mod step_metrics;
mod trainer;

pub use batch::WaveformBatch;
pub use diagnostics::{VaeDiagnosticProbe, VaeStepDiagnostics};
pub use objective::{VaeLoss, VaeObjective};
pub use reconstruction::{
    ComplexStftLoss, FineDetailReconstruction, FineDetailWaveformLoss, FrameEnergyVariationLoss,
    VaeReconstructionLoss, VaeReconstructionObjective, WaveformL1Loss,
};
pub use residual_probe::{
    ResidualProbeBatch, ResidualProbeLoss, ResidualProbeObjective, ResidualProbeTrainer,
    ResidualProbeTrainerConfig, freeze_residual_probe_batch, freeze_residual_probe_batches,
};
pub use smoothness::InterpolationConsistency;
pub use trainer::{
    MAX_LOGVAR_CLAMP_BOUND, MIN_LOGVAR_CLAMP_BOUND, VaeLogvarClamp, VaeLrSchedule, VaeTrainer,
    VaeTrainerConfig,
};
pub(crate) use trainer::{VaeTrainerInit, validate_min_covariance_workload_for_len};

#[cfg(test)]
mod tests;

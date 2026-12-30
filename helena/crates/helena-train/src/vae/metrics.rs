//! Stable VAE scalar names as they appear in run metrics and progress output.

use crate::objective::TermName;

/// Weighted total reconstruction component.
pub const RECONSTRUCTION_LOSS: TermName = TermName("vae.reconstruction_loss");
/// Unweighted MR-STFT reconstruction component.
pub const SPECTRAL_RECONSTRUCTION_LOSS: TermName = TermName("vae.spectral_reconstruction_loss");
/// Weighted time-domain L1 reconstruction component.
pub const WAVEFORM_L1_LOSS: TermName = TermName("vae.waveform_l1_loss");
/// Weighted complex-STFT reconstruction component.
pub const COMPLEX_STFT_LOSS: TermName = TermName("vae.complex_stft_loss");
/// Weighted sample-domain reconstruction component for the deterministic fine-detail stratum.
pub const FINE_DETAIL_WAVEFORM_L1_LOSS: TermName = TermName("vae.fine_detail_waveform_l1_loss");
/// Weighted sample-domain correction term for the fine-detail latent skip.
pub const FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS: TermName =
    TermName("vae.fine_detail_latent_skip_correction_l1_loss");
/// Weighted frame-centered correction term for the fine-detail latent skip.
pub const FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS: TermName =
    TermName("vae.fine_detail_frame_centered_latent_skip_correction_l1_loss");
/// Weighted centered frame-energy variation term for the final waveform.
pub const FRAME_ENERGY_VARIATION_LOSS: TermName = TermName("vae.frame_energy_variation_loss");
/// Unweighted KL-to-prior component.
pub const KL_LOSS: TermName = TermName("vae.kl_loss");
/// Effective beta used for this step after scheduling.
pub const BETA: TermName = TermName("vae.beta");
/// Effective optimizer learning rate used for this step after scheduling.
pub const LEARNING_RATE: TermName = TermName("vae.learning_rate");
/// Active-subspace spread penalty.
pub const LATENT_SPREAD_LOSS: TermName = TermName("vae.latent_spread_loss");
/// Interpolation-consistency smoothness penalty.
pub const SMOOTHNESS_LOSS: TermName = TermName("vae.smoothness_loss");
/// Minimum input sample value.
pub const INPUT_MIN: TermName = TermName("vae.input_min");
/// Maximum input sample value.
pub const INPUT_MAX: TermName = TermName("vae.input_max");
/// Root-mean-square input sample amplitude.
pub const INPUT_RMS: TermName = TermName("vae.input_rms");
/// Minimum posterior mean value.
pub const MU_MIN: TermName = TermName("vae.mu_min");
/// Maximum posterior mean value.
pub const MU_MAX: TermName = TermName("vae.mu_max");
/// Mean posterior mean value.
pub const MU_MEAN: TermName = TermName("vae.mu_mean");
/// Minimum posterior log-variance value.
pub const LOGVAR_MIN: TermName = TermName("vae.logvar_min");
/// Maximum posterior log-variance value.
pub const LOGVAR_MAX: TermName = TermName("vae.logvar_max");
/// Mean posterior log-variance value.
pub const LOGVAR_MEAN: TermName = TermName("vae.logvar_mean");
/// L2 norm over parameter gradients.
pub const GRADIENT_L2_NORM: TermName = TermName("vae.gradient_l2_norm");
/// Frozen-carrier probe MR-STFT component.
pub const RESIDUAL_PROBE_SPECTRAL_LOSS: TermName = TermName("vae.residual_probe.spectral_loss");
/// Frozen-carrier probe final-waveform L1 component.
pub const RESIDUAL_PROBE_WAVEFORM_L1_LOSS: TermName =
    TermName("vae.residual_probe.waveform_l1_loss");
/// Frozen-carrier probe complex-STFT component.
pub const RESIDUAL_PROBE_COMPLEX_STFT_LOSS: TermName =
    TermName("vae.residual_probe.complex_stft_loss");
/// Frozen-carrier probe residual-target L1 component.
pub const RESIDUAL_PROBE_RESIDUAL_L1_LOSS: TermName =
    TermName("vae.residual_probe.residual_l1_loss");
/// Frozen-carrier probe frame-energy variation component.
pub const RESIDUAL_PROBE_FRAME_ENERGY_VARIATION_LOSS: TermName =
    TermName("vae.residual_probe.frame_energy_variation_loss");

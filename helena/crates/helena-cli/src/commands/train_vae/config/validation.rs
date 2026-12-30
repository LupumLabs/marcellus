use helena::{Error, ExperimentSpec, Result};
use helena_train::validate_mrstft_resolutions;

use super::VaeRunConfig;

impl VaeRunConfig {
    pub(in crate::commands) fn validate_against(&self, spec: &ExperimentSpec) -> Result<()> {
        self.vae.validate()?;
        if let Some(latent_spread) = self.latent_spread {
            latent_spread.validate_latent_dim(self.vae.encoder.latent_dim)?;
        }
        if self.vae.synth.sample_rate != spec.sample_rate().get() {
            return Err(Error::validation(format!(
                "vae.synth.sample_rate {} must match experiment sample_rate {}",
                self.vae.synth.sample_rate,
                spec.sample_rate().get()
            )));
        }
        if !self.beta.is_finite() || self.beta < 0.0 {
            return Err(Error::validation(format!(
                "VAE beta must be finite and non-negative, got {}",
                self.beta
            )));
        }
        self.lr_schedule
            .validate_for_base_lr(spec.training().learning_rate())?;
        if self.reconstruction_resolutions.is_empty() {
            return Err(Error::validation(
                "reconstruction_resolutions needs at least one STFT resolution",
            ));
        }
        for resolution in &self.reconstruction_resolutions {
            resolution.validate()?;
        }
        validate_mrstft_resolutions(&self.resolution_pairs()?)?;
        if let Some(smoothness) = self.smoothness {
            smoothness.validate()?;
        }
        if let Some(diagnostics) = self.diagnostics {
            diagnostics.validate()?;
        }
        self.time_domain_loss.validate()?;
        self.phase_loss.validate()?;
        self.fine_detail_loss.validate()?;
        self.frame_energy_variation_loss.validate()?;
        if self.fine_detail_loss.is_enabled() && self.vae.decoder.fine_detail.is_disabled() {
            return Err(Error::validation(
                "enabled fine_detail_loss requires a non-disabled vae.decoder.fine_detail",
            ));
        }
        if self.fine_detail_loss.requires_latent_skip()
            && !self.vae.decoder.fine_detail_head.uses_latent_skip()
        {
            let field = if self.fine_detail_loss.latent_skip_correction_l1_weight() > 0.0 {
                "latent_skip_correction_l1_weight"
            } else {
                "latent_skip_frame_centered_correction_l1_weight"
            };
            return Err(Error::validation(format!(
                "fine_detail_loss.{field} requires a latent-skip vae.decoder.fine_detail_head"
            )));
        }
        if self.fine_detail_loss.requires_direct_waveform()
            && !matches!(
                self.vae.decoder.fine_detail,
                helena_model::DecoderFineDetailConfig::DirectWaveform { .. }
            )
        {
            return Err(Error::validation(
                "fine_detail_loss.latent_skip_frame_centered_correction_l1_weight requires vae.decoder.fine_detail.type = direct_waveform",
            ));
        }
        if let Some(latent_spread) = self.latent_spread
            && latent_spread.covariance_weight().is_some()
        {
            let batch_config = super::super::train_vae_batch_config(spec, self)?;
            let observations = batch_config.window_frames().get() / self.vae.encoder.total_stride();
            latent_spread
                .validate_covariance_workload(self.vae.encoder.latent_dim, observations)?;
        }
        Ok(())
    }
}

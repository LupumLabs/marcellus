use std::fmt;

use super::{ComponentScalars, PosteriorScalars};

pub(in crate::commands::train_vae::progress) struct ComponentSuffix(
    pub(super) Option<ComponentScalars>,
);

impl fmt::Display for ComponentSuffix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(components) = self.0 else {
            return Ok(());
        };
        write!(
            f,
            " (recon {:.6}, spectral {:.6}, waveform_l1 {:.6}, complex_stft {:.6}, \
             fine_detail_l1 {:.6}, skip_correction_l1 {:.6}, centered_skip_correction_l1 {:.6}, \
             kl {:.6}, beta {:.6}, spread {:.6}, smooth {:.6})",
            components.reconstruction_loss,
            components.spectral_reconstruction_loss,
            components.waveform_l1_loss,
            components.complex_stft_loss,
            components.fine_detail_waveform_l1_loss,
            components.fine_detail_latent_skip_correction_l1_loss,
            components.fine_detail_frame_centered_latent_skip_correction_l1_loss,
            components.kl_loss,
            components.beta,
            components.latent_spread_loss,
            components.smoothness_loss
        )
    }
}

pub(in crate::commands::train_vae::progress) struct PosteriorSuffix(
    pub(super) Option<PosteriorScalars>,
);

impl fmt::Display for PosteriorSuffix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(posterior) = self.0 else {
            return Ok(());
        };
        write!(
            f,
            ", mu [{:.6}, {:.6}] mean {:.6}, logvar [{:.6}, {:.6}] mean {:.6}",
            posterior.mu_min,
            posterior.mu_max,
            posterior.mu_mean,
            posterior.logvar_min,
            posterior.logvar_max,
            posterior.logvar_mean
        )
    }
}

pub(in crate::commands::train_vae::progress) struct GradientSuffix(pub(super) Option<f64>);

impl fmt::Display for GradientSuffix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(norm) = self.0 {
            write!(f, ", grad_l2 {norm:.6}")?;
        }
        Ok(())
    }
}

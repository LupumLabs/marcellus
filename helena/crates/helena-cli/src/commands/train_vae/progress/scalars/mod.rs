use std::collections::BTreeMap;

use helena_train::vae::metrics::{
    BETA, COMPLEX_STFT_LOSS, FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS,
    FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS, FINE_DETAIL_WAVEFORM_L1_LOSS, GRADIENT_L2_NORM,
    INPUT_MAX, INPUT_MIN, INPUT_RMS, KL_LOSS, LATENT_SPREAD_LOSS, LOGVAR_MAX, LOGVAR_MEAN,
    LOGVAR_MIN, MU_MAX, MU_MEAN, MU_MIN, RECONSTRUCTION_LOSS, SMOOTHNESS_LOSS,
    SPECTRAL_RECONSTRUCTION_LOSS, WAVEFORM_L1_LOSS,
};
use helena_train::{TermName, TrainStepMetrics};

pub(super) use suffix::{ComponentSuffix, GradientSuffix, PosteriorSuffix};

mod suffix;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct VaeStepScalars {
    input: InputScalars,
    components: Option<ComponentScalars>,
    posterior: Option<PosteriorScalars>,
    gradient_l2_norm: Option<f64>,
}

impl VaeStepScalars {
    pub(super) fn from_metrics(metrics: &TrainStepMetrics) -> Self {
        Self::from_map(metrics.scalars())
    }

    pub(super) const fn input(&self) -> InputScalars {
        self.input
    }

    pub(super) const fn components_suffix(&self) -> ComponentSuffix {
        ComponentSuffix(self.components)
    }

    pub(super) const fn posterior_suffix(&self) -> PosteriorSuffix {
        PosteriorSuffix(self.posterior)
    }

    pub(super) const fn gradient_suffix(&self) -> GradientSuffix {
        GradientSuffix(self.gradient_l2_norm)
    }

    fn from_map(scalars: &BTreeMap<String, f64>) -> Self {
        Self {
            input: InputScalars {
                min: scalar(scalars, INPUT_MIN),
                max: scalar(scalars, INPUT_MAX),
                rms: scalar(scalars, INPUT_RMS),
            },
            components: has_any(scalars, [RECONSTRUCTION_LOSS, KL_LOSS]).then(|| {
                ComponentScalars {
                    reconstruction_loss: scalar(scalars, RECONSTRUCTION_LOSS),
                    spectral_reconstruction_loss: scalar(scalars, SPECTRAL_RECONSTRUCTION_LOSS),
                    waveform_l1_loss: scalar(scalars, WAVEFORM_L1_LOSS),
                    complex_stft_loss: scalar(scalars, COMPLEX_STFT_LOSS),
                    fine_detail_waveform_l1_loss: scalar(scalars, FINE_DETAIL_WAVEFORM_L1_LOSS),
                    fine_detail_latent_skip_correction_l1_loss: scalar(
                        scalars,
                        FINE_DETAIL_LATENT_SKIP_CORRECTION_L1_LOSS,
                    ),
                    fine_detail_frame_centered_latent_skip_correction_l1_loss: scalar(
                        scalars,
                        FINE_DETAIL_FRAME_CENTERED_LATENT_SKIP_CORRECTION_L1_LOSS,
                    ),
                    kl_loss: scalar(scalars, KL_LOSS),
                    beta: scalar(scalars, BETA),
                    latent_spread_loss: scalar(scalars, LATENT_SPREAD_LOSS),
                    smoothness_loss: scalar(scalars, SMOOTHNESS_LOSS),
                }
            }),
            posterior: has_any(scalars, [MU_MEAN, LOGVAR_MEAN]).then(|| PosteriorScalars {
                mu_min: scalar(scalars, MU_MIN),
                mu_max: scalar(scalars, MU_MAX),
                mu_mean: scalar(scalars, MU_MEAN),
                logvar_min: scalar(scalars, LOGVAR_MIN),
                logvar_max: scalar(scalars, LOGVAR_MAX),
                logvar_mean: scalar(scalars, LOGVAR_MEAN),
            }),
            gradient_l2_norm: scalars.get(GRADIENT_L2_NORM.as_str()).copied(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct InputScalars {
    pub(super) min: f64,
    pub(super) max: f64,
    pub(super) rms: f64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct ComponentScalars {
    reconstruction_loss: f64,
    spectral_reconstruction_loss: f64,
    waveform_l1_loss: f64,
    complex_stft_loss: f64,
    fine_detail_waveform_l1_loss: f64,
    fine_detail_latent_skip_correction_l1_loss: f64,
    fine_detail_frame_centered_latent_skip_correction_l1_loss: f64,
    kl_loss: f64,
    beta: f64,
    latent_spread_loss: f64,
    smoothness_loss: f64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct PosteriorScalars {
    mu_min: f64,
    mu_max: f64,
    mu_mean: f64,
    logvar_min: f64,
    logvar_max: f64,
    logvar_mean: f64,
}

fn scalar(scalars: &BTreeMap<String, f64>, name: TermName) -> f64 {
    scalars.get(name.as_str()).copied().unwrap_or(0.0)
}

fn has_any<const N: usize>(scalars: &BTreeMap<String, f64>, names: [TermName; N]) -> bool {
    names
        .into_iter()
        .any(|name| scalars.contains_key(name.as_str()))
}

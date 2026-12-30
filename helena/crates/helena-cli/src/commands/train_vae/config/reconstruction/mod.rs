mod loss;
mod smoothness;
mod stft;

pub(in crate::commands::train_vae::config) use loss::{
    FineDetailLossConfig, FrameEnergyVariationLossConfig, PhaseLossConfig, TimeDomainLossConfig,
};
pub(in crate::commands::train_vae::config) use smoothness::SmoothnessConfig;
pub(in crate::commands::train_vae::config) use stft::{StftResolutionConfig, default_resolutions};

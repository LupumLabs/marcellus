use helena::{Error, Result};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(in crate::commands::train_vae::config) struct StftResolutionConfig {
    window: usize,
    hop: usize,
}

impl StftResolutionConfig {
    pub(in crate::commands::train_vae::config) fn validate(&self) -> Result<()> {
        if self.window < 2 {
            return Err(Error::validation(format!(
                "STFT window must be at least 2 samples; got {}",
                self.window
            )));
        }
        if self.hop == 0 || self.hop >= self.window {
            return Err(Error::validation(format!(
                "STFT hop {} must be in 1..{} so Hann frames overlap",
                self.hop, self.window
            )));
        }
        Ok(())
    }

    pub(in crate::commands::train_vae::config) fn window(self) -> usize {
        self.window
    }

    pub(in crate::commands::train_vae::config) fn hop(self) -> usize {
        self.hop
    }
}

pub(in crate::commands::train_vae::config) fn default_resolutions() -> Vec<StftResolutionConfig> {
    vec![
        StftResolutionConfig {
            window: 512,
            hop: 128,
        },
        StftResolutionConfig {
            window: 1024,
            hop: 256,
        },
        StftResolutionConfig {
            window: 2048,
            hop: 512,
        },
    ]
}

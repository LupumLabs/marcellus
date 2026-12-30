use std::path::PathBuf;

use helena::Result;
use helena_infer::{OodKlWindowPolicy, ProbeAudioSpec};
use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct OodKlConfig {
    in_domain_audio: Vec<PathBuf>,
    probe_audio: Vec<PathBuf>,
    #[serde(default)]
    window_seconds: Option<f64>,
    #[serde(default = "default_ood_kl_max_windows_per_file")]
    max_windows_per_file: usize,
}

impl OodKlConfig {
    pub(super) fn in_domain_audio(&self) -> &[PathBuf] {
        &self.in_domain_audio
    }

    pub(super) fn probe_audio(&self) -> &[PathBuf] {
        &self.probe_audio
    }

    pub(super) fn window_policy(&self, spec: ProbeAudioSpec) -> Result<OodKlWindowPolicy> {
        OodKlWindowPolicy::new(
            self.window_seconds,
            self.max_windows_per_file,
            spec.sample_rate,
            spec.encoder_stride,
        )
    }
}

fn default_ood_kl_max_windows_per_file() -> usize {
    helena_infer::DEFAULT_OOD_KL_MAX_WINDOWS_PER_FILE
}

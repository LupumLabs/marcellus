use std::path::Path;

use helena::{Pcm, SeedPolicy};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct GenerateReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    /// Diffusion sampler steps used (unused by the `mlp` baseline).
    pub steps: usize,
    /// Classifier-free guidance strength applied.
    pub guidance_scale: f32,
    /// Guidance schedule in the `--guidance-schedule` mini-language.
    pub guidance_schedule: String,
    pub seed_policy: SeedPolicyReport,
    pub duration_seconds: f32,
    pub items: usize,
    pub checkpoint: String,
    pub output_dir: String,
    pub config_hash: String,
    pub outputs: Vec<GeneratedFileReport>,
}

/// A [`SeedPolicy`] rendered as stable report fields.
#[derive(Debug, Serialize)]
pub(crate) struct SeedPolicyReport {
    /// `deterministic`, `seeded`, or `entropy`.
    pub policy: &'static str,
    pub seed: Option<u64>,
    pub temperature: Option<f32>,
}

impl From<SeedPolicy> for SeedPolicyReport {
    fn from(policy: SeedPolicy) -> Self {
        let (name, seed) = match policy {
            SeedPolicy::Deterministic => ("deterministic", None),
            SeedPolicy::Seeded { seed, .. } => ("seeded", Some(seed.0)),
            SeedPolicy::Entropy { .. } => ("entropy", None),
        };
        Self {
            policy: name,
            seed,
            temperature: policy.temperature().map(|t| t.get()),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct GeneratedFileReport {
    pub item_id: String,
    pub wav: String,
    pub artifact: String,
    /// Decoded frames per channel.
    pub frames: usize,
    pub channels: u16,
}

impl GeneratedFileReport {
    pub(crate) fn new(item_id: &str, wav: &Path, artifact: &Path, pcm: &Pcm) -> Self {
        Self {
            item_id: item_id.to_owned(),
            wav: wav.display().to_string(),
            artifact: artifact.display().to_string(),
            frames: pcm.frames(),
            channels: pcm.channels() as u16,
        }
    }
}

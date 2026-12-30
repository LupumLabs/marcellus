use std::path::PathBuf;

use clap::Args;

use super::backend::VaeDecodeBackend;

/// Export fingerprinted continuous-latent sidecars from planned audio regions.
#[derive(Debug, Args)]
pub struct VaeExportLatentsArgs {
    /// Experiment config (`.toml` or `.json`) fixing the target sample rate.
    #[arg(short, long)]
    pub config: PathBuf,
    /// Trained VAE checkpoint directory.
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Expected VAE recipe hash recorded in the checkpoint sidecar.
    #[arg(long)]
    pub recipe_hash: String,
    /// Closed JSON plan declaring regions and session-disjoint populations.
    #[arg(long)]
    pub plan: PathBuf,
    /// Root directory for the plan's relative audio paths.
    #[arg(long)]
    pub audio_root: PathBuf,
    /// Caller-supplied codec evidence whose exact bytes are bound into the manifest.
    #[arg(long)]
    pub codec_evidence: PathBuf,
    /// Fresh output directory for sidecars, manifest, and completion marker.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Concrete backend used to encode each audio region.
    #[arg(long, value_enum, default_value = "cpu")]
    pub backend: VaeDecodeBackend,
}

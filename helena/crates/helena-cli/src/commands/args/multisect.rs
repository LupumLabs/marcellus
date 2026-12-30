use std::path::PathBuf;

use clap::Args;

/// Execute a bounded, typed matrix of isolated experiment cases.
#[derive(Debug, Args)]
pub struct MultisectArgs {
    /// Multisect plan (`.toml` or `.json`).
    #[arg(short, long)]
    pub plan: PathBuf,
    /// Fresh directory that will contain case artifacts and the aggregate report.
    #[arg(short, long)]
    pub out: PathBuf,
}

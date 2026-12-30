use std::path::PathBuf;

use clap::{Args, ValueEnum};

#[derive(Debug, Args)]
pub struct EvalBaselinesArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Directory for baseline system WAVs.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Baseline system to emit. Repeatable; defaults to all built-in systems.
    #[arg(long, value_enum)]
    pub system: Vec<EvalBaselineSystemArg>,
    /// Seed for the random-pairing derangement.
    #[arg(long, default_value_t = 0)]
    pub random_seed: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
#[value(rename_all = "kebab-case")]
pub enum EvalBaselineSystemArg {
    /// Codec round trip of the aligned target audio.
    ReconstructionCeiling,
    /// Another item's target audio paired with this source item.
    RandomPairing,
    /// Deterministic hand-authored sonification of the source item.
    RuleBasedSonification,
    /// Target audio retrieved from the nearest non-self source item.
    NearestNeighborRetrieval,
}

impl From<EvalBaselineSystemArg> for helena_infer::EvalBaselineSystem {
    fn from(system: EvalBaselineSystemArg) -> Self {
        match system {
            EvalBaselineSystemArg::ReconstructionCeiling => Self::ReconstructionCeiling,
            EvalBaselineSystemArg::RandomPairing => Self::RandomPairing,
            EvalBaselineSystemArg::RuleBasedSonification => Self::RuleBasedSonification,
            EvalBaselineSystemArg::NearestNeighborRetrieval => Self::NearestNeighborRetrieval,
        }
    }
}

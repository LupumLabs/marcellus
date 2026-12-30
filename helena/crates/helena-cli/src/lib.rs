//! Command-line entry points for helena.
//!
//! The CLI is an outer trust boundary: it parses user paths and config files,
//! validates them once, then hands settled values to the crates that own the
//! domain invariants. It stays a thin I/O layer over the data, training,
//! inference, and evaluation crates; backend monomorphization and model
//! invariants live below this crate.

mod audio;
mod commands;
mod reports;

pub use commands::{
    Cli, Command, EncodeAudioArgs, EvalBaselineSystemArg, EvalBaselinesArgs,
    EvaluateHaarMacroAttentionArgs, EvaluateHaarMacroPriorArgs, EvaluateResidualProbeArgs,
    FitStatsArgs, HaarMacroPriorEvaluationPopulation, IngestArgs, InitArgs, MultisectArgs,
    SynthAcceptanceArgs, TrainHaarMacroAttentionArgs, TrainHaarMacroPriorArgs,
    TrainResidualProbeArgs, TrainVaeArgs, TrainVaeBackend, VaeDecodeBackend, VaeExportLatentsArgs,
    VaePreviewArgs, VaePreviewPath, WaveformOverfitArgs, WaveformOverfitBackend, run,
};
#[cfg(feature = "meta-eval")]
pub use commands::{JudgeArgs, MetaEvalArgs};

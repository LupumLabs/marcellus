use clap::{Parser, Subcommand};

mod eval;
mod generate;
mod multisect;
mod pipeline;
mod vae;
mod waveform;

pub use eval::{
    BakeoffArgs, DiversityArgs, EvalBaselineSystemArg, EvalBaselinesArgs, EvaluateArgs,
    PreserveArgs, SweepArgs,
};
#[cfg(feature = "meta-eval")]
pub use eval::{JudgeArgs, MetaEvalArgs};
pub use generate::GenerateArgs;
#[cfg(test)]
pub(in crate::commands) use generate::parse_guidance_schedule;
pub use multisect::MultisectArgs;
pub use pipeline::{EncodeAudioArgs, FitStatsArgs, IngestArgs, InitArgs, TrainArgs};
#[cfg(test)]
pub use vae::ActiveRankBackend;
pub(crate) use vae::HaarMacroPriorLearningContract;
pub use vae::{
    ActiveRankArgs, EvaluateHaarDetailAdapterArgs, EvaluateHaarDetailAdapterTrainingCodesArgs,
    EvaluateHaarDetailProbeArgs, EvaluateHaarMacroAttentionArgs, EvaluateHaarMacroPriorArgs,
    EvaluateResidualProbeArgs, EvaluateVaeResidualSplitArgs, HaarDetailAdapterInput,
    HaarDetailDonorArrayMode, HaarMacroPriorEvaluationPopulation, SynthAcceptanceArgs,
    TrainHaarDetailAdapterArgs, TrainHaarDetailProbeArgs, TrainHaarMacroAttentionArgs,
    TrainHaarMacroPriorArgs, TrainResidualProbeArgs, TrainVaeArgs, TrainVaeBackend,
    VaeDecodeBackend, VaeExportLatentsArgs, VaePreviewArgs, VaePreviewPath, VaeReconstructArgs,
};
pub use waveform::{WaveformOverfitArgs, WaveformOverfitBackend, WaveformOverfitCoordinateMode};

#[derive(Debug, Parser)]
#[command(name = "helena", version, about = "Latent data-to-waveform generation")]
pub struct Cli {
    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Subcommand)]
#[command(rename_all = "kebab-case")]
#[non_exhaustive]
pub enum Command {
    /// Create a starter project layout.
    Init(InitArgs),
    /// Validate config and manifest, read source data, and emit a profile.
    Ingest(IngestArgs),
    /// Encode paired target WAV files into codec-latent JSON sidecars.
    EncodeAudio(EncodeAudioArgs),
    /// Fit per-dimension target normalization over encoded latent sidecars.
    FitStats(FitStatsArgs),
    /// Train a conditional generator from paired conditioning and target latents.
    Train(TrainArgs),
    /// Train an independently owned residual decoder against a frozen causal VAE.
    TrainResidualProbe(TrainResidualProbeArgs),
    /// Train the fixed band-owned Haar detail probe on its immutable split.
    TrainHaarDetailProbe(TrainHaarDetailProbeArgs),
    /// Train macro attention against one frozen four-channel Haar teacher.
    TrainHaarMacroAttention(TrainHaarMacroAttentionArgs),
    /// Train a causal macro prior against one frozen attention checkpoint.
    TrainHaarMacroPrior(TrainHaarMacroPriorArgs),
    /// Train the fixed latent-to-Haar adapter against frozen checkpoints.
    TrainHaarDetailAdapter(TrainHaarDetailAdapterArgs),
    /// Evaluate a trained residual probe against held-out causal controls.
    EvaluateResidualProbe(EvaluateResidualProbeArgs),
    /// Evaluate the Haar detail probe on authenticated temporal holdouts.
    EvaluateHaarDetailProbe(EvaluateHaarDetailProbeArgs),
    /// Compare macro context with its matched four-channel identity path.
    EvaluateHaarMacroAttention(EvaluateHaarMacroAttentionArgs),
    /// Compare causal macro-prior continuations with matched true-code controls.
    EvaluateHaarMacroPrior(EvaluateHaarMacroPriorArgs),
    /// Evaluate the latent-to-Haar adapter on authenticated temporal holdouts.
    EvaluateHaarDetailAdapter(EvaluateHaarDetailAdapterArgs),
    /// Compare adapter and teacher codes on the authenticated training complement.
    EvaluateHaarDetailAdapterTrainingCodes(EvaluateHaarDetailAdapterTrainingCodesArgs),
    /// Evaluate residual-only ownership in a trained residual-split VAE.
    EvaluateVaeResidualSplit(EvaluateVaeResidualSplitArgs),
    /// Train the causal VAE directly on target audio waveforms.
    TrainVae(TrainVaeArgs),
    /// Execute a bounded matrix of isolated experiment cases.
    Multisect(MultisectArgs),
    /// Train a direct coordinate-MLP waveform overfit probe.
    WaveformOverfit(WaveformOverfitArgs),
    /// Analyze a trained causal VAE's active latent subspace.
    ActiveRank(ActiveRankArgs),
    /// Export listening-oriented previews from a trained causal VAE control surface.
    VaePreview(VaePreviewArgs),
    /// Export original/reconstruction pairs from a trained causal VAE.
    VaeReconstruct(VaeReconstructArgs),
    /// Export planned continuous latents with auditable provenance.
    VaeExportLatents(VaeExportLatentsArgs),
    /// Run synth acceptance diagnostics over a trained causal VAE checkpoint.
    SynthAcceptance(SynthAcceptanceArgs),
    /// Generate audio from source data with a trained generator checkpoint.
    Generate(GenerateArgs),
    /// Emit no-training baseline outputs for evaluation comparisons.
    EvalBaselines(EvalBaselinesArgs),
    /// Score a trained generator's decoded audio against the reference targets.
    Evaluate(EvaluateArgs),
    /// Score a trained generator's seed-diversity over a per-item condition grid.
    Diversity(DiversityArgs),
    /// Run the objective bakeoff's decision metrics (per-SNR loss + few-step gap)
    /// over a trained diffusion prior.
    Bakeoff(BakeoffArgs),
    /// Aggregate blocked pairwise human judgments into a system ranking.
    #[cfg(feature = "meta-eval")]
    Judge(JudgeArgs),
    /// Validate an automated metric against pairwise human judgments.
    #[cfg(feature = "meta-eval")]
    MetaEval(MetaEvalArgs),
    /// Score a trained generator's response to editing one conditioning dimension.
    Sweep(SweepArgs),
    /// Score whether the generated output preserves structure from the source data.
    Preserve(PreserveArgs),
}

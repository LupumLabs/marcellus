//! JSON report DTOs for the CLI commands.
//!
//! # Wire-format notes (refoundation Wave 4)
//!
//! These DTOs shape the human-stable report JSON each command writes to stdout. The
//! refoundation changed the underlying core types, so several field *types* changed
//! while the JSON stays as stable as the new contracts allow:
//!
//! - Fingerprints render as their `sha256:…` [`Display`] strings (`config_hash`,
//!   `recipe_hash`), never raw bytes.
//! - `sample_rate` is the plain `u32` from [`helena::SampleRate::get`].
//! - Codec latent kind renders from [`helena::KindTag`]; the old `latent_type` field
//!   is renamed **`latent_kind`** in [`CodecReport`] and [`LatentFileReport`] (the old
//!   name conflated the codec's declared type with the latent's actual kind, which are
//!   now one typed value - the rename removes the lie).
//! - Manifest `source_type` renders from [`helena::SourceKind`]'s `Display` (the same
//!   historical strings).
//! - Synth-acceptance policy reports map [`helena_infer::PolicyReport`] /
//!   [`helena_infer::PolicyCheck`] into the CLI's own report shape.

mod audio;
mod bakeoff;
mod data;
mod diversity;
mod eval_baselines;
mod evaluate;
mod generate;
#[cfg(feature = "meta-eval")]
mod meta_eval;
mod multisect;
mod pipeline;
mod preserve;
mod sweep;
mod synth_acceptance;
mod uncertainty;
mod vae;
mod waveform_overfit;

pub(crate) use audio::{AudioInputDigestReport, SignalPreservationReport};
pub(crate) use bakeoff::{BakeoffReport, PerSnrCurveReport, StepGapReport};
pub(crate) use data::{CodecReport, ConditioningReport, LatentFileReport, ManifestReport};
pub(crate) use diversity::{DiversityDiagnosticsReport, DiversityItemReport, DiversityReport};
pub(crate) use eval_baselines::{
    EvalBaselineOutputReport, EvalBaselinesReport, WaveformFileReport,
};
pub(crate) use evaluate::{
    AggregateMetrics, EvaluateReport, EvaluatedItemReport, OptionalMetricAggregateReport,
    SpectralAggregateReport, SpectralReport, WaveformQualityReport,
};
pub(crate) use generate::{GenerateReport, GeneratedFileReport, SeedPolicyReport};
#[cfg(feature = "meta-eval")]
pub(crate) use meta_eval::{
    BradleyTerryReport, JudgeReport, MetaEvalReport, PairedPermutationReport,
    RankAgreementIntervalReport, ReliabilityReport, SoftPairwiseAccuracyIntervalReport,
};
pub(crate) use multisect::{MultisectCaseReport, MultisectReport, MultisectWorkloadReport};
pub(crate) use pipeline::{
    EncodeAudioReport, FitStatsReport, IngestReport, InitReport, TrainReport,
};
pub(crate) use preserve::{CorrelationReport, NeighborhoodReport, PreserveReport};
pub(crate) use sweep::{ResponseCurveReport, SweepReport};
pub(crate) use synth_acceptance::{
    AudioFileReport, GeneratedDecodeConditioningReport, SynthAcceptanceCliReport,
    SynthAcceptanceInputReport, SynthAcceptancePolicyReport, SynthAcceptanceReportContext,
};
pub(crate) use uncertainty::{BootstrapReport, ConfidenceIntervalReport};
pub(crate) use vae::{
    ActiveRankCliReport, ActiveRankTimingsReport, BestCheckpointReport, CodecEvidenceAssessment,
    EvaluateHaarDetailAdapterReport, EvaluateHaarDetailAdapterTrainingCodesReport,
    EvaluateHaarDetailProbeReport, EvaluateHaarMacroAttentionReport, EvaluateHaarMacroPriorReport,
    EvaluateResidualProbeReport, EvaluateVaeResidualSplitReport, FineDetailLossReport,
    FrameEnergyVariationLossReport, FreeBitsReport, HaarDetailAdapterSourceReport,
    HaarDetailBandTransplantReport, HaarDetailCodeBandReport, HaarDetailCodePairReport,
    HaarDetailDonorArrayAttributionReport, HaarDetailDonorArrayIntervalReport,
    HaarDetailDonorArrayInterventionReport, HaarDetailDonorArrayModeReport,
    HaarDetailDonorArrayReport, HaarDetailDonorArrayVariationReport, HaarDetailDonorLagReport,
    HaarDetailDonorPairReport, HaarDetailDonorPreviewReport, HaarDetailDonorScope,
    HaarDetailEvaluationRangeReport, HaarDetailFrameSplitReport, HaarDetailMismatchPairReport,
    HaarDetailPreviewFileReport, HaarDetailPreviewReport, HaarDetailSplitSourceReport,
    HaarDetailTrainingWindowReport, HaarMacroAttentionPreviewReport,
    HaarMacroAttentionSourceReport, HaarMacroPriorCalibrationPositionReport,
    HaarMacroPriorDirectBaselineReport, HaarMacroPriorEnergyEstimator,
    HaarMacroPriorEnergyPathReport, HaarMacroPriorOracleBandReport,
    HaarMacroPriorOracleGainShapeReport, HaarMacroPriorOracleScope,
    HaarMacroPriorPhysicalEnergyReport, HaarMacroPriorPreviewReport, HaarMacroPriorSampleRmsReport,
    HaarMacroPriorSourceReport, HaarMacroPriorSynthesisPath,
    HaarMacroPriorTokenDiagnosticPositionReport, HaarMacroPriorTokenDiagnosticSeriesReport,
    LatentSpreadReport, PhaseLossReport, ReconstructionResponsivenessReport,
    ResidualProbeAttributedComponentReport, ResidualProbeAttributionReport,
    ResidualProbeControlReport, ResidualProbeCorpusFreezeReport, ResidualProbeFitReport,
    ResidualProbeLossComponentSummaryReport, ResidualProbePairReport,
    ResidualProbeReconstructionSummaryReport, ResidualProbeSourceReport,
    ResidualProbeStreamingReport, ResidualProbeWaveformSummaryReport, SmoothnessReport,
    StftResolutionReport, TimeDomainLossReport, TrainHaarDetailAdapterReport,
    TrainHaarDetailProbeReport, TrainHaarMacroAttentionReport, TrainHaarMacroPriorReport,
    TrainResidualProbeReport, TrainVaeReport, TrainVaeTimingReport, VaeArchitectureReport,
    VaeBoundedLatentSkipAttributionReport, VaeBoundedLatentSkipCounterfactualReport,
    VaeBoundedLatentSkipGainReport, VaeBoundedLatentSkipProjectionDecompositionReport,
    VaeCarrierProjectionAttributionReport, VaeCarrierProjectionResponsivenessReport,
    VaeDecoderAttributionReport, VaeDecoderBodyFilmAttributionReport,
    VaeDecoderBodyFilmModulationReport, VaeDecoderInputFilmAttributionReport,
    VaeDecoderInputFilmModulationReport, VaeEnergyEnvelopeReport,
    VaeFilmCounterfactualResponsivenessReport, VaeFilmValueStatsReport, VaeLatentExportAudioReport,
    VaeLatentExportCliReport, VaeLatentExportSequenceReport, VaeLatentSkipAttributionReport,
    VaeLossComponentSummaryReport, VaePreviewCliReport, VaeReconstructCliReport,
    VaeReconstructPairReport, VaeResidualSplitAttributionReport, VaeResumeReport,
    WaveformDifferenceReport,
};
pub(crate) use waveform_overfit::{
    WaveformAutoDecoderAuditReport, WaveformAutoDecoderLatentFitReport, WaveformAutoDecoderReport,
    WaveformMlpReport, WaveformOverfitEvaluationReport, WaveformOverfitGeneralizationReport,
    WaveformOverfitReport, WaveformOverfitSourceCoverageReport, WaveformOverfitSourceSpanReport,
    WaveformOverfitTargetNormalizationReport,
};

mod active_rank;
mod backend;
mod export_latents;
mod preview;
mod reconstruct;
mod residual_probe;
mod residual_split;
mod synth_acceptance;
mod train;

pub use active_rank::ActiveRankArgs;
#[cfg(test)]
pub use active_rank::ActiveRankBackend;
pub use backend::VaeDecodeBackend;
pub use export_latents::VaeExportLatentsArgs;
pub use preview::{VaePreviewArgs, VaePreviewPath};
pub use reconstruct::VaeReconstructArgs;
pub(crate) use residual_probe::HaarMacroPriorLearningContract;
pub use residual_probe::{
    EvaluateHaarDetailAdapterArgs, EvaluateHaarDetailAdapterTrainingCodesArgs,
    EvaluateHaarDetailProbeArgs, EvaluateHaarMacroAttentionArgs, EvaluateHaarMacroPriorArgs,
    EvaluateResidualProbeArgs, HaarDetailAdapterInput, HaarDetailDonorArrayMode,
    HaarMacroPriorEvaluationPopulation, TrainHaarDetailAdapterArgs, TrainHaarDetailProbeArgs,
    TrainHaarMacroAttentionArgs, TrainHaarMacroPriorArgs, TrainResidualProbeArgs,
};
pub use residual_split::EvaluateVaeResidualSplitArgs;
pub use synth_acceptance::SynthAcceptanceArgs;
pub use train::{TrainVaeArgs, TrainVaeBackend};

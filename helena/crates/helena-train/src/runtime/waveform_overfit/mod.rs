pub use auto_decoder::{
    train_waveform_auto_decoder_overfit, train_waveform_auto_decoder_overfit_with_progress,
};
pub use mlp::{train_waveform_mlp_overfit, train_waveform_mlp_overfit_with_progress};
pub use spec::{
    WaveformAutoDecoderEvaluationSpec, WaveformAutoDecoderLatentAudits,
    WaveformAutoDecoderLatentFitAudit, WaveformAutoDecoderOverfit, WaveformAutoDecoderOverfitSpec,
    WaveformMlpEvaluationSpec, WaveformMlpOverfit, WaveformMlpOverfitSpec,
};

mod auto_decoder;
mod mlp;
mod render;
mod spec;

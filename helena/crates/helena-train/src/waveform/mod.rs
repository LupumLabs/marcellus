//! Direct waveform overfit probes.
//!
//! This training path is a diagnostic, not a production generator: it removes the
//! VAE encoder, posterior, KL term, and fixed synth carrier so the optimizer trains
//! a coordinate-conditioned waveform network directly.

mod auto_decoder_trainer;
mod context;
mod latent;
mod mlp_trainer;
mod sampling;
mod target;

pub(crate) use auto_decoder_trainer::init_waveform_latent_fit_trainer;
pub use auto_decoder_trainer::{
    WaveformAutoDecoderTrainer, WaveformAutoDecoderTrainerConfig, WaveformLatentFitTrainer,
};
pub use context::{WaveformAutoDecoderFrameContext, WaveformMlpFrameContext};
pub use latent::{WaveformAutoDecoder, WaveformLatentTable};
pub use mlp_trainer::{WaveformMlpTrainer, WaveformMlpTrainerConfig};
pub use sampling::{WaveformMlpSampling, WaveformMlpTrainingPolicy};
pub use target::{WaveformAutoDecoderTarget, WaveformMlpTarget};

#[cfg(test)]
mod tests;

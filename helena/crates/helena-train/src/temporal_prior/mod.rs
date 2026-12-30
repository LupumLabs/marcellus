//! Causal temporal-prior latent corpus loading, window sampling, and Metal/CPU training.

mod corpus;
mod trainer;

pub use corpus::{
    MAX_CORPUS_ELEMENTS, MAX_EXPORT_SEQUENCES, TemporalPriorCorpus, TemporalPriorSequence,
    TemporalPriorSplit,
};
pub use trainer::{
    TemporalPriorEvalMetrics, TemporalPriorStepMetrics, TemporalPriorTrainConfig,
    TemporalPriorTrainReport, TemporalPriorTrainer, evaluate_prior,
};

#[cfg(test)]
mod tests;
#[cfg(test)]
mod trainer_tests;

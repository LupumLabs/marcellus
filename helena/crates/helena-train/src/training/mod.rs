//! Baseline MLP generator training.

mod config;
mod trainer;

pub use config::MlpTrainerConfig;
pub use trainer::MlpTrainer;

#[cfg(test)]
mod tests;

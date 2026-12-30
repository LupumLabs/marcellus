mod batch;
mod freezing;
mod objective;
mod trainer;

pub use batch::ResidualProbeBatch;
pub use freezing::{freeze_residual_probe_batch, freeze_residual_probe_batches};
pub use objective::{ResidualProbeLoss, ResidualProbeObjective};
pub use trainer::{ResidualProbeTrainer, ResidualProbeTrainerConfig};

#[cfg(test)]
mod tests;

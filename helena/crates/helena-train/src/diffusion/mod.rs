//! Training the continuous-latent diffusion prior.
//!
//! Configuration validates run-shaping invariants before allocation. The trainer
//! owns the fallible step boundary, the seeded host RNG, optimizer state, and
//! checkpoint projection.
//!
//! See the `mod.adoc` design note in this directory for the rationale: the trainer
//! as a `TrainStep` over the generic loop, why the scarce-data levers default to a
//! byte-identical graph, the fixed RNG draw order, and the device-coupling
//! invariant.

mod config;
mod trainer;

pub use config::DiffusionTrainerConfig;
pub use trainer::DiffusionTrainer;

#[cfg(test)]
mod tests;

//! End-to-end generation pipeline wiring — the posture-as-composition seam.

mod run;

pub use run::{GeneratedRun, GenerationPipeline};

#[cfg(test)]
mod tests;

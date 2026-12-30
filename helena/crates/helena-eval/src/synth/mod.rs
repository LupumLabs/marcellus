//! Acceptance diagnostics for the trained continuous-latent synthesis surface.
//!
//! These metrics are deliberately host-side and model-agnostic. Training and
//! inference code own checkpoint reload, encoding, descriptor extraction, and
//! timing. This module validates the resulting observations and reduces them to
//! stable reports the CLI or experiments can compare across checkpoints.

mod active;
mod ood;
mod runtime;
mod sensitivity;
mod sweep;
mod validation;

pub use active::ActiveLatentDiagnostic;
pub use ood::OodKlProbe;
pub use runtime::{RuntimeObservation, RuntimePerformance};
pub use sensitivity::LocalSensitivity;
pub use sweep::SweepContinuity;

#[cfg(test)]
mod tests;

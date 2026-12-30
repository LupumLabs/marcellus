//! Baseline source-data encoders.
//!
//! These deterministic [`SourceEncoder`](helena::SourceEncoder)
//! implementations map source tensors into slot-typed
//! [`Conditioning`](helena::Conditioning): the width-preserving
//! [`VectorEncoder`], the standardizing [`ScalarEncoder`], the one-hot
//! [`CategoricalEncoder`] (all populating `z_global` via
//! [`GlobalLatent`](helena::GlobalLatent)), and the [`TemporalEncoder`]
//! (populating `z_temporal` via [`TemporalLatent`](helena::TemporalLatent)).
//! [`BuiltinEncoder`] is the closed first-party resolver from a validated
//! [`DataEncoderSpec`](helena::config::DataEncoderSpec).
//!
//! See `mod.adoc` for the design note: frozen baseline encoders, latent-shape
//! invariants, and the future fitted-encoder boundary.

mod builtin;
mod categorical;
mod settings;
mod simple;
mod temporal;

pub use builtin::BuiltinEncoder;
pub use categorical::CategoricalEncoder;
pub use simple::{ScalarEncoder, VectorEncoder};
pub use temporal::TemporalEncoder;

#[cfg(test)]
mod tests;

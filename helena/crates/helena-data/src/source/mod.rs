//! Reading source-data files into feature tensors.
//!
//! See `mod.adoc` for the design note: manifest-root path confinement,
//! built-in reader invariants, and the handoff to source encoders.

mod batch;
mod parse;
mod reader;

pub use batch::{read_source_batch, read_source_batch_with};
pub use reader::{BuiltinReader, SourceReader};

#[cfg(test)]
mod tests;

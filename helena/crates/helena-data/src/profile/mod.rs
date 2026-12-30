//! Dataset profiling reports.
//!
//! Profiling describes a loadable dataset before training: durations, source
//! value ranges, shapes, event density, and source/target alignment. The core
//! compute path is deterministic and I/O-free; [`profile_dataset`] is the thin
//! wrapper that reads source tensors first.

mod compute;
mod types;

pub use compute::profile_dataset;
pub use types::{
    AlignmentProfile, DatasetProfile, DurationProfile, EventDensityProfile, ShapeProfile, Summary,
    ValueProfile,
};

#[cfg(test)]
mod tests;

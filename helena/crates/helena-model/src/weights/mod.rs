//! Keyed, self-describing weight serialization for Burn modules.
//!
//! [`save_weights`] and [`load_weights`] persist a module's float parameters in
//! helena's little-endian keyed format (magic `HELW\x00\x02`). Loading derives
//! record, rank, and element limits from the target module before parsing, then
//! requires exact key and dimension coverage against that module.
//!
//! # Format invariant
//!
//! Keys are the decimal visit indices of F32 parameters. The order established
//! by Burn 0.21 is part of the HELW v2 format. Loading requires exact key and
//! dimension coverage. Both reading and writing reject non-F32 leaves.

mod format;
mod io;
mod visit;

pub(crate) use format::WeightParseLimits;
#[cfg(test)]
pub(crate) use io::load_weights_from_bytes;
pub(crate) use io::{encode, load_declared_weights_from_bytes, load_parsed_weights, parse_weights};
pub use io::{load_declared_weights, load_denoiser_weights, load_weights, save_weights};
pub use visit::validate_weight_capacity;
pub(crate) use visit::{checked_weight_bytes, weight_elements};

#[cfg(test)]
mod tests;

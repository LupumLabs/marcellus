//! Exact certificates for the rank-one gyroscopic KYP pencil.
//!
//! The grid and wide witness checkers share rational inputs. The remaining
//! modules certify local growth, compatibility and exclusion bounds.

pub mod collision_gram;
pub mod grid_witness;
pub mod local_exclusion;
pub mod moment_cover;
pub mod rotation;
pub mod terminal_cover;
pub mod trace_support;
pub mod wide_witness;

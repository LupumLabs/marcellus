//! Core ownership, resource-budget, verdict, and canonical framing primitives.
//!
//! This crate defines the cross-domain protocol shared by Navier checkers and
//! owned workflows with zero external dependencies and `no_std` support.
#![forbid(unsafe_code)]
#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod budget;
pub mod frame;
pub mod owner;
pub mod verdict;

pub use budget::{BudgetExceeded, WorkBudget, WorkCharge, WorkMeter, WorkResource, WorkUsage};
#[cfg(feature = "alloc")]
pub use frame::{CanonicalId, FrameWriter};
pub use frame::{FixedCanonicalId, FixedFrameWriter, FrameError, FrameReader};
pub use owner::{CancelReceipt, CommitReceipt, Owner, OwnerCounters, PrepareError, Prepared};
pub use verdict::{Checked, Verdict};

//! MarCI: internal Marcellus ecosystem integration built on [`merci`].
//!
//! `marci` coordinates Marcellus-specific verification, workspace hygiene,
//! capture inventories, and cross-component toolchain pin coherence across
//! `max`, `navier`, and `mhd` in either a unified monorepo checkout or a
//! sibling-checkout layout.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod coherence;
pub mod hygiene;
pub mod inventory;
pub mod layout;
pub mod runner;

pub use coherence::{CoherenceFinding, CoherenceReport, check_coherence};
pub use hygiene::{ComponentHygiene, EcosystemHygieneReport, check_ecosystem_hygiene};
pub use inventory::{ComponentInventory, EcosystemInventory, inspect_ecosystem};
pub use layout::{Component, MarcellusRoot};
pub use runner::{CaptureRunReport, VerifyRunReport, run_component_captures, run_component_verify};

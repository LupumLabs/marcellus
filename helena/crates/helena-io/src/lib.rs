//! The rim's durability vocabulary.
//!
//! Helena's effectful edge, including checkpoint writers, sidecar exporters, and the CLI,
//! shares one set of crash-safe filesystem primitives instead of the three
//! drifting copies that preceded this crate:
//!
//! * [`write_atomic`]: stage into a sibling temp file, fsync, then rename into
//!   place, so a reader never sees a half-written file and the destination's
//!   Unix mode is preserved across the inode swap.
//! * [`read_bounded`] / [`read_json_bounded`]: read a file only up to a caller
//!   supplied byte cap, rejecting an oversized (or non-terminating) file at the
//!   reload trust boundary before its payload is allocated.
//! * [`stage_sibling`] / [`StagedFile`]: the typed two-phase "stage the blob
//!   first, publish the sidecar last" commit ordering, with drop-time cleanup of
//!   an uncommitted stage.
//! * [`lone_filename`] / [`resolve_no_symlink`]: path-confinement guards for
//!   sidecar-referenced filenames (no separators, `..`, absolutes, or symlinks).
//! * [`AnchoredDir`]: descriptor-relative reads rooted in one held directory
//!   identity, with no-follow opens for every component.
//! * [`OwnerExclusiveDir`] / [`StagedDir`]: mutation and publication capabilities
//!   available only after ownership, mode, and ACL checks establish an
//!   owner-exclusive namespace.
//!
//! Per axiom A7 of the refoundation ("total core, effects at the rim"), the pure
//! layers, [`helena`](https://docs.rs/helena) and `helena-dsp`, perform no I/O
//! and therefore never depend on this crate; only the rim does.

#![deny(unsafe_code)]
#![deny(missing_docs)]
#![deny(rustdoc::broken_intra_doc_links)]
#![warn(missing_debug_implementations)]

mod atomic;
mod bounded;
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
mod directory;
#[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
#[path = "directory_unsupported.rs"]
mod directory;
mod error;
mod path;
mod staged;

pub use atomic::write_atomic;
pub use bounded::{read_bounded, read_json_bounded};
pub use directory::{AnchoredDir, AtomicFileWriter, OwnerExclusiveDir, StagedDir, StagedSubdir};
pub use error::{AtomicWriteError, IoError, NamespaceMutationError};
pub use path::{lone_filename, resolve_no_symlink};
pub use staged::{StagedFile, stage_sibling};

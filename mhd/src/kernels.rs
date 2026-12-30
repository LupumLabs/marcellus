//! Internal facade over proof-captured arithmetic and stencil kernels.
//!
//! All 44 Aeneas proof captures in `proofs/capture.toml` pin exact source file paths.
//! Keeping those leaf files in place and routing crate-internal kernel access through
//! this module avoids breaking proof captures during non-breaking modularization.

pub(crate) use crate::transfer_kernel as transfer;

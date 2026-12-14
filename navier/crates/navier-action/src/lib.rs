//! Exact rational dual-arc and primal-path action certificate checkers and
//! untrusted producers for Navier's planar perspective-metric action ledger.
//!
//! Trusted boundary:
//! - [`model`]: validated rational perspective models and canonical identity framing.
//! - [`poly`]: exact univariate rational polynomials on `[0, 1]`.
//! - [`checker`]: exact replay of `DualArc` lower-bound certificates and
//!   `PrimalPath` upper-bound witnesses via `navier_arith::unit_sign`.
//!
//! Untrusted synthesis:
//! - [`producer`]: builds unverified polynomial dual/primal candidates
//!   (`synthesize_*`, Chebyshev fits) for callers to submit to [`checker`], and
//!   provides `certify_raw_*` wrappers that run [`checker`] replay before
//!   returning certified bounds.
//! - [`benchmarks`]: exact calibration instances matching the Lean action ledger.
#![forbid(unsafe_code)]

pub mod benchmarks;
pub mod checker;
pub mod model;
pub mod poly;
pub mod producer;

pub use checker::{
    ActionError, CertifiedBracket, CertifiedLowerBound, CertifiedUpperBound, DualArcCertificate,
    DualArcPiece, DualArcRefusal, PrimalPathWitness, PrimalPiece, PrimalRefusal, SignEvidence,
    SignRefusal, verify_dual_arc, verify_primal_path,
};
pub use model::{ModelError, Point2, RatTerm, SlabModel};
pub use poly::RatPoly;

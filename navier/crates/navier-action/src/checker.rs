//! Trusted exact checkers for `DualArc` lower bounds and `PrimalPath` upper bounds.
//!
//! Every univariate polynomial nonnegativity or positivity obligation is
//! replayed through the Charon/Aeneas-captured `navier_arith::unit_sign` kernel,
//! or equals one that the kernel accepted earlier in the same certificate.
//!
//! Module layout by responsibility:
//! - `sign`: unit-interval sign evidence types, kernel preflight, and replay.
//! - `work`: shared rational/polynomial/model work-metering and preflight helpers.
//! - `dual`: dual-arc lower-bound certificate types and verifier.
//! - `primal`: primal-path upper-bound witness types and verifier.
//! - `bracket`: pairing certified lower and upper bounds into exact brackets.

mod bracket;
mod dual;
mod primal;
mod sign;
mod work;

pub use bracket::{ActionError, CertifiedBracket};
pub use dual::{
    CertifiedLowerBound, DualArcCertificate, DualArcPiece, DualArcRefusal, verify_dual_arc,
};
pub use primal::{
    CertifiedUpperBound, PrimalPathWitness, PrimalPiece, PrimalRefusal, verify_primal_path,
};
pub use sign::{MAX_INPUT_POLY_DEGREE, SignEvidence, SignRefusal};

//! Magnetic helicity on a periodic CT grid.
//!
//! The `cert` feature adds integer mesh replay and reusable workspaces.

mod axial;
mod spatial;
pub use axial::{AxialError, axial_helicity};
pub use spatial::{HelicityError, PeriodicHelicity, periodic_helicity};

/// Maximum per-axis extent for periodic x-fastest cubical-to-Kuhn grids (`2^10`).
pub const MAX_GRID_EXTENT: usize = 1 << 10;
/// Maximum total site count for periodic x-fastest cubical-to-Kuhn grids (`2^20`).
pub const MAX_GRID_SITES: usize = 1 << 20;

#[cfg(any(test, feature = "cert"))]
mod kernel;
#[cfg(any(test, feature = "cert"))]
mod replay;
#[cfg(any(test, feature = "cert"))]
pub use kernel::{
    BoundaryTriangle, BoundedStepLedger, BoundedWall, CHAIN_COEFF_LIMIT, COCHAIN_LIMIT, ChainCsr,
    ChainTerm, ClosedStepLedger, ClosedStepPolicy, CupStepLedger, GRID_COCHAIN_LIMIT,
    HandleBasisWitness, KuhnAuditMode, KuhnBridgeSummary, MAX_BOUNDARY_FACES, MAX_CHAIN_TERMS,
    MAX_EDGES, MAX_FACES, MAX_HANDLE_WORK, MAX_HANDLES, MAX_TETS, MAX_VERTICES, RelativeStepLedger,
    SimplicialFace, SimplicialHelicities, SimplicialMesh, SimplicialReject, SimplicialScratch,
    SimplicialState, SimplicialTet, accumulate_kuhn_pairing_72, audit_kuhn_bridge,
    eval_boundary_skew6, eval_helicities, eval_pairing12, validate_mesh, verify_bounded_step,
    verify_closed_step, verify_cup_step, verify_curl, verify_divergence_free,
    verify_relative_snapshot, verify_relative_step,
};
#[cfg(any(test, feature = "cert"))]
pub use replay::{
    KuhnPairingWorkspace, OwnedHandleWitness, SimplicialHelicityError, SimplicialReplayWorkspace,
    synthesize_handle_witness,
};

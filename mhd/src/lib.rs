//! Magnetohydrodynamics on three-dimensional periodic staggered grids.
//!
//! - The crate root holds the quasi-static Stokes-MHD model described below.
//! - [`eddy`] advances a closed Max circuit with reciprocal inductance and
//!   accounts for source work, magnetic storage, mechanical work and heat.
//! - [`hall_ct`] advances magnetic face flux with implicit midpoint Hall and
//!   resistive steps. [`hall_ct::certify`] checks bounds on those steps.
//! - [`simplicial_helicity`] measures axial and full periodic helicity.
//!
//! # Optional features
//!
//! - `cert` adds integer and rational replay, Hall branch and material checks,
//!   mesh witnesses and the native tangent binder. Conclusions depend on
//!   the supplied premises. Solver acceptance checks always run.
//! - `rlvr` includes `cert` and enables seeded learning tasks and the
//!   `mhd_rlvr` transcript and benchmark CLI.
//!
//! # Quasi-static model
//!
//! [`PeriodicMhd3`] owns a fixed grid and material data. [`MhdState`] borrows
//! that model and advances incompressible Stokes flow in an imposed magnetic
//! field. Each accepted backward-Euler step uses one endpoint current for the
//! Lorentz load and Ohmic heat. [`StepReceipt`] reports cell heat from an equal
//! split of each face's Ohmic energy and measured fluid, electrical and energy
//! diagnostics in SI units.
//!
//! An energy balance checks the discrete step. The default four-point transverse
//! transfer can leave some grid-scale modes magnetically undamped.
//!
//! # Example
//!
//! Start with a uniform x velocity and a magnetic field along y.
//!
//! ```
//! use mhd::case::{Case, grid};
//!
//! let grid = grid([3; 3], [3.0; 3])?;
//! let case = Case::uniform(grid, 2.0, 0.125, 3.0, [0.0, 1.0, 0.0])?;
//! let mut state = case.uniform_state([1.0, 0.0, 0.0], 0.0)?;
//! let receipt = state.advance(0.05, case.limits(), &mut case.budget()?)?;
//! assert_eq!(receipt.step(), 1);
//! assert!(receipt.energy().kinetic_after() < receipt.energy().kinetic_before());
//! assert!(receipt.energy().ohmic_heat() > 0.0);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

// Tests compare the portable functions with the platform ones.
#![cfg_attr(test, allow(clippy::disallowed_methods))]

// The x87 unit rounds to 64 bits and then again to 53, which breaks outward bounds and replay.
#[cfg(all(target_arch = "x86", not(target_feature = "sse2")))]
compile_error!("mhd needs arithmetic that rounds once to binary64: enable SSE2 on 32-bit x86");

mod binary64;
mod energy;
mod error;
// The proof suites select checker tests from the default lib test harness.
#[cfg(any(test, feature = "cert"))]
pub(crate) mod exact_limbs;
pub(crate) mod kernels;
mod periodic;
pub(crate) mod portable;
pub(crate) mod sha256;
mod transfer;
mod transfer_kernel;

pub mod case;
#[cfg(any(test, feature = "cert"))]
pub mod cert;
#[cfg(any(test, feature = "cert"))]
pub mod certs;
pub mod eddy;
pub mod experiment;
pub mod hall_ct;
pub mod io;
#[cfg(any(test, feature = "cert"))]
pub mod outward_log;
#[cfg(any(test, feature = "cert"))]
pub mod replay;
#[cfg(feature = "rlvr")]
pub mod rlvr;
#[cfg(any(test, feature = "cert"))]
pub mod signed_current_replay;
pub mod simplicial_helicity;

pub use energy::EnergyLedger;
pub use error::{ArithmeticStage, EnergyCheck, Error};
/// Native types for custom grids, solver policies and circuit windings.
///
/// [`case::grid`] and [`StepLimits::for_grid`] cover ordinary periodic runs.
/// [`eddy::EddyModel::new`] accepts an [`interop::Circuit`] built from Max faces.
/// [`StepReceipt::electric`] borrows the native potential solution.
pub mod interop {
    pub use max::{
        Axis, Circuit, Error as CircuitError, Face, Limits as CircuitLimits, Node,
        PotentialSolution, SolveError, SolveOptions,
    };
    pub use navier::cartesian::{
        Axis3, Grid3, Grid3Error, GridLimits, Stokes3Cancellation, Stokes3Error, Stokes3Limits,
        Stokes3Quantity,
    };
}

#[cfg(feature = "rlvr")]
use interop::Stokes3Quantity;
use interop::{
    Axis3, Grid3, Grid3Error, GridLimits, SolveOptions, Stokes3Cancellation, Stokes3Error,
    Stokes3Limits,
};
#[cfg(any(test, feature = "cert"))]
pub use periodic::ReplayStepError;
pub use periodic::{
    CheckpointError, CouplingError, CouplingWorkspace, MhdCheckpoint, MhdState, OwnedMhdState,
    OwnedStepReceipt, PeriodicMhd3, QuasiStaticWorkspace, StepBudget, StepLimits, StepReceipt,
};
pub use transfer::TransverseTransfer;

fn filled<T: Clone>(len: usize, value: T) -> Result<Vec<T>, Error> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| Error::Allocation)?;
    result.resize(len, value);
    Ok(result)
}

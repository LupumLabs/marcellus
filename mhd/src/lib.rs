//! Quasi-static magnetohydrodynamics on a three-dimensional periodic MAC grid.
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
//! use std::num::NonZeroU32;
//!
//! use mhd::{
//!     Axis3, Grid3, GridLimits, PeriodicMhd3, SolveOptions, StepBudget,
//!     StepLimits, Stokes3Limits,
//! };
//!
//! let grid = Grid3::new([3; 3], [3.0; 3], GridLimits { cells: 27, faces: 81 })?;
//! let velocity = grid.faces()
//!     .map(|face| if face.axis() == Axis3::X { 1.0 } else { 0.0 })
//!     .collect();
//! let model = PeriodicMhd3::new(grid, 2.0, 0.125, &[3.0; 81], [0.0, 1.0, 0.0])?;
//! let limits = StepLimits {
//!     fluid: Stokes3Limits {
//!         workspace_values: 100_000,
//!         momentum: 1e-12,
//!         divergence: 1e-12,
//!         velocity_imaginary: 1e-12,
//!         pressure_imaginary: 1e-12,
//!         work_balance: 1e-9,
//!     },
//!     electric: SolveOptions { tolerance_amperes: 1e-12, max_iterations: 200 },
//!     coupling_iterations: NonZeroU32::new(40).unwrap(),
//!     energy_joules: 1e-9,
//! };
//! let mut state = model.state(velocity, 0.0, limits.fluid.divergence)?;
//! let receipt = state.advance(0.05, limits, &mut StepBudget::new(1_000_000))?;
//! assert_eq!(receipt.step, 1);
//! assert!(receipt.energy.kinetic_after < receipt.energy.kinetic_before);
//! assert!(receipt.energy.ohmic_heat > 0.0);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod binary64;
mod energy;
mod error;
pub(crate) mod exact_limbs;
mod periodic;
pub(crate) mod sha256;
mod transfer;
mod transfer_kernel;

pub mod certs;
pub mod hall_ct;
pub mod outward_log;
pub mod replay;
pub mod rlvr;
pub mod signed_current_replay;
pub mod simplicial_helicity;

pub use energy::EnergyLedger;
pub use error::{ArithmeticStage, EnergyCheck, Error};
pub use max::{Error as CircuitError, PotentialSolution, SolveError, SolveOptions};
pub use navier::cartesian::{
    Axis3, Grid3, Grid3Error, GridLimits, Stokes3Cancellation, Stokes3Error, Stokes3Limits,
    Stokes3Quantity,
};
pub use periodic::{
    CheckpointError, CouplingError, CouplingWorkspace, MAX_COUPLING_DEPTH, MhdCheckpoint, MhdState,
    OwnedMhdState, OwnedStepReceipt, PeriodicMhd3, ReplayStepError, StepBudget, StepLimits,
    StepReceipt,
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

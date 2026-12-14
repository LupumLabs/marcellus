//! Denominator-free thermal backward-Euler replay and widened `U256` Braginskii tensor
//! verification.
//!
//! All core checks live in [`kernel`], written in a pure safe `#![no_std]` subset
//! compatible with Charon/Aeneas extraction (explicit `while` loops, zero closures,
//! zero integer divisions, total overflow rejection). [`ThermalReplayWorkspace`]
//! owns the reusable `16 * n` byte nodal balance buffer so repeated verification
//! calls perform zero heap allocations.

pub mod kernel;

#[cfg(test)]
mod tests;

use std::{error::Error, fmt};

pub use kernel::{
    BraginskiiTensorSpec, COEFF_LIMIT, EXPANDED_B_LIMIT, EXPANDED_H_LIMIT, FACTOR_B_LIMIT,
    FACTOR_H_LIMIT, HEAT_LIMIT, MAX_BRAGINSKII_ANISOTROPY, MAX_BRAGINSKII_ASPECT,
    MAX_BRAGINSKII_OFFSET, MAX_EDGES, MAX_ENTROPY_FRAC_BITS, MAX_NODES, STATE_LIMIT,
    ThermalFluxEdge, ThermalGraphEdge, ThermalReject, U256, verify_braginskii_expanded_u256,
    verify_braginskii_factor_dag_u256, verify_thermal_entropy_u256, verify_thermal_flux,
    verify_thermal_scalar_barrier,
};

/// Domain error returned by [`ThermalReplayWorkspace`] allocation or verification calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThermalReplayError {
    /// Requested node count was zero or exceeded [`MAX_NODES`].
    InvalidNodeCount(usize),
    /// Fallible scratch allocation failed.
    Allocation,
    /// Tier-1 kernel rejected the supplied witness.
    Rejected(ThermalReject),
}

impl fmt::Display for ThermalReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidNodeCount(n) => {
                write!(f, "node count {n} must lie in 1..={MAX_NODES}")
            }
            Self::Allocation => f.write_str("thermal replay scratch allocation failed"),
            Self::Rejected(code) => write!(f, "thermal replay witness rejected: {code:?}"),
        }
    }
}

impl Error for ThermalReplayError {}

impl From<ThermalReject> for ThermalReplayError {
    fn from(value: ThermalReject) -> Self {
        Self::Rejected(value)
    }
}

/// Reusable `16 * n` byte nodal scratch buffer for zero-allocation thermal replay.
#[derive(Clone, Debug)]
pub struct ThermalReplayWorkspace {
    balance: Vec<i128>,
}

impl ThermalReplayWorkspace {
    /// Allocate a workspace sized for `nodes` thermal cells using fallible reservation.
    pub fn new(nodes: usize) -> Result<Self, ThermalReplayError> {
        if nodes == 0 || nodes > MAX_NODES {
            return Err(ThermalReplayError::InvalidNodeCount(nodes));
        }
        let mut balance = Vec::new();
        balance
            .try_reserve_exact(nodes)
            .map_err(|_| ThermalReplayError::Allocation)?;
        balance.resize(nodes, 0);
        Ok(Self { balance })
    }

    /// Maximum node count supported by this workspace without reallocation.
    pub const fn capacity(&self) -> usize {
        self.balance.len()
    }

    /// Verify an antisymmetric downhill flux-form thermal BE witness without allocating.
    pub fn verify_flux(
        &mut self,
        capacities: &[u64],
        input: &[u64],
        output: &[u64],
        edges: &[ThermalFluxEdge],
    ) -> Result<(), ThermalReplayError> {
        verify_thermal_flux(capacities, input, output, edges, &mut self.balance)?;
        Ok(())
    }

    /// Verify a scalar M-matrix `epsilon`-residual barrier without allocating.
    pub fn verify_scalar_barrier(
        &mut self,
        capacities: &[u64],
        input: &[u64],
        candidate: &[u64],
        edges: &[ThermalGraphEdge],
        eps_num: u64,
        eps_den: u64,
    ) -> Result<(), ThermalReplayError> {
        verify_thermal_scalar_barrier(
            capacities,
            input,
            candidate,
            edges,
            eps_num,
            eps_den,
            &mut self.balance,
        )?;
        Ok(())
    }

    /// Verify a logarithm-free `U256` discrete Boltzmann entropy margin without allocating.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_entropy_u256(
        &mut self,
        capacities: &[u64],
        input: &[u64],
        candidate: &[u64],
        edges: &[ThermalGraphEdge],
        frac_bits: u32,
        temporal_lowers: &[u128],
        spatial_lowers: &[u128],
        residual_uppers: &[u128],
    ) -> Result<u128, ThermalReplayError> {
        Ok(verify_thermal_entropy_u256(
            capacities,
            input,
            candidate,
            edges,
            frac_bits,
            temporal_lowers,
            spatial_lowers,
            residual_uppers,
            &mut self.balance,
        )?)
    }
}

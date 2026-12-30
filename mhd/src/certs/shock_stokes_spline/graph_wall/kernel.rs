//! Pure safe `core`-only Tier-1 kernels for graph-order certification,
//! nonlocal conducting-subshock entropy cuts, closed-domain 2T endpoint
//! total-entropy replay, and exact 1D positive-mass conducting-wall closures.
//!
//! Designed as a `core`-only source module for Charon/Aeneas extraction (no
//! `std` items, zero heap allocations, explicit `while` loops, zero closures,
//! zero `?`, zero floats, and zero 128-bit integer division intrinsics).

#![allow(clippy::question_mark, clippy::manual_abs_diff)]

use crate::exact_limbs::{
    u256_add, u256_from_u128, u256_le, u256_mul_u64, u256_mul_u128, u256_shl_checked, u256_sub,
};
use crate::outward_log::kernel::U256;

mod entropy_2t;
mod graph_order;
mod nonlocal_cut;
mod two_temp_shock;
mod wall_work;

pub use entropy_2t::{
    EntropyStepVerdict, TwoTempCellState, TwoTempEntropySummary, verify_2t_closed_entropy_step,
};
pub use graph_order::{
    GraphBoundaryMode, GraphOrderSummary, WeightedGraphEdge, verify_graph_all_step_monotone,
    verify_homogeneous_chain_monotone, verify_profile_order_from_residual_barrier,
};
pub use nonlocal_cut::{
    NonlocalCutParams, NonlocalCutSummary, NonlocalCutVerdict, OrientedHeatEdge,
    verify_nonlocal_subshock_cut,
};
pub use two_temp_shock::{
    CurvedWedgeGateParams, CurvedWedgeVerdict, PairwiseThermalStepParams, SonicObstructionParams,
    SonicObstructionVerdict, verify_2t_pairwise_thermal_entropy_step,
    verify_2t_sonic_obstruction_all_lambda, verify_curved_wedge_real_root_gate,
};
pub use wall_work::{
    NativeSlabWallAudit, WallWorkSummary, audit_1d_native_slab_wall_defect,
    verify_1d_wall_sbp_work, verify_1d_wall_staggered_work,
};
/// Maximum node count for exact cumulative-tail Metzler graph-order verification (`O(n * |E| + n^2)`).
pub const MAX_ORDER_NODES: usize = 256;

/// Maximum undirected edge count for graph-order verification.
pub const MAX_ORDER_EDGES: usize = 4_096;

/// Maximum positive capacity or nonnegative edge weight (`2^48`) in graph-order checks.
pub const MAX_WEIGHT_CAP: u64 = 1_u64 << 48;

/// Maximum node count in a nonlocal conducting-subshock cut.
pub const MAX_CUT_NODES: usize = 4_096;

/// Maximum undirected edge count in a nonlocal conducting-subshock cut.
pub const MAX_CUT_EDGES: usize = 4_096;

/// Inclusive upper bound (`2^18`) on `t_star_*`, `eps_*`, `|source_num|`, `source_den`,
/// `mass_flux_*`, and `|heat|` in [`verify_nonlocal_subshock_cut`](super::verify_nonlocal_subshock_cut) so exact `I256` comparisons
/// never overflow even at `Bits128`. Compression arguments `r_sub_num` and `r_sub_den` are
/// instead bounded strictly below [`crate::outward_log::ARG_CAP`].
pub const CUT_PARAM_CAP: u64 = 1_u64 << 18;

/// Maximum cell count in closed-domain 2T total-entropy verification.
pub const MAX_ENTROPY_CELLS: usize = 4_096;

/// Inclusive upper bound (`2^28`) on positive cell geometry/state fields (`volume`, `rho`, `t_i`,
/// `t_e`) in [`verify_2t_closed_entropy_step`](super::verify_2t_closed_entropy_step) so `3 * rho * t_i` fits below [`EOS_SIGNED_CAP`].
pub const ENTROPY_STATE_CAP: u64 = 1_u64 << 28;

/// Inclusive upper bound (`2^58`) on signed momentum components and energy quantities in EOS checks.
pub const EOS_SIGNED_CAP: i64 = 1_i64 << 58;

/// Maximum node count in 1D conducting-wall closure and slab-defect audits.
pub const MAX_WALL_NODES: usize = 4_096;

/// Inclusive upper bound (`2^50`) on signed 1D wall field and velocity entries.
pub const WALL_FIELD_CAP: i64 = 1_i64 << 50;

/// Fail-closed rejection reason shared across `graph_wall_cert` Tier-1 kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertReject {
    /// Input slice length or dimension was invalid, empty, or exceeded a static work cap.
    Shape,
    /// A required strictly positive or nonnegative domain precondition failed.
    Domain,
    /// An edge list was unsorted, had self-loops, out-of-range endpoints, or duplicate edges.
    BadEdgeOrder,
    /// A graph violated the Metzler cumulative-tail ordering inequalities or homogeneous decay.
    OrderViolated,
    /// A residual-barrier gap failed to guarantee monotone order.
    BarrierGapInsufficient,
    /// Closed-domain total mass conservation or cross-multiplied EOS identity failed.
    ConservationFailed,
    /// A 1D conducting-wall boundary condition, force, magnetic rate, or work identity failed.
    WallIdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

/// Exact signed 256-bit integer with canonical zero (`mag == [0; 4] => !neg`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct I256 {
    neg: bool,
    mag: U256,
}

impl I256 {
    /// Exact additive identity `0`.
    pub const ZERO: Self = Self {
        neg: false,
        mag: [0; 4],
    };

    /// True iff this integer equals `0`.
    pub const fn is_zero(self) -> bool {
        self.mag[0] == 0 && self.mag[1] == 0 && self.mag[2] == 0 && self.mag[3] == 0
    }

    /// True iff this integer is strictly negative (`< 0`).
    pub const fn is_negative(self) -> bool {
        self.neg
    }

    /// Unsigned 256-bit magnitude `|self|`.
    pub const fn mag(self) -> U256 {
        self.mag
    }

    /// Construct from a signed `i128`.
    pub const fn from_i128(v: i128) -> Self {
        Self {
            neg: v < 0,
            mag: u256_from_u128(v.unsigned_abs()),
        }
    }

    /// Construct from an unsigned `U256` and sign flag (canonicalizing zero).
    pub const fn from_parts(neg: bool, mag: U256) -> Self {
        let z = mag[0] == 0 && mag[1] == 0 && mag[2] == 0 && mag[3] == 0;
        Self {
            neg: if z { false } else { neg },
            mag,
        }
    }

    /// Exact negation `-self`.
    pub const fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag,
            }
        }
    }

    /// Checked exact addition `self + rhs`.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.neg == rhs.neg {
            let Some(mag) = u256_add(self.mag, rhs.mag) else {
                return None;
            };
            return Some(Self::from_parts(self.neg, mag));
        }
        if u256_le(rhs.mag, self.mag) {
            let Some(mag) = u256_sub(self.mag, rhs.mag) else {
                return None;
            };
            Some(Self::from_parts(self.neg, mag))
        } else {
            let Some(mag) = u256_sub(rhs.mag, self.mag) else {
                return None;
            };
            Some(Self::from_parts(rhs.neg, mag))
        }
    }

    /// Checked exact subtraction `self - rhs`.
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        self.checked_add(rhs.neg())
    }

    /// Checked exact product `self * rhs` with a signed `i64`.
    pub const fn checked_mul_i64(self, rhs: i64) -> Option<Self> {
        if rhs == 0 || self.is_zero() {
            return Some(Self::ZERO);
        }
        let Some(mag) = u256_mul_u64(self.mag, rhs.unsigned_abs()) else {
            return None;
        };
        Some(Self::from_parts(self.neg ^ (rhs < 0), mag))
    }

    /// Checked exact product `self * rhs` with an unsigned `u128`.
    pub const fn checked_mul_u128(self, rhs: u128) -> Option<Self> {
        if rhs == 0 || self.is_zero() {
            return Some(Self::ZERO);
        }
        let Some(mag) = u256_mul_u128(self.mag, rhs) else {
            return None;
        };
        Some(Self::from_parts(self.neg, mag))
    }

    /// Checked exact left shift `self * 2^shift_bits`.
    pub const fn checked_shl(self, shift_bits: u32) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let Some(mag) = u256_shl_checked(self.mag, shift_bits) else {
            return None;
        };
        Some(Self::from_parts(self.neg, mag))
    }

    /// Exact signed comparison `self <= rhs`.
    pub const fn le(self, rhs: Self) -> bool {
        if self.neg && !rhs.neg {
            true
        } else if !self.neg && rhs.neg {
            false
        } else if self.neg {
            u256_le(rhs.mag, self.mag)
        } else {
            u256_le(self.mag, rhs.mag)
        }
    }

    /// Exact signed comparison `self < rhs`.
    pub const fn lt(self, rhs: Self) -> bool {
        !rhs.le(self)
    }
}

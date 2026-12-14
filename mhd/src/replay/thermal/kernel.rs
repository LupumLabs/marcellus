//! Pure safe Charon/Aeneas-compatible Tier-1 kernels for denominator-free thermal
//! backward-Euler replay, M-matrix residual barriers, logarithm-free `U256` entropy
//! margins, and widened `U256` Braginskii tensor verification.
//!
//! All loops are explicit `while` loops, all error propagation uses explicit `match`
//! or `let ... else` without closures or `?`, and no integer division or panicking
//! arithmetic appears anywhere in the kernel.

// Keep Option/Result control flow and integer abs_diff explicit for Charon/Aeneas extraction.
#![allow(clippy::question_mark, clippy::manual_abs_diff)]

mod braginskii;
mod flux_entropy;

pub use braginskii::{
    BraginskiiTensorSpec, verify_braginskii_expanded_u256, verify_braginskii_factor_dag_u256,
};
pub use flux_entropy::{
    ThermalFluxEdge, ThermalGraphEdge, verify_thermal_entropy_u256, verify_thermal_flux,
    verify_thermal_scalar_barrier,
};

/// Maximum supported node count (`2^20`).
pub const MAX_NODES: usize = 1 << 20;
/// Maximum supported undirected simple edge count (`2^23`).
pub const MAX_EDGES: usize = 1 << 23;
/// Strict upper cap on positive integer temperatures (`2^42`).
pub const STATE_LIMIT: u64 = 1_u64 << 42;
/// Strict upper cap on heat capacities and conductances (`2^32`).
pub const COEFF_LIMIT: u64 = 1_u64 << 32;
/// Strict upper cap on edge heat transfers and constitutive tolerances (`2^76`).
pub const HEAT_LIMIT: i128 = 1_i128 << 76;
/// Maximum supported dyadic fractional precision for `U256` entropy checks (`2^32`).
pub const MAX_ENTROPY_FRAC_BITS: u32 = 32;
/// Maximum supported stencil offset magnitude in the 11-edge Braginskii graph (`8001`).
pub const MAX_BRAGINSKII_OFFSET: i64 = 8001;
/// Maximum anisotropy ratio `kl / kp` in the Braginskii tensor profile (`10^6`).
pub const MAX_BRAGINSKII_ANISOTROPY: u64 = 1_000_000;
/// Maximum cell aspect ratio `h_max / h_min` in the Braginskii tensor profile (`16`).
pub const MAX_BRAGINSKII_ASPECT: u64 = 16;
/// Strict upper cap on field coordinates in the `20/8` expanded tensor profile (`2^20`).
pub const EXPANDED_B_LIMIT: i64 = 1_i64 << 20;
/// Strict upper cap on cell lengths in the `20/8` expanded tensor profile (`2^8`).
pub const EXPANDED_H_LIMIT: u64 = 1_u64 << 8;
/// Strict upper cap on field coordinates in the `48/24` factor-DAG tensor profile (`2^48`).
pub const FACTOR_B_LIMIT: i64 = 1_i64 << 48;
/// Strict upper cap on cell lengths in the `48/24` factor-DAG tensor profile (`2^24`).
pub const FACTOR_H_LIMIT: u64 = 1_u64 << 24;

/// Unsigned 256-bit integer stored as `(hi, lo)` `u128` words for division-free
/// checked arithmetic with total overflow rejection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct U256 {
    /// Upper 128 bits (`value / 2^128`).
    pub hi: u128,
    /// Lower 128 bits (`value mod 2^128`).
    pub lo: u128,
}

impl U256 {
    /// Additive identity `0`.
    pub const ZERO: Self = Self { hi: 0, lo: 0 };
    /// Multiplicative identity `1`.
    pub const ONE: Self = Self { hi: 0, lo: 1 };

    /// Construct a `U256` from a `u128` value.
    pub const fn from_u128(lo: u128) -> Self {
        Self { hi: 0, lo }
    }

    /// Return `true` iff `self <= rhs`.
    pub const fn le(self, rhs: Self) -> bool {
        self.hi < rhs.hi || (self.hi == rhs.hi && self.lo <= rhs.lo)
    }

    /// Exact checked addition returning `None` on overflow past `2^256 - 1`.
    #[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let lo = self.lo.wrapping_add(rhs.lo);
        let carry = if lo < self.lo { 1_u128 } else { 0_u128 };
        let Some(hi0) = self.hi.checked_add(rhs.hi) else {
            return None;
        };
        let Some(hi) = hi0.checked_add(carry) else {
            return None;
        };
        Some(Self { hi, lo })
    }

    /// Exact checked subtraction returning `None` if `self < rhs`.
    #[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        let borrow = if self.lo < rhs.lo { 1_u128 } else { 0_u128 };
        let lo = self.lo.wrapping_sub(rhs.lo);
        let Some(hi0) = self.hi.checked_sub(rhs.hi) else {
            return None;
        };
        let Some(hi) = hi0.checked_sub(borrow) else {
            return None;
        };
        Some(Self { hi, lo })
    }

    /// Exact full 128x128 -> 256-bit unsigned product (cannot overflow).
    pub const fn mul_u128(a: u128, b: u128) -> Self {
        const MASK: u128 = 0xFFFF_FFFF_FFFF_FFFF;
        let a_lo = a & MASK;
        let a_hi = a >> 64;
        let b_lo = b & MASK;
        let b_hi = b >> 64;
        let ll = a_lo * b_lo;
        let lh = a_lo * b_hi;
        let hl = a_hi * b_lo;
        let hh = a_hi * b_hi;
        let middle = (ll >> 64) + (lh & MASK) + (hl & MASK);
        let lo = (ll & MASK) | ((middle & MASK) << 64);
        let hi = hh + (lh >> 64) + (hl >> 64) + (middle >> 64);
        Self { hi, lo }
    }

    /// Exact checked 256x256 -> 256-bit product returning `None` on overflow past `2^256 - 1`.
    #[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.hi != 0 && rhs.hi != 0 {
            return None;
        }
        let p_ll = Self::mul_u128(self.lo, rhs.lo);
        let p_hl = Self::mul_u128(self.hi, rhs.lo);
        let p_lh = Self::mul_u128(self.lo, rhs.hi);
        if p_hl.hi != 0 || p_lh.hi != 0 {
            return None;
        }
        let Some(hi0) = p_ll.hi.checked_add(p_hl.lo) else {
            return None;
        };
        let Some(hi) = hi0.checked_add(p_lh.lo) else {
            return None;
        };
        Some(Self { hi, lo: p_ll.lo })
    }

    /// Checked left shift by `bits <= 64`, returning `None` if any shifted-out bit is nonzero.
    pub const fn checked_shl_small(self, bits: u32) -> Option<Self> {
        if bits == 0 {
            return Some(self);
        }
        if bits > 64 {
            return None;
        }
        let inv = 128 - bits;
        if (self.hi >> inv) != 0 {
            return None;
        }
        let hi = (self.hi << bits) | (self.lo >> inv);
        let lo = self.lo << bits;
        Some(Self { hi, lo })
    }
}

/// Total rejection code returned by Tier-1 thermal and Braginskii kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThermalReject {
    /// Node slice was empty.
    EmptyProblem,
    /// Input or witness slices did not have matching lengths.
    SliceLengthMismatch,
    /// Node count exceeded [`MAX_NODES`].
    NodeCapExceeded,
    /// Edge count exceeded [`MAX_EDGES`].
    EdgeCapExceeded,
    /// Caller-supplied nodal scratch slice had fewer than `n` slots.
    ScratchTooSmall,
    /// Heat capacity at node `index` was zero.
    NonPositiveCapacity(usize),
    /// Input temperature at node `index` was zero.
    NonPositiveInput(usize),
    /// Candidate or output temperature at node `index` was zero.
    NonPositiveOutput(usize),
    /// Capacity at node `index` reached or exceeded [`COEFF_LIMIT`].
    CapacityCapExceeded(usize),
    /// Temperature at node `index` reached or exceeded [`STATE_LIMIT`].
    StateCapExceeded(usize),
    /// Edge `index` violated `i < j`.
    InvalidEdgeOrder(usize),
    /// Edge `index` referenced a node index `>= n`.
    InvalidNodeIndex(usize),
    /// Edge `index` was a duplicate or not strictly lexicographically sorted after `index - 1`.
    DuplicateOrUnsortedEdge(usize),
    /// Conductance at edge `index` reached or exceeded [`COEFF_LIMIT`].
    ConductanceCapExceeded(usize),
    /// Edge heat transfer at edge `index` reached or exceeded [`HEAT_LIMIT`].
    HeatCapExceeded(usize),
    /// Edge tolerance at edge `index` reached or exceeded [`HEAT_LIMIT`].
    ToleranceCapExceeded(usize),
    /// Edge `index` had zero conductance but nonzero heat transfer.
    ZeroConductanceNonzeroHeat(usize),
    /// Edge `index` violated the downhill inequality `(x_i - x_j) * H_{ij} >= 0`.
    UphillHeatFlow(usize),
    /// Edge `index` violated constitutive fidelity `|H_{ij} - g_{ij}(x_i - x_j)| <= tol_{ij}`.
    ConstitutiveToleranceExceeded(usize),
    /// Node `index` had nonzero nodal heat balance `c_i(x_i - y_i) + sum_j H_{ij} != 0`.
    BalanceViolation(usize),
    /// Scalar barrier denominator `eps_den` was zero.
    ZeroBarrierDenominator,
    /// Residual exceeded barrier at node `index`.
    BarrierViolation(usize),
    /// Dyadic fractional precision exceeded [`MAX_ENTROPY_FRAC_BITS`].
    InvalidPrecision,
    /// Witnessed temporal Bregman lower bound failed at node `index`.
    TemporalEntropyWitnessInvalid(usize),
    /// Witnessed spatial conductive entropy lower bound failed at edge `index`.
    SpatialEntropyWitnessInvalid(usize),
    /// Witnessed negative-residual upper bound failed at node `index`.
    ResidualEntropyWitnessInvalid(usize),
    /// Total certified entropy lower bound fell below total negative-residual upper bound.
    EntropyMarginViolation,
    /// Braginskii tensor input failed static parameter, floor, or aspect bounds.
    BraginskiiSpecInvalid,
    /// Braginskii tensor 6-moment or axis positivity check failed.
    BraginskiiMomentViolation,
    /// Checked integer arithmetic reached its bit-width bound.
    ArithmeticLimit,
}

#[allow(clippy::question_mark)] // Keep Option control flow explicit for Charon/Aeneas extraction.
pub(super) const fn abs_i128_u128(value: i128) -> Option<u128> {
    if value < 0 {
        let Some(pos) = 0_i128.checked_sub(value) else {
            return None;
        };
        Some(pos as u128)
    } else {
        Some(value as u128)
    }
}

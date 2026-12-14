//! Exact Tier-1 verification for low-rank accretive repair, two-sided
//! Woodbury-Schur singular-value bounds, and complex Bloch block inverses.
//!
//! Wraps the `core`-only Charon/Aeneas-ready [`kernel`] source module (no `std`
//! items, zero heap allocations, explicit `while` loops, zero closures, zero
//! floats, and zero 128-bit integer division intrinsics) with typed domain
//! errors ([`RepairError`]) and sealed verification receipts.
//!
//! All fixed-point values use signed F44 units (`value = raw / 2^44`). Unlike
//! hardcoded benchmark drivers, all operator parameters (`m_lower`, `beta`,
//! `gamma_lower`, block dimension, and defect tolerances) are explicit inputs
//! validated at the boundary.

use thiserror::Error;

pub mod kernel;

pub use kernel::{
    BasisShiftOutcome, BasisShiftSummary, BlochBlockOutcome, BlochBlockSummary, ComplexInterval,
    DenseWoodburyOutcome, DenseWoodburySummary, ENDPOINT_CAP, FRAC_BITS, Interval, MAX_BLOCH_DIM,
    MAX_DENSE_DIM, MAX_GRAM_OPS, ONE_F44, PerturbationTubeSummary, RepairReject, U256,
    WoodburyCertificateInput, WoodburyCertificateSummary, WoodburyOutcome,
};

/// Typed domain error returned by [`crate::replay::accretive_repair`] verification entry points.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum RepairError {
    /// Invalid interval ordering, dimensions, or slice length mismatch.
    #[error("invalid accretive-repair shape, ordering, or slice length")]
    Shape,
    /// An endpoint, matrix entry, or parameter violated its static cap or sign domain.
    #[error("accretive-repair parameter or endpoint violated static cap or sign domain")]
    Cap,
    /// Checked integer arithmetic overflowed fixed-width capacity.
    #[error("checked integer arithmetic overflow in accretive-repair kernel")]
    Overflow,
    /// Attempted square root of an interval with negative lower endpoint.
    #[error("square root of interval with negative lower endpoint")]
    NegativeSqrt,
    /// Reciprocal enclosure check failed (`0` in divisor or outward product mismatch).
    #[error("reciprocal enclosure check failed")]
    ReciprocalMismatch,
    /// Accretivity or Woodbury contraction margin was nonpositive.
    #[error("accretivity or Woodbury contraction margin failed")]
    MarginFailed,
    /// Target singular-value lower bound `gamma_lower` exceeded the verified bound.
    #[error("target singular-value lower bound exceeded verified bound")]
    BoundFailed,
    /// Bloch defect exceeded `theta_max` (or `theta_max >= 1`).
    #[error("Bloch inverse defect exceeded allowed threshold")]
    DefectExceeded,
    /// Perturbation tube `[gamma_0 - delta, beta_0 + delta]` collapsed.
    #[error("perturbation tube lower bound collapsed to <= 0")]
    TubeFailed,
}

impl From<RepairReject> for RepairError {
    fn from(reject: RepairReject) -> Self {
        match reject {
            RepairReject::Shape => Self::Shape,
            RepairReject::Cap => Self::Cap,
            RepairReject::Overflow => Self::Overflow,
            RepairReject::NegativeSqrt => Self::NegativeSqrt,
            RepairReject::ReciprocalMismatch => Self::ReciprocalMismatch,
            RepairReject::MarginFailed => Self::MarginFailed,
            RepairReject::BoundFailed => Self::BoundFailed,
            RepairReject::DefectExceeded => Self::DefectExceeded,
            RepairReject::TubeFailed => Self::TubeFailed,
        }
    }
}

/// Sealed conditional Tier-1 receipt for scalar quantized-basis accretivity shift arithmetic.
///
/// The accretivity conclusion
/// `Sym(A_tilde + (assumed_beta_f44() / 2^44) U U^T) >= (summary().sym_b_lower_f44 / 2^44) * I`
/// is conditional on the caller's separate proofs that `||Q_0||_2 <= 1`,
/// `||U - Q_0||_2 <= assumed_delta_u_f44() / 2^44`, and
/// `Sym(A_tilde + (assumed_beta_f44() / 2^44) Q_0 Q_0^T) >= (assumed_sym_ideal_lower_f44() / 2^44) * I`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BasisShiftReceipt {
    assumed_delta_u_f44: i64,
    assumed_beta_f44: i64,
    assumed_sym_ideal_lower_f44: i64,
    summary: BasisShiftSummary,
}

impl BasisShiftReceipt {
    /// Caller-supplied basis quantization error bound `delta_u` in F44 units.
    pub const fn assumed_delta_u_f44(&self) -> i64 {
        self.assumed_delta_u_f44
    }

    /// Caller-supplied rank-repair weight `beta` in F44 units.
    pub const fn assumed_beta_f44(&self) -> i64 {
        self.assumed_beta_f44
    }

    /// Caller-supplied ideal accretivity lower bound on `Sym(A_tilde + beta Q_0 Q_0^T)` in F44.
    pub const fn assumed_sym_ideal_lower_f44(&self) -> i64 {
        self.assumed_sym_ideal_lower_f44
    }

    /// Conditional basis norm upper bound, projector shift upper bound, and `Sym(B)` lower bound.
    pub const fn summary(&self) -> BasisShiftSummary {
        self.summary
    }
}

/// Sealed conditional Tier-1 receipt certifying the two-sided symmetric rank-repair
/// Woodbury-Schur inequality given caller-supplied accretivity, norm, and residual bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WoodburyReceipt {
    input: WoodburyCertificateInput,
    summary: WoodburyCertificateSummary,
}

impl WoodburyReceipt {
    /// Verified certificate inputs (including assumed `m_lower_f44`) bound to this receipt.
    pub const fn input(&self) -> WoodburyCertificateInput {
        self.input
    }

    /// Conditional singular-value lower bound and exact `2^-176` cleared contraction margin.
    pub const fn summary(&self) -> WoodburyCertificateSummary {
        self.summary
    }
}

/// Sealed conditional Tier-1 receipt for a dense two-sided Woodbury-Schur witness.
///
/// Binds via immutable borrows to the exact verified `a_tilde_row_major` and `u_cols` slices so a
/// caller matching a separate accretivity proof can confirm it applies to the same matrices.
/// Unconditionally certifies all witness Gram norms (`U`, `Y`, `Z`, `T`), solve residuals
/// (`U - B Y`, `U - B^T Z`), and coarse defect (`I_r - T (I_r - (beta_f44() / 2^44) U^T Y)`).
/// The final singular-value lower bound
/// `summary().cert.gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` is conditional on the
/// caller's separate accretivity proof
/// `Sym(A_tilde + (beta_f44() / 2^44) U U^T) >= (assumed_m_lower_f44() / 2^44) * I`
/// for the bound `a_tilde_row_major()` and `u_cols()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DenseWoodburyReceipt<'a> {
    dim: usize,
    rank: usize,
    a_tilde_row_major: &'a [i64],
    u_cols: &'a [i64],
    summary: DenseWoodburySummary,
}

impl<'a> DenseWoodburyReceipt<'a> {
    /// Matrix dimension `dim`.
    pub const fn dim(&self) -> usize {
        self.dim
    }

    /// Repair rank `rank`.
    pub const fn rank(&self) -> usize {
        self.rank
    }

    /// Exact row-major `dim x dim` F44 matrix `A_tilde` bound to this receipt.
    pub const fn a_tilde_row_major(&self) -> &'a [i64] {
        self.a_tilde_row_major
    }

    /// Exact column-major `dim x rank` F44 basis `U` bound to this receipt.
    pub const fn u_cols(&self) -> &'a [i64] {
        self.u_cols
    }

    /// Assumed positive accretivity lower bound `m_lower` on `Sym(A_tilde + beta U U^T)` in F44.
    pub const fn assumed_m_lower_f44(&self) -> i64 {
        self.summary.assumed_m_lower_f44
    }

    /// Nonnegative rank-repair weight `beta` in F44 units.
    pub const fn beta_f44(&self) -> i64 {
        self.summary.beta_f44
    }

    /// Verified norm, residual, coarse defect, and conditional singular-value summary.
    pub const fn summary(&self) -> DenseWoodburySummary {
        self.summary
    }
}

/// Sealed Tier-1 receipt certifying a `dim x dim` complex Bloch block inverse lower bound,
/// bound via immutable borrow to the exact verified block `b_row_major`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlochBlockReceipt<'a> {
    b_row_major: &'a [ComplexInterval],
    summary: BlochBlockSummary,
}

impl<'a> BlochBlockReceipt<'a> {
    /// Exact row-major `dim x dim` complex Bloch block `B` certified by this receipt.
    pub const fn b_row_major(&self) -> &'a [ComplexInterval] {
        self.b_row_major
    }

    /// Verified block dimension, defect, Schur norms, and singular-value lower bound.
    pub const fn summary(&self) -> BlochBlockSummary {
        self.summary
    }
}

/// Check the conditional scalar quantized-basis shift inequality for
/// `Sym(A_tilde + (beta_f44 / 2^44) U U^T)` given caller-supplied ideal accretivity
/// (`sym_ideal_lower_f44 / 2^44`) and basis-error (`delta_u_f44 / 2^44`) bounds
/// (`||Q_0||_2 <= 1`, `||U - Q_0||_2 <= delta_u_f44 / 2^44`).
pub fn verify_quantized_basis_shift(
    delta_u_f44: i64,
    beta_f44: i64,
    sym_ideal_lower_f44: i64,
) -> Result<BasisShiftReceipt, RepairError> {
    match kernel::verify_quantized_basis_shift(delta_u_f44, beta_f44, sym_ideal_lower_f44) {
        BasisShiftOutcome::Accepted(summary) => Ok(BasisShiftReceipt {
            assumed_delta_u_f44: delta_u_f44,
            assumed_beta_f44: beta_f44,
            assumed_sym_ideal_lower_f44: sym_ideal_lower_f44,
            summary,
        }),
        BasisShiftOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Certify the conditional two-sided symmetric rank-repair Woodbury-Schur inequality
/// (`input.gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` given the caller's accretivity, norm,
/// and residual bounds in F44 units) with exact zero-rounding `U256` / `U512` arithmetic.
pub fn verify_two_sided_woodbury_certificate(
    input: WoodburyCertificateInput,
) -> Result<WoodburyReceipt, RepairError> {
    match kernel::verify_two_sided_woodbury_certificate(input) {
        WoodburyOutcome::Accepted(summary) => Ok(WoodburyReceipt { input, summary }),
        WoodburyOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Verify a dense `dim x dim` (`1 <= dim <= MAX_DENSE_DIM`) matrix `a_tilde_row_major` end-to-end
/// against `dim x rank` (`1 <= rank <= dim`) column-major repair witnesses `u_cols`, `y_cols`,
/// `z_cols`, and `rank x rank` coarse inverse `t_cols` (all in F44 units).
///
/// All Gram norms, solve residuals, and the coarse defect are verified unconditionally;
/// the resulting `gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` conclusion is conditional on the
/// caller's separate accretivity proof
/// `Sym(A_tilde + (beta_f44 / 2^44) U U^T) >= (m_lower_f44 / 2^44) * I`
/// for the exact `a_tilde_row_major` and `u_cols` bound on the returned [`DenseWoodburyReceipt`].
#[allow(clippy::too_many_arguments)]
pub fn verify_dense_two_sided_woodbury_repair<'a>(
    dim: usize,
    rank: usize,
    a_tilde_row_major: &'a [i64],
    u_cols: &'a [i64],
    y_cols: &[i64],
    z_cols: &[i64],
    t_cols: &[i64],
    beta_f44: i64,
    m_lower_f44: i64,
    gamma_lower_f44: i64,
) -> Result<DenseWoodburyReceipt<'a>, RepairError> {
    match kernel::verify_dense_two_sided_woodbury_repair(
        dim,
        rank,
        a_tilde_row_major,
        u_cols,
        y_cols,
        z_cols,
        t_cols,
        beta_f44,
        m_lower_f44,
        gamma_lower_f44,
    ) {
        DenseWoodburyOutcome::Accepted(summary) => Ok(DenseWoodburyReceipt {
            dim,
            rank,
            a_tilde_row_major,
            u_cols,
            summary,
        }),
        DenseWoodburyOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Certify a `dim x dim` (`1 <= dim <= MAX_BLOCH_DIM`) complex Bloch block inverse `P ~ B^-1`
/// via the division-free Schur-Neumann check.
pub fn verify_bloch_block_inverse<'a>(
    dim: usize,
    b_row_major: &'a [ComplexInterval],
    p_row_major: &[ComplexInterval],
    theta_max_f44: i64,
    gamma_lower_f44: i64,
) -> Result<BlochBlockReceipt<'a>, RepairError> {
    match kernel::verify_bloch_block_inverse(
        dim,
        b_row_major,
        p_row_major,
        theta_max_f44,
        gamma_lower_f44,
    ) {
        BlochBlockOutcome::Accepted(summary) => Ok(BlochBlockReceipt {
            b_row_major,
            summary,
        }),
        BlochBlockOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Check the conditional scalar 3D Weyl perturbation-tube bracket
/// `[(gamma_0_f44 - delta_f44) / 2^44, (beta_0_f44 + delta_f44) / 2^44]`.
///
/// The resulting bracket is conditional on the caller's separate proofs that
/// `[gamma_0_f44 / 2^44, beta_0_f44 / 2^44]` encloses the base operator `A_0` and
/// `||A - A_0||_2 <= delta_f44 / 2^44`.
pub fn verify_perturbation_tube(
    gamma_0_f44: i64,
    beta_0_f44: i64,
    delta_f44: i64,
) -> Result<PerturbationTubeSummary, RepairError> {
    kernel::verify_perturbation_tube(gamma_0_f44, beta_0_f44, delta_f44).map_err(Into::into)
}

#[cfg(test)]
mod tests;

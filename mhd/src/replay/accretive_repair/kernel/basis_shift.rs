//! Scalar quantized-basis accretivity shift and Weyl perturbation-tube verifiers.

use super::f44_interval::mul_f44_up;
use super::{ENDPOINT_CAP, ONE_F44, RepairReject};

/// Verified conditional quantized-basis shift summary.
///
/// The accretivity conclusion
/// `Sym(A_tilde + (beta_f44 / 2^44) U U^T) >= (sym_b_lower_f44 / 2^44) * I` is
/// conditional on the caller's separate premises `||Q_0||_2 <= 1`,
/// `||U - Q_0||_2 <= delta_u_f44 / 2^44`, and
/// `Sym(A_tilde + (beta_f44 / 2^44) Q_0 Q_0^T) >= (sym_ideal_lower_f44 / 2^44) * I`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BasisShiftSummary {
    /// Outward upper bound `u_norm_upper_f44 / 2^44 = 1 + delta_u_f44 / 2^44 >= ||U||_2`
    /// (conditional on `||Q_0||_2 <= 1`, `||U - Q_0||_2 <= delta_u_f44 / 2^44`).
    pub u_norm_upper_f44: i64,
    /// Outward upper bound `projector_shift_upper_f44 / 2^44 >= ||U U^T - Q_0 Q_0^T||_2`.
    pub projector_shift_upper_f44: i64,
    /// Positive lower bound `sym_b_lower_f44 / 2^44 > 0` on `Sym(B)` (conditional on ideal accretivity and basis-error premises).
    pub sym_b_lower_f44: i64,
}

/// Kernel outcome used by [`verify_quantized_basis_shift`](super::super::verify_quantized_basis_shift).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BasisShiftOutcome {
    /// Scalar shift arithmetic certifies `Sym(B) >= (sym_b_lower_f44 / 2^44) * I` conditional on caller premises.
    Accepted(BasisShiftSummary),
    /// Input or accretivity margin failed closed.
    Rejected(RepairReject),
}

/// Check the scalar quantized-basis shift inequality preserving strict accretivity of
/// `B = A_tilde + (beta_f44 / 2^44) * U * U^T` from caller-supplied ideal accretivity and basis-error bounds.
///
/// Conditional on `||Q_0||_2 <= 1`, `||U - Q_0||_2 <= delta_u_f44 / 2^44`, and
/// `Sym(A_tilde + (beta_f44 / 2^44) Q_0 Q_0^T) >= (sym_ideal_lower_f44 / 2^44) * I`, uses
/// `||U U^T - Q_0 Q_0^T||_2 <= delta_u * (2 + delta_u)` to deduce `Sym(B) >= (sym_b_lower_f44 / 2^44) * I`.
pub const fn verify_quantized_basis_shift(
    delta_u_f44: i64,
    beta_f44: i64,
    sym_ideal_lower_f44: i64,
) -> BasisShiftOutcome {
    if delta_u_f44 < 0
        || delta_u_f44 > ENDPOINT_CAP
        || beta_f44 < 0
        || beta_f44 > ENDPOINT_CAP
        || sym_ideal_lower_f44 <= 0
        || sym_ideal_lower_f44 > ENDPOINT_CAP
    {
        return BasisShiftOutcome::Rejected(RepairReject::Cap);
    }
    let Some(u_upper) = (ONE_F44 as u128).checked_add(delta_u_f44 as u128) else {
        return BasisShiftOutcome::Rejected(RepairReject::Overflow);
    };
    if u_upper > (ENDPOINT_CAP as u128) {
        return BasisShiftOutcome::Rejected(RepairReject::Cap);
    }
    let two_plus_delta = (2 * (ONE_F44 as u128)) + (delta_u_f44 as u128);
    let Some(shift_upper) = mul_f44_up(delta_u_f44 as u128, two_plus_delta) else {
        return BasisShiftOutcome::Rejected(RepairReject::Overflow);
    };
    if shift_upper > (ENDPOINT_CAP as u128) {
        return BasisShiftOutcome::Rejected(RepairReject::Cap);
    }
    let Some(penalty) = mul_f44_up(beta_f44 as u128, shift_upper) else {
        return BasisShiftOutcome::Rejected(RepairReject::Overflow);
    };
    if penalty >= (sym_ideal_lower_f44 as u128) {
        return BasisShiftOutcome::Rejected(RepairReject::MarginFailed);
    }
    let m_lower = (sym_ideal_lower_f44 as u128) - penalty;
    BasisShiftOutcome::Accepted(BasisShiftSummary {
        u_norm_upper_f44: u_upper as i64,
        projector_shift_upper_f44: shift_upper as i64,
        sym_b_lower_f44: m_lower as i64,
    })
}

/// Conditional 3D Weyl perturbation-tube singular-value bracket
/// `[tube_gamma_f44 / 2^44, tube_beta_f44 / 2^44]`.
///
/// The resulting bracket `[tube_gamma_f44 / 2^44, tube_beta_f44 / 2^44]` encloses the perturbed
/// operator's singular-value bracket conditional on the caller's separate proofs that
/// `[gamma_0_f44 / 2^44, beta_0_f44 / 2^44]` encloses the base operator `A_0` and
/// `||A - A_0||_2 <= delta_f44 / 2^44`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerturbationTubeSummary {
    /// Positive tube lower bound `tube_gamma_f44 / 2^44 = (gamma_0_f44 - delta_f44) / 2^44 > 0`
    /// (conditional on base and perturbation premises).
    pub tube_gamma_f44: i64,
    /// Tube upper bound `tube_beta_f44 / 2^44 = (beta_0_f44 + delta_f44) / 2^44`
    /// (conditional on base and perturbation premises).
    pub tube_beta_f44: i64,
}

/// Check the scalar Weyl perturbation-tube arithmetic `[gamma_0_f44 - delta_f44, beta_0_f44 + delta_f44]`
/// (in F44 units) around a caller-supplied base bracket `[gamma_0_f44 / 2^44, beta_0_f44 / 2^44]`
/// and operator-norm perturbation bound `delta_f44 / 2^44`.
///
/// Conditional on `[gamma_0_f44 / 2^44, beta_0_f44 / 2^44]` enclosing `A_0` and
/// `||A - A_0||_2 <= delta_f44 / 2^44`, acceptance proves
/// `[tube_gamma_f44 / 2^44, tube_beta_f44 / 2^44]` encloses `A` with strictly positive lower bound.
pub const fn verify_perturbation_tube(
    gamma_0_f44: i64,
    beta_0_f44: i64,
    delta_f44: i64,
) -> Result<PerturbationTubeSummary, RepairReject> {
    if gamma_0_f44 <= 0
        || beta_0_f44 < gamma_0_f44
        || beta_0_f44 > ENDPOINT_CAP
        || delta_f44 < 0
        || delta_f44 > ENDPOINT_CAP
    {
        return Err(RepairReject::Cap);
    }
    if delta_f44 >= gamma_0_f44 {
        return Err(RepairReject::TubeFailed);
    }
    let Some(tube_beta) = beta_0_f44.checked_add(delta_f44) else {
        return Err(RepairReject::Overflow);
    };
    if tube_beta > ENDPOINT_CAP {
        return Err(RepairReject::Cap);
    }
    Ok(PerturbationTubeSummary {
        tube_gamma_f44: gamma_0_f44 - delta_f44,
        tube_beta_f44: tube_beta,
    })
}

//! Exact Tier-1 verification for total-flux-neutral orientation-split
//! Constrained-Transport (CT) blind-mode damping using global rank-1
//! orientation projectors (`Q_a^glob`).
//!
//! Wraps the `core`-only Charon/Aeneas-ready [`kernel`] source module
//! (no `std` items, zero heap allocations, zero scratch buffers, zero floats,
//! zero 128-bit integer divisions, x-fastest indexing matching
//! [`crate::hall_ct`]) with typed [`NeutralError`], sealed stage/sweep
//! receipts, and 3-stage orientation-sweep composition (`axis 0 -> 1 -> 2`).
//!
//! ## Neutrality contract with nonzero guide flux
//!
//! Neutrality in this module means exact zero total-flux 8-point Whitney
//! pairing `sum_q P_a(B^+)[q] * E_a[q] == 0`, where `B^+` is the total face
//! flux (including any nonzero cell-mean guide flux `g = mean(B)`).
//! When `g == 0`, zero total-flux pairing preserves native periodic fluctuation
//! helicity directly; when `g != 0`, zero total-flux pairing yields an exact
//! fluctuation-helicity increment of `+2 * (tau_num / tau_den) * <E_a, g>`,
//! where `<E_a, g> = sum_q E_a[q] * g_a`, and anchored total helicity
//! conservation (`H_fluc + H_guide`) adds the opposite guide-history
//! contribution `-2 * (tau_num / tau_den) * <E_a, g>`.
//!
//! ## Unnormalized Hodge norm convention
//!
//! All stage and sweep energy quantities (`energy_loss`, `delta_norm_sq`, and
//! `total_energy_loss`) are reported in the unnormalized integer Hodge norm
//! squared `||B||_W^2 = sum_q (hx^2 B_x[q]^2 + hy^2 B_y[q]^2 + hz^2 B_z[q]^2)`
//! with `W = diag(hx^2, hy^2, hz^2)`. To compare with
//! [`crate::hall_ct::HallCtDiagnostics::magnetic_energy`] (`||B||_W^2 / (2 V)`
//! where `V = hx * hy * hz`), divide the reported `energy_loss` or
//! `total_energy_loss` by `2 * V`.

use thiserror::Error;

pub mod kernel;

pub use kernel::{
    FIELD_CAP, I256, MAX_SITES, NeutralOutcome, NeutralReject, NeutralStageSummary, PeriodicGrid,
    RationalScale, SCALE_CAP, U256,
};

/// Typed domain error returned by [`crate::replay::neutral`] verification entry points.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum NeutralError {
    /// Invalid grid geometry, axis (`>= 3`), or field slice length.
    #[error("invalid neutral CT grid geometry, axis, or field slice length")]
    Shape,
    /// A field component or rational scale exceeded its static cap.
    #[error("neutral CT field component or rational scale exceeded static cap")]
    Cap,
    /// Checked `i128` or `I256` arithmetic overflowed.
    #[error("checked integer arithmetic overflow in neutral CT replay")]
    Overflow,
    /// The initial magnetic flux had nonzero discrete cell divergence.
    #[error("initial magnetic flux has nonzero discrete cell divergence")]
    NonZeroDivergence,
    /// The active orientation component `B_a` was not preserved identically (`B_a^+ != B_a^-`).
    #[error("active orientation component B_a was not frozen across the substep")]
    AxisNotFrozen,
    /// The CT Faraday update `tau_den * (B^+ - B^-) + tau_num * C_a E_a == 0` failed.
    #[error("CT Faraday update mismatch on orientation substep")]
    FaradayMismatch,
    /// The global neutrality inner product `sum_q P_a[q] * E_a[q]` was nonzero.
    #[error("orientation EMF violated exact global helicity neutrality")]
    NotNeutral,
    /// The orientation work `sum_q J_a(B^+)[q] * E_a[q]` was strictly negative.
    #[error("orientation substep produced negative work")]
    NegativeWork,
    /// The global rank-1 projector constitutive law failed at some edge.
    #[error("orientation EMF violated exact global rank-1 projector constitutive law")]
    ProjectorLawMismatch,
    /// The discrete Hodge energy dissipation identity failed.
    #[error("discrete Hodge energy dissipation identity mismatch")]
    EnergyIdentityMismatch,
}

impl From<NeutralReject> for NeutralError {
    fn from(reject: NeutralReject) -> Self {
        match reject {
            NeutralReject::Shape => Self::Shape,
            NeutralReject::Cap => Self::Cap,
            NeutralReject::Overflow => Self::Overflow,
            NeutralReject::NonZeroDivergence => Self::NonZeroDivergence,
            NeutralReject::AxisNotFrozen => Self::AxisNotFrozen,
            NeutralReject::FaradayMismatch => Self::FaradayMismatch,
            NeutralReject::NotNeutral => Self::NotNeutral,
            NeutralReject::NegativeWork => Self::NegativeWork,
            NeutralReject::ProjectorLawMismatch => Self::ProjectorLawMismatch,
            NeutralReject::EnergyIdentityMismatch => Self::EnergyIdentityMismatch,
        }
    }
}

/// Orientation axis for an orientation-split CT substep.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum OrientationAxis {
    /// Edge orientation along `x` (`axis = 0`), freezing `B_x`.
    X = 0,
    /// Edge orientation along `y` (`axis = 1`), freezing `B_y`.
    Y = 1,
    /// Edge orientation along `z` (`axis = 2`), freezing `B_z`.
    Z = 2,
}

/// Sealed Tier-1 receipt certifying one total-flux-neutral orientation-split CT substep.
///
/// Guarantees `div B^- == 0`, frozen active component `B_a^+ == B_a^-`, exact
/// CT Faraday balance, exact zero total-flux Whitney pairing
/// `sum_q P_a(B^+)[q] * E_a[q] == 0`, nonnegative work, and exact unnormalized
/// Hodge norm-squared dissipation `||B^-||_W^2 - ||B^+||_W^2` (divide by
/// `2 * V = 2 * hx * hy * hz` to compare with
/// [`crate::hall_ct::HallCtDiagnostics::magnetic_energy`]).
///
/// When the mean guide flux `g = mean(B)` is nonzero, zero total-flux pairing
/// changes native fluctuation helicity by `+2 * (tau_num / tau_den) * <E_a, g>`;
/// anchored helicity conservation adds the opposite guide-history contribution
/// `-2 * (tau_num / tau_den) * <E_a, g>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NeutralStageReceipt {
    grid: PeriodicGrid,
    tau: RationalScale,
    alpha: Option<RationalScale>,
    summary: NeutralStageSummary,
}

impl NeutralStageReceipt {
    /// Verified periodic grid geometry and anisotropic cell lengths.
    pub const fn grid(&self) -> PeriodicGrid {
        self.grid
    }
    /// Verified positive rational timestep `tau`.
    pub const fn tau(&self) -> RationalScale {
        self.tau
    }
    /// Verified damping factor `alpha` when the global rank-1 projector law was enforced,
    /// or `None` for a general neutral CT stage check.
    pub const fn alpha(&self) -> Option<RationalScale> {
        self.alpha
    }
    /// Verified exact 256-bit stage summary (loss, displacement norm, work, dual norm/dot).
    pub const fn summary(&self) -> NeutralStageSummary {
        self.summary
    }
}

/// Sealed Tier-1 receipt certifying a complete 3-stage (`X -> Y -> Z`) total-flux-neutral
/// orientation-split sweep with exact chained unnormalized Hodge norm-squared loss.
///
/// Each stage certifies zero total-flux pairing `sum_q P_a(B^+)[q] * E_a[q] == 0`;
/// with nonzero guide flux, each stage shifts native fluctuation helicity by
/// `+2 * tau_a * <E_a, g>` and anchored conservation adds `-2 * tau_a * <E_a, g>`
/// to the guide history. Divide [`Self::total_energy_loss`] by
/// `2 * V = 2 * hx * hy * hz` to compare with
/// [`crate::hall_ct::HallCtDiagnostics::magnetic_energy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreeStageSweepReceipt {
    stages: [NeutralStageReceipt; 3],
    total_energy_loss: U256,
}

impl ThreeStageSweepReceipt {
    /// Per-axis stage receipts `[X, Y, Z]` in execution order.
    pub const fn stages(&self) -> &[NeutralStageReceipt; 3] {
        &self.stages
    }
    /// Exact nonnegative total unnormalized Hodge norm-squared loss
    /// `||B_0||_W^2 - ||B_3||_W^2 = sum_a loss_a` (`W = diag(hx^2, hy^2, hz^2)`).
    ///
    /// Divide by `2 * V = 2 * hx * hy * hz` to compare with
    /// [`crate::hall_ct::HallCtDiagnostics::magnetic_energy`].
    pub const fn total_energy_loss(&self) -> U256 {
        self.total_energy_loss
    }
}

/// Verify a general total-flux-neutral orientation-split CT substep via the Tier-1 [`kernel`].
pub fn verify_neutral_stage(
    grid: PeriodicGrid,
    axis: OrientationAxis,
    tau: RationalScale,
    before: &[[i64; 3]],
    after: &[[i64; 3]],
    emf_a: &[i64],
) -> Result<NeutralStageReceipt, NeutralError> {
    match kernel::verify_neutral_ct_stage(grid, axis as u8, tau, before, after, emf_a) {
        NeutralOutcome::Accepted(summary) => Ok(NeutralStageReceipt {
            grid,
            tau,
            alpha: None,
            summary,
        }),
        NeutralOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Verify an exact global rank-1 orientation-projected BE substep
/// `E_a = (alpha.num / alpha.den) * Q_a^glob(J_a(B^+))` via the Tier-1 [`kernel`].
#[allow(clippy::too_many_arguments)]
pub fn verify_global_projector_stage(
    grid: PeriodicGrid,
    axis: OrientationAxis,
    tau: RationalScale,
    alpha: RationalScale,
    before: &[[i64; 3]],
    after: &[[i64; 3]],
    emf_a: &[i64],
) -> Result<NeutralStageReceipt, NeutralError> {
    match kernel::verify_global_projector_stage(grid, axis as u8, tau, alpha, before, after, emf_a)
    {
        NeutralOutcome::Accepted(summary) => Ok(NeutralStageReceipt {
            grid,
            tau,
            alpha: Some(alpha),
            summary,
        }),
        NeutralOutcome::Rejected(reason) => Err(reason.into()),
    }
}

/// Verify a complete 3-stage (`X -> Y -> Z`) global rank-1 orientation-projected BE sweep
/// chaining `states = [b0, b1, b2, b3]` and `emfs = [e_x, e_y, e_z]`.
pub fn verify_three_stage_global_sweep(
    grid: PeriodicGrid,
    tau: [RationalScale; 3],
    alpha: [RationalScale; 3],
    states: [&[[i64; 3]]; 4],
    emfs: [&[i64]; 3],
) -> Result<ThreeStageSweepReceipt, NeutralError> {
    let r0 = verify_global_projector_stage(
        grid,
        OrientationAxis::X,
        tau[0],
        alpha[0],
        states[0],
        states[1],
        emfs[0],
    )?;
    let r1 = verify_global_projector_stage(
        grid,
        OrientationAxis::Y,
        tau[1],
        alpha[1],
        states[1],
        states[2],
        emfs[1],
    )?;
    let r2 = verify_global_projector_stage(
        grid,
        OrientationAxis::Z,
        tau[2],
        alpha[2],
        states[2],
        states[3],
        emfs[2],
    )?;
    let s01 = kernel::u256_add(r0.summary().energy_loss, r1.summary().energy_loss)
        .ok_or(NeutralError::Overflow)?;
    let total_energy_loss =
        kernel::u256_add(s01, r2.summary().energy_loss).ok_or(NeutralError::Overflow)?;
    Ok(ThreeStageSweepReceipt {
        stages: [r0, r1, r2],
        total_energy_loss,
    })
}

#[cfg(test)]
mod tests;

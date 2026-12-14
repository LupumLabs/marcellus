//! Conditional fixed-width scalar bridge for continuous Hall ODE helicity exchange
//! and tiered spectral-tail admission.
//!
//! Trust boundary (analogous to `terminal::stream::Verifier` and
//! `branch::BranchVerifier`): consistent with the intake contracts,
//! numerical producer outputs (Hermite/Bernstein caps, quadrature intervals, operator norms,
//! current budgets, and discrete helicity differences) lie outside the trusted computing base.
//! This module does not inspect 3D grid vectors or nonlinear solvers; its scalar checks are
//! strictly conditional on authoritative physical premises obtained through an independently
//! verified channel (`OdeChainCertification`, `SlabCertification`,
//! `EndpointCertification`, and `SpectralTailCertification`). Submitted producer evidence
//! is checked against those authoritative records fail-closed before any scalar reduction runs.
//!
//! Enforces three invariants through types and fail-closed checked arithmetic:
//! 1. Constant-memory streaming propagation of the unsquared Gronwall state tube `eta(t)`
//!    across piecewise slabs with explicit seam jumps and verified rational exp enclosures.
//! 2. Dual readout verification: both the energy-aware rate-integral enclosure and the
//!    endpoint-helicity enclosure (including mandatory inexact Faraday correction) are
//!    computed and intersected fail-closed.
//! 3. Non-interchangeable spectral tail tiers (`FirstDifferenceFallback`,
//!    `SecondDifferenceCurrentMap`, `FarBlockCertificate`), preventing silent promotion
//!    of first-difference evidence to `K^{-2}`.

use std::{
    error::Error,
    fmt,
    num::{NonZeroU64, NonZeroU128},
};

use super::branch::{ReadoutInterval, SubjectId};

mod kernel;

#[cfg(test)]
mod tests;

/// Opaque identifier binding a discrete/comparator state vector `v(t)` across slabs and finalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StateId(pub u64);

/// Opaque digest binding a discrete midpoint stage sequence `{(h_n, m_hat_n, d_n)}` so stage work
/// and its mandatory Faraday helicity correction cannot be mixed across different stage histories.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StageSequenceId(pub u64);

/// Opaque digest identifying a retained current-orthogonal spectral projector `P`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProjectorId(pub u64);

/// Opaque immutable identifier of one specific Hall trajectory run whose current budget
/// `E_Delta = int ||J z||^2 dt` is being bounded (prevents reusing a lower-budget run's
/// spectral tail allowance on a different trajectory sharing the same subject and horizon).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TrajectoryId(pub u64);

/// Independently established physical context binding a spectral-tail admission check
/// to one subject, immutable trajectory run, exact rational window horizon
/// `terminal_time / time_scale`, projector, cutoff `K`, and output denominator `D`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpectralTailBinding {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Immutable trajectory run identifier bound to the current budget `E_Delta`.
    pub trajectory: TrajectoryId,
    /// Terminal horizon numerator `T_num` of the physical window `[0, T_num / time_scale]`.
    pub terminal_time: u128,
    /// Positive physical clock denominator `time_scale` converting `terminal_time` to physical time.
    pub time_scale: NonZeroU128,
    /// Retained current-orthogonal projector digest `P`.
    pub projector: ProjectorId,
    /// Exact true-current cutoff numerator `K = k_num / k_den`.
    pub k_num: NonZeroU64,
    /// Exact true-current cutoff denominator `K = k_num / k_den`.
    pub k_den: NonZeroU64,
    /// Output helicity word denominator `D` used to interpret `proposed_radius`.
    pub helicity_den: NonZeroU64,
}

/// Submitted spectral-tail record paired with its physical context, checked against an
/// authoritative [`SpectralTailCertification`] by [`verify_spectral_tail_radius`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpectralTailRecord {
    /// Physical subject, horizon, projector, cutoff, and output denominator claimed by this record.
    pub binding: SpectralTailBinding,
    /// Non-interchangeable spectral-tail evidence tier and operator caps.
    pub evidence: SpectralTailEvidence,
}

/// Authoritative spectral-tail premises obtained from the caller's independently verified
/// premise channel (analogous to [`super::terminal::stream::Certification`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpectralTailCertification {
    /// Attestation that `record.binding.projector` is the exact canonical cutoff projector
    /// onto all true-current modes with singular value `<= K`, including both polarizations
    /// at equality (rejecting oversized/identity masks that artificially empty `I - P`).
    pub projector_band: RetainedProjectorBand,
    /// Independently verified binding and tier/operator/budget bounds.
    pub record: SpectralTailRecord,
}

/// Authoritative initial trajectory premises for [`OdeChainVerifier::new`], obtained from
/// the caller's independently verified premise channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OdeChainCertification {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Common integer scales bound to this trajectory chain.
    pub scale: OdeScale,
    /// Initial comparator state digest `v(0^-)`.
    pub initial_state: StateId,
    /// Conserved fluctuation energy cap `||z(0)|| <= energy_cap / norm_scale`.
    pub energy_cap: u128,
    /// Symmetric guide-rate bilinear cap `L_q <= form_cap_lq / norm_scale`.
    pub form_cap_lq: u128,
    /// Symmetric helicity bilinear cap `C_H <= helicity_cap_ch / norm_scale`.
    pub helicity_cap_ch: u128,
    /// Initial state error `||z(0) - v(0^-)|| <= initial_eta / norm_scale`.
    pub initial_eta: u128,
}

/// Authoritative per-slab physical bounds and exact comparator rate-integral enclosure
/// obtained from the caller's independently verified premise channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabCertification {
    /// Energy-ball radius `certified_energy_cap / slab.scale.norm_scale` over which
    /// `slab.growth_alpha` was certified (`||z|| <= certified_energy_cap / norm_scale`).
    /// Must be at least the verifier chain's `energy_cap`.
    pub certified_energy_cap: u128,
    /// Authoritative slab bounds and comparator integral words.
    pub slab: OdeSlabEvidence,
}

/// Authoritative terminal endpoint-helicity premises obtained from the caller's
/// independently verified premise channel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointCertification {
    /// Authoritative endpoint mismatch, state norm, and discrete helicity enclosure.
    pub endpoint: EndpointHelicityEvidence,
}

/// Common positive integer scales for one ODE-bridge trajectory verification chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OdeScale {
    /// Positive denominator shared by state norms, durations, growth rates, defects,
    /// form cap `L_q`, and helicity cap `C_H`.
    pub norm_scale: NonZeroU128,
    /// Positive denominator converting integer readout words to physical helicity units.
    pub work_den: NonZeroU128,
    /// Positive denominator for verified exponential upper bounds `exp_ah / exp_scale`.
    pub exp_scale: NonZeroU128,
}

/// Submitted per-slab comparator data checked against [`SlabCertification`] by [`OdeChainVerifier::push_slab`].
///
/// All state norms share the inner-product Hilbert norm `||.||` in which the continuous
/// semidiscrete Hall ODE `z' = F(z) = L_g z + Q(z)` preserves `||z(t)|| = ||z(0)|| <= energy_cap / norm_scale`
/// (Section 3). The authoritative [`SlabCertification`] attests that on
/// `(start_time / norm_scale, end_time / norm_scale)`:
/// - `||v(t_n^+) - v(t_n^-)|| <= seam_jump / norm_scale`,
/// - `||v'(t) - F(v(t))|| <= defect_delta / norm_scale`,
/// - `||v(t)|| <= comparator_norm_cap / norm_scale`,
/// - for every admissible exact state `z` with `||z|| <= energy_cap / norm_scale`, the one-sided
///   nonlinear growth satisfies `<z - v(t), F(z) - F(v(t))> <= (growth_alpha / norm_scale) * ||z - v(t)||^2`
///   (equivalently, by skew cancellation of `<e, L_g e> = 0` and `<e, Q(e)> = 0` for `e = z - v(t)`,
///   `<e, B(v(t), e)> <= (growth_alpha / norm_scale) * ||e||^2`, Thm. 1), and
/// - `[comparator_integral_lower / work_den, comparator_integral_upper / work_den]` encloses
///   `int_{t_n}^{t_{n+1}} q(v(t)) dt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OdeSlabEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Common scales bound to the verifier chain.
    pub scale: OdeScale,
    /// Comparator state digest `v(t_n^-)` from which `seam_jump` was certified (must match verifier `frontier_state`).
    pub prev_state: StateId,
    /// Comparator state digest `v(t_{n+1}^-)` at the right endpoint of this slab.
    pub end_state: StateId,
    /// Slab left endpoint `t_n` in `norm_scale` units (must match verifier `current_time`).
    pub start_time: u128,
    /// Slab right endpoint `t_{n+1}` in `norm_scale` units (must equal `start_time + duration`).
    pub end_time: u128,
    /// Positive slab duration `h_n / norm_scale`.
    pub duration: NonZeroU128,
    /// Explicit seam jump `||v(t_n^+) - v(t_n^-)|| / norm_scale` (zero for `C^0`/`C^1` seams).
    pub seam_jump: u128,
    /// One-sided growth cap `alpha_n = growth_alpha / norm_scale >= 0` satisfying
    /// `<z - v(t), F(z) - F(v(t))> <= alpha_n * ||z - v(t)||^2` on the slab for all admissible `z`.
    pub growth_alpha: u128,
    /// Whole-slab ODE defect bound `delta_n / norm_scale` (absorbs inexact Faraday defect `d_n`).
    pub defect_delta: u128,
    /// Whole-slab comparator norm cap `V_n / norm_scale`.
    pub comparator_norm_cap: u128,
    /// Verified outward rational upper bound `exp_ah / exp_scale >= exp(alpha_n * h_n)`.
    /// Must satisfy `exp_ah_upper >= exp_scale` even when `growth_alpha == 0`, and passes
    /// the checked Taylor remainder certificate whenever `0 < alpha_n * h_n <= 1`.
    pub exp_ah_upper: u128,
    /// Lower endpoint of the exact comparator rate integral `int q(v) dt` in `work_den` units.
    pub comparator_integral_lower: i128,
    /// Upper endpoint of the exact comparator rate integral `int q(v) dt` in `work_den` units.
    pub comparator_integral_upper: i128,
}

/// Summary returned after admitting one ODE comparator slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OdeSlabReceipt {
    /// Frontier time `t_{n+1}` in `norm_scale` units after admitting this slab.
    pub frontier_time: u128,
    /// Outward state-error radius `eta(t_{n+1})` in `norm_scale` units.
    pub eta_out: u128,
    /// Outward energy-aware rate-integral error radius added by this slab in `work_den` units.
    pub slab_rate_radius: u128,
    /// Total number of slabs admitted.
    pub slab_count: u64,
}

/// Submitted midpoint stage-work sum `sum h_n q(m_hat_n)` for one bound stage sequence,
/// checked against [`EndpointCertification`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageWorkEvidence {
    /// Immutable physical subject declaration (must match verifier `subject`).
    pub subject: SubjectId,
    /// Common scales bound to this stage sum (must match verifier `scale`).
    pub scale: OdeScale,
    /// Initial discrete state digest `z_hat_0` (must match verifier `initial_state`).
    pub initial_state: StateId,
    /// Reported discrete terminal state digest `z_hat_M` reached by this stage sequence.
    pub reported_terminal_state: StateId,
    /// Stage sequence digest identifying the exact discrete midpoint stages summed here.
    pub stage_sequence: StageSequenceId,
    /// Number of discrete midpoint stages summed here (independent of comparator slab count).
    pub stage_count: u64,
    /// Certified total duration `sum h_n` in `1 / norm_scale` units (must match terminal time).
    pub total_duration: u128,
    /// Lower endpoint of `sum h_n q(m_hat_n)` in `work_den` units.
    pub lower: i128,
    /// Upper endpoint of `sum h_n q(m_hat_n)` in `work_den` units.
    pub upper: i128,
}

/// Submitted signed Faraday helicity correction `sum H'(m_hat_n) d_n` (Eq. 9.3)
/// bound to the same stage sequence as [`StageWorkEvidence`], checked against [`EndpointCertification`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaradayCorrectionEvidence {
    /// Immutable physical subject declaration (must match verifier `subject`).
    pub subject: SubjectId,
    /// Common scales bound to this Faraday correction (must match verifier `scale`).
    pub scale: OdeScale,
    /// Initial discrete state digest `z_hat_0` (must match verifier `initial_state`).
    pub initial_state: StateId,
    /// Reported discrete terminal state digest `z_hat_M` reached by this stage sequence.
    pub reported_terminal_state: StateId,
    /// Stage sequence digest (must match the expected sequence and [`StageWorkEvidence::stage_sequence`]).
    pub stage_sequence: StageSequenceId,
    /// Number of discrete midpoint stages covered (independent of comparator slab count).
    pub stage_count: u64,
    /// Certified total duration `sum h_n` in `1 / norm_scale` units (must match terminal time).
    pub total_duration: u128,
    /// Lower endpoint of `sum H'(m_hat_n) d_n` in `work_den` units.
    pub lower: i128,
    /// Upper endpoint of `sum H'(m_hat_n) d_n` in `work_den` units.
    pub upper: i128,
}

/// Caller-established expectation for the reported terminal state, terminal time, and helicity source
/// passed to [`OdeChainVerifier::finalize`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpectedEndpoint {
    /// Expect a direct endpoint helicity difference for `reported_terminal_state` at `terminal_time`.
    Direct {
        /// Expected discrete terminal state `z_hat_M`.
        reported_terminal_state: StateId,
        /// Expected terminal horizon `T` in `norm_scale` units (both verifier frontier and evidence must match).
        terminal_time: u128,
    },
    /// Expect stage-sum and Faraday-correction evidence bound to `reported_terminal_state`,
    /// `terminal_time`, the independently established `stage_sequence`, and `stage_count`.
    StageSequence {
        /// Expected discrete terminal state `z_hat_M`.
        reported_terminal_state: StateId,
        /// Expected terminal horizon `T` in `norm_scale` units (both verifier frontier and evidence must match).
        terminal_time: u128,
        /// Independently established discrete midpoint stage sequence for this trajectory.
        stage_sequence: StageSequenceId,
        /// Independently established number of discrete midpoint stages (may differ from comparator slab count).
        stage_count: u64,
    },
}

impl ExpectedEndpoint {
    const fn target(self) -> (StateId, u128) {
        match self {
            Self::Direct {
                reported_terminal_state: s,
                terminal_time: t,
            }
            | Self::StageSequence {
                reported_terminal_state: s,
                terminal_time: t,
                ..
            } => (s, t),
        }
    }
}

/// How the reported discrete helicity difference `H(z_hat_M) - H(z_hat_0)` was certified.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)] // Allocation-free Copy evidence passed by value.
pub enum EndpointHelicitySource {
    /// Derived from midpoint stage sums plus a Faraday helicity correction bound to the SAME
    /// [`StageSequenceId`] and `stage_count` (Eq. 9.3).
    StageSumWithFaradayCorrection {
        /// Stage-work sum `sum h_n q(m_hat_n)`.
        stage_work: StageWorkEvidence,
        /// Signed Faraday helicity correction `sum H'(m_hat_n) d_n` for the same stages.
        faraday_correction: FaradayCorrectionEvidence,
    },
    /// Direct endpoint helicity difference `H(z_hat_M) - H(z_hat_0)` bound to its own
    /// discrete initial state `z_hat_0`, terminal state `z_hat_M`, subject, and scales.
    DirectEndpointDifference {
        /// Immutable physical subject declaration (must match verifier `subject`).
        subject: SubjectId,
        /// Common scales bound to this difference (must match verifier `scale`).
        scale: OdeScale,
        /// Certified discrete initial state digest `z_hat_0` (must match verifier `initial_state`).
        initial_state: StateId,
        /// Certified discrete terminal state digest `z_hat_M` (must match expected `reported_terminal_state`).
        reported_terminal_state: StateId,
        /// Lower endpoint of `H(z_hat_M) - H(z_hat_0)` in `work_den` units.
        helicity_diff_lower: i128,
        /// Upper endpoint of `H(z_hat_M) - H(z_hat_0)` in `work_den` units.
        helicity_diff_upper: i128,
    },
}

/// Submitted terminal endpoint-helicity data checked against [`EndpointCertification`] by
/// [`OdeChainVerifier::finalize`].
///
/// The authoritative [`EndpointCertification`] attests the initial/terminal state bindings,
/// `||v(T^-) - z_hat_M|| <= terminal_mismatch / norm_scale`,
/// `||z_hat_M|| <= terminal_state_norm / norm_scale`, and that `helicity_source` encloses
/// `H(z_hat_M) - H(z_hat_0)` in `1 / work_den` units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointHelicityEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Common scales bound to the verifier chain.
    pub scale: OdeScale,
    /// Initial comparator state digest `v(0^-)` (must match verifier `initial_state`).
    pub initial_state: StateId,
    /// Final comparator trace digest `v(T^-)` at time `T` (must match verifier `frontier_state`).
    pub comparator_terminal_state: StateId,
    /// Reported discrete terminal state digest `z_hat_M` at time `T` whose helicity is evaluated.
    pub reported_terminal_state: StateId,
    /// Certified mismatch bound `||v(T^-) - z_hat_M|| / norm_scale` added to `eta(T)` only for
    /// the endpoint-helicity enclosure (does not widen the streamed rate-integral enclosure).
    pub terminal_mismatch: u128,
    /// Terminal time `T` in `norm_scale` units (must match verifier `current_time`).
    pub terminal_time: u128,
    /// Norm bound `||z_hat_M|| / norm_scale` of the reported discrete terminal state.
    pub terminal_state_norm: u128,
    /// Certified source enclosing `H(z_hat_M) - H(z_hat_0)` in `work_den` units.
    pub helicity_source: EndpointHelicitySource,
}

/// Conditional continuous ODE helicity-exchange receipt intersecting both readouts.
///
/// Soundness holds conditional on the authoritative [`OdeChainCertification`],
/// [`SlabCertification`], and [`EndpointCertification`] premises matched during streaming
/// and finalization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OdeExchangeReceipt {
    /// Verified physical subject identifier bound to this receipt.
    pub subject: SubjectId,
    /// Verified positive denominator converting `terminal_time`, `terminal_eta`, and `endpoint_eta`
    /// words to physical units.
    pub norm_scale: NonZeroU128,
    /// Verified positive denominator converting readout interval words to physical helicity units.
    pub work_den: NonZeroU128,
    /// Verified terminal time `T` in `1 / norm_scale` units.
    pub terminal_time: u128,
    /// Verified final comparator trace state digest `v(T^-)`.
    pub comparator_terminal_state: StateId,
    /// Verified reported discrete terminal state digest `z_hat_M` bound to `endpoint_eta`.
    pub reported_terminal_state: StateId,
    /// Outward comparator trace error `eta(T)` in `norm_scale` units.
    pub terminal_eta: u128,
    /// Outward reported-endpoint error `eta(T) + terminal_mismatch` in `norm_scale` units.
    pub endpoint_eta: u128,
    /// Streamed energy-aware rate-integral enclosure.
    pub rate_interval: ReadoutInterval,
    /// Endpoint-helicity propagation enclosure (including `terminal_mismatch` and `initial_eta`).
    pub endpoint_interval: ReadoutInterval,
    /// Fail-closed intersection of `rate_interval` and `endpoint_interval`.
    pub intersected: ReadoutInterval,
    /// Total slabs accumulated.
    pub slab_count: u64,
}

/// Minimum asymptotic spectral-tail decay order required by the caller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpectralDecayOrder {
    /// Admit any certified tier (`K^{-1}` first-difference fallback or `K^{-2}` tiers).
    Any,
    /// Require an inverse-square `K^{-2}` tier (`SecondDifferenceCurrentMap` or `FarBlockCertificate`).
    InverseSquare,
}

/// Spectral-band characterization of the retained projector `P` attested by
/// [`SpectralTailCertification`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetainedProjectorBand {
    /// `P` is the exact canonical spectral projector of `|J|` onto all true-current modes
    /// with singular value `<= K = k_num / k_den`, including both polarizations at equality,
    /// so `I - P` is the exact complement onto modes with `|J| > K`.
    ExactCutoffInclusive,
    /// `P` satisfies only a lower current gap `K ||(I - P) z|| <= ||J (I - P) z||` (such as
    /// an identity or oversized mask retaining modes above `K`), which can artificially zero
    /// out the omitted block and cannot certify the canonical cutoff band.
    GapOnlyOversizedMask,
}

/// Partition attestation for [`SpectralTailEvidence::FarBlockCertificate`].
///
/// The `(3 C_0 + B_far) E_Delta / K^2` bound requires `||J(R z)||^2 + ||J(M z)||^2 + ||J(U z)||^2
/// = ||J z||^2`, which holds only when `R`, `M`, and `U` are orthogonal spectral subprojections
/// commuting with `Lambda = |J|`. Splits meeting only the `(K / 2)` gap on `M` without commuting
/// with `|J|` can violate the bound and are rejected fail-closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FarBlockPartition {
    /// `R`, `M`, and `U` are orthogonal spectral subprojections commuting with `|J|`.
    CurrentSpectralSubprojections,
    /// `M` satisfies the `(K / 2)` gap, but `R` and `M` are not certified to commute with `|J|`.
    GapOnlyUncommuted,
}

/// Explicit non-interchangeable spectral tail evidence tiers.
///
/// Separates first-difference `K^{-1}` fallbacks from second-difference and far-block
/// `K^{-2}` certificates so callers cannot silently promote first-difference data.
///
/// Premise contract shared across all three tiers (attested by [`SpectralTailCertification`]):
/// - `Q(u, w) = <u, C w>` is symmetric (`C = C^*`) on the active fluctuation sector.
/// - `P` is the exact self-adjoint, current-orthogonal spectral projector of `|J|` onto all
///   true-current modes with singular value `<= K = k_num / k_den` (including both polarizations
///   at equality), so `I - P` is the exact complement onto `|J| > K` and satisfies
///   `K ||(I - P) z|| <= ||J (I - P) z||` without artificially omitting high modes.
/// - `budget / budget_scale` bounds `E_Delta = int ||J z||^2 dt` on the bound trajectory.
/// - Tier caps: `FirstDifferenceFallback` requires `||C|| <= C_0` and whole-sector gap
///   `sigma ||v|| <= ||J v||`; `SecondDifferenceCurrentMap` requires `||J C v|| <= C_1 ||J v||`;
///   `FarBlockCertificate` requires `||C|| <= C_0`, orthogonal spectral subprojections
///   `I = R + M + U` commuting with `Lambda = |J|` (`P = R + M`, `U = I - P`,
///   `(K/2) ||M v|| <= ||J M v||`, `K ||U v|| <= ||J U v||`), and
///   `B_far >= K^2 ||U Lambda^{-1} C Lambda^{-1} R||` (Prop. 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpectralTailEvidence {
    /// Safe `K^{-1}` allowance from order-zero form cap `C_0` and whole-sector current gap `sigma`.
    FirstDifferenceFallback {
        /// Order-zero cap `C_0 = c0 / coeff_scale` for the self-adjoint rate operator `C`.
        c0: u64,
        /// Whole-window true-current budget `E_Delta = budget / budget_scale`.
        budget: u64,
        /// Whole-sector lower current gap `sigma = sigma_num / sigma_den` (`sigma ||v|| <= ||J v||`
        /// for all active fluctuation states `v`, including retained modes).
        sigma_num: NonZeroU64,
        /// Whole-sector current gap denominator.
        sigma_den: NonZeroU64,
        /// Positive denominator of `c0`.
        coeff_scale: NonZeroU64,
        /// Positive denominator of `budget`.
        budget_scale: NonZeroU64,
    },
    /// Inverse-square `K^{-2}` allowance from second-difference / current-map cap `C_1`
    /// on the self-adjoint rate operator `C`.
    SecondDifferenceCurrentMap {
        /// Current-map cap `C_1 = c1 / coeff_scale` (`||J(C v)|| <= C_1 ||J v||` for symmetric `C`).
        c1: u64,
        /// Whole-window true-current budget `E_Delta = budget / budget_scale`.
        budget: u64,
        /// Positive denominator of `c1`.
        coeff_scale: NonZeroU64,
        /// Positive denominator of `budget`.
        budget_scale: NonZeroU64,
    },
    /// Inverse-square `K^{-2}` allowance from order-zero `C_0` plus verified far-block cap `B_far`
    /// on the self-adjoint rate operator `C`.
    FarBlockCertificate {
        /// Attestation that `R`, `M`, and `U` are orthogonal spectral subprojections of `|J|`.
        partition: FarBlockPartition,
        /// Order-zero cap `C_0 = c0 / coeff_scale` for the self-adjoint rate operator `C`.
        c0: u64,
        /// Verified far-block cap `B_far = b_far / coeff_scale >= K^2 ||R Lambda^{-1} C Lambda^{-1} U||`.
        b_far: u64,
        /// Whole-window true-current budget `E_Delta = budget / budget_scale`.
        budget: u64,
        /// Positive denominator of `c0` and `b_far`.
        coeff_scale: NonZeroU64,
        /// Positive denominator of `budget`.
        budget_scale: NonZeroU64,
    },
}

/// Why an ODE-bridge or spectral-tail check was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OdeBridgeError {
    /// Evidence refers to a different physical problem declaration.
    SubjectMismatch {
        /// Expected subject bound to the verifier.
        expected: SubjectId,
        /// Subject supplied in the rejected record.
        actual: SubjectId,
    },
    /// Evidence carries scales different from those bound to the verifier.
    ScaleMismatch {
        /// Expected scales bound to the verifier.
        expected: OdeScale,
        /// Scales supplied in the rejected record.
        actual: OdeScale,
    },
    /// Evidence references a different comparator state digest than the verifier's bound endpoint.
    StateMismatch {
        /// Expected comparator state digest bound to the verifier.
        expected: StateId,
        /// Comparator state digest supplied in the rejected record.
        actual: StateId,
    },
    /// Slab time endpoints do not adjoin the current frontier or disagree with `duration`.
    TimeDiscontinuity {
        /// Expected slab left endpoint `t_n`.
        expected_start: u128,
        /// Supplied slab left endpoint.
        actual_start: u128,
        /// Supplied slab right endpoint.
        actual_end: u128,
    },
    /// Stage-work sum or Faraday correction does not match the expected discrete stage sequence.
    StageSequenceMismatch {
        /// Expected stage sequence digest.
        expected: StageSequenceId,
        /// Stage sequence digest supplied in the rejected record.
        actual: StageSequenceId,
    },
    /// Supplied endpoint helicity source kind disagrees with the caller's [`ExpectedEndpoint`].
    HelicitySourceMismatch,
    /// Stage-work or Faraday correction stage count disagrees with the expected stage count.
    StageCountMismatch {
        /// Independently expected number of discrete midpoint stages.
        expected: u64,
        /// Stage count claimed by the rejected stage record.
        actual: u64,
    },
    /// Stage count is incompatible with the terminal horizon or endpoints (zero stages over a
    /// positive horizon / distinct states, or nonzero strictly-positive-duration stages over `T == 0`).
    InvalidStageHorizon {
        /// Terminal horizon `T` in `1 / norm_scale` units.
        terminal_time: u128,
        /// Supplied discrete midpoint stage count.
        stage_count: u64,
        /// Bound initial state digest.
        initial_state: StateId,
        /// Expected reported terminal state digest.
        reported_terminal_state: StateId,
    },
    /// Terminal endpoint-helicity evidence does not match the verifier's frontier time.
    TerminalTimeMismatch {
        /// Current frontier time `T` accumulated by admitted slabs.
        expected: u128,
        /// Terminal time claimed by the endpoint evidence.
        actual: u128,
    },
    /// An input interval had `lower > upper`.
    InvertedInterval,
    /// Supplied exponential upper bound failed the checked Taylor upper-bound certificate,
    /// or `alpha * h > 1` exceeded the supported unit-step Taylor certificate domain.
    InvalidExponentialCertificate,
    /// The rate-integral and endpoint-helicity enclosures are disjoint (consistency failure).
    InconsistentReadoutIntervals,
    /// Contraction parameter `c >= 1` in the guide-resolvent perturbation step.
    NotContractive,
    /// Submitted slab data differs from the authoritative [`SlabCertification`].
    UncertifiedSlab,
    /// Slab growth bound was certified on an energy ball smaller than the chain's conserved energy cap.
    InsufficientGrowthEnergyDomain {
        /// Chain conserved energy cap `energy_cap` in `norm_scale` units.
        required_energy_cap: u128,
        /// Smaller energy-ball radius certified for the rejected slab.
        certified_energy_cap: u128,
    },
    /// Submitted endpoint data differs from the authoritative [`EndpointCertification`].
    UncertifiedEndpoint,
    /// Submitted spectral-tail record differs from the authoritative [`SpectralTailCertification`].
    UncertifiedSpectralTail,
    /// Spectral-tail evidence belongs to a different trajectory run than expected.
    TrajectoryMismatch {
        /// Expected immutable trajectory identifier.
        expected: TrajectoryId,
        /// Trajectory identifier carried by the rejected spectral-tail record.
        actual: TrajectoryId,
    },
    /// Spectral-tail rational horizon `terminal_time / time_scale` disagrees with the expected horizon.
    SpectralHorizonMismatch {
        /// Expected horizon numerator.
        expected_time: u128,
        /// Expected physical clock denominator.
        expected_scale: NonZeroU128,
        /// Supplied horizon numerator.
        actual_time: u128,
        /// Supplied physical clock denominator.
        actual_scale: NonZeroU128,
    },
    /// Spectral-tail projector digest disagrees with the expected projector.
    ProjectorMismatch {
        /// Expected retained projector digest.
        expected: ProjectorId,
        /// Projector digest carried by the rejected record.
        actual: ProjectorId,
    },
    /// Spectral-tail cutoff `k_num / k_den` disagrees rationally with the expected cutoff.
    CutoffMismatch,
    /// Spectral-tail output helicity denominator disagrees with the expected denominator.
    HelicityDenominatorMismatch {
        /// Expected helicity word denominator `D`.
        expected: NonZeroU64,
        /// Helicity word denominator carried by the rejected record.
        actual: NonZeroU64,
    },
    /// Retained projector is not certified as the exact inclusive cutoff band `|J| <= K`.
    NonCanonicalCutoffProjector,
    /// Far-block partition is not certified to commute with `|J|` as orthogonal spectral subprojections.
    NonCommutingFarBlockSplit,
    /// Spectral-tail tier does not satisfy the caller's required [`SpectralDecayOrder`].
    InsufficientSpectralDecayOrder,
    /// Proposed spectral-tail radius does not cover the certified tier threshold.
    InsufficientTailRadius,
    /// Fixed-width integer arithmetic overflowed.
    ArithmeticLimit,
}

impl fmt::Display for OdeBridgeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::SubjectMismatch { expected, actual } => {
                write!(f, "subject mismatch: {} != {}", expected.0, actual.0)
            }
            Self::ScaleMismatch { expected, actual } => {
                write!(f, "scale mismatch: {expected:?} != {actual:?}")
            }
            Self::StateMismatch { expected, actual } => {
                write!(f, "state mismatch: {} != {}", expected.0, actual.0)
            }
            Self::TimeDiscontinuity {
                expected_start,
                actual_start,
                actual_end,
            } => write!(
                f,
                "time discontinuity: expected {expected_start}, got [{actual_start}, {actual_end}]"
            ),
            Self::StageSequenceMismatch { expected, actual } => {
                write!(f, "stage sequence mismatch: {} != {}", expected.0, actual.0)
            }
            Self::HelicitySourceMismatch => f.write_str("helicity source kind mismatch"),
            Self::StageCountMismatch { expected, actual } => {
                write!(f, "stage count mismatch: {expected} != {actual}")
            }
            Self::InvalidStageHorizon {
                terminal_time,
                stage_count,
                initial_state,
                reported_terminal_state,
            } => write!(
                f,
                "stage count {stage_count} invalid for horizon {terminal_time} and states {} -> {}",
                initial_state.0, reported_terminal_state.0
            ),
            Self::TerminalTimeMismatch { expected, actual } => {
                write!(f, "terminal time mismatch: {expected} != {actual}")
            }
            Self::InvertedInterval => f.write_str("inverted interval"),
            Self::InvalidExponentialCertificate => f.write_str("exponential certificate failed"),
            Self::InconsistentReadoutIntervals => f.write_str("readout intervals are disjoint"),
            Self::NotContractive => f.write_str("contraction factor is not below one"),
            Self::UncertifiedSlab => {
                f.write_str("submitted slab evidence lacks matching authoritative certification")
            }
            Self::InsufficientGrowthEnergyDomain {
                required_energy_cap,
                certified_energy_cap,
            } => write!(
                f,
                "slab growth domain {certified_energy_cap} < chain energy cap {required_energy_cap}"
            ),
            Self::UncertifiedEndpoint => f.write_str(
                "submitted endpoint evidence lacks matching authoritative certification",
            ),
            Self::UncertifiedSpectralTail => f.write_str(
                "submitted spectral-tail record lacks matching authoritative certification",
            ),
            Self::TrajectoryMismatch { expected, actual } => {
                write!(f, "trajectory mismatch: {} != {}", expected.0, actual.0)
            }
            Self::SpectralHorizonMismatch {
                expected_time,
                expected_scale,
                actual_time,
                actual_scale,
            } => write!(
                f,
                "spectral horizon mismatch: {expected_time}/{expected_scale} != {actual_time}/{actual_scale}"
            ),
            Self::ProjectorMismatch { expected, actual } => {
                write!(f, "projector mismatch: {} != {}", expected.0, actual.0)
            }
            Self::CutoffMismatch => f.write_str("spectral cutoff mismatch"),
            Self::HelicityDenominatorMismatch { expected, actual } => {
                write!(f, "helicity denominator mismatch: {expected} != {actual}")
            }
            Self::NonCanonicalCutoffProjector => f.write_str(
                "retained projector must certify the exact inclusive cutoff band |J| <= K",
            ),
            Self::NonCommutingFarBlockSplit => f.write_str(
                "far-block partition must certify orthogonal spectral subprojections of |J|",
            ),
            Self::InsufficientSpectralDecayOrder => {
                f.write_str("spectral-tail evidence does not satisfy required decay order")
            }
            Self::InsufficientTailRadius => {
                f.write_str("proposed spectral tail radius is too small")
            }
            Self::ArithmeticLimit => f.write_str("ode bridge arithmetic limit exceeded"),
        }
    }
}

impl Error for OdeBridgeError {}

fn check_eq<T: Copy + Eq>(
    expected: T,
    actual: T,
    err: impl FnOnce(T, T) -> OdeBridgeError,
) -> Result<(), OdeBridgeError> {
    if actual != expected {
        return Err(err(expected, actual));
    }
    Ok(())
}

/// Verify conditionally on `certification` that `record` matches `certification`, satisfies
/// `required_order`, matches `expected` (subject, exact rational horizon, projector, rational
/// cutoff `K`, and output helicity denominator `D`), and that `proposed_radius` (in units of
/// `1 / D`) covers the spectral-tail tier threshold.
pub fn verify_spectral_tail_radius(
    expected: SpectralTailBinding,
    required_order: SpectralDecayOrder,
    certification: &SpectralTailCertification,
    record: SpectralTailRecord,
    proposed_radius: u64,
) -> Result<(), OdeBridgeError> {
    if record != certification.record {
        return Err(OdeBridgeError::UncertifiedSpectralTail);
    }
    if certification.projector_band != RetainedProjectorBand::ExactCutoffInclusive {
        return Err(OdeBridgeError::NonCanonicalCutoffProjector);
    }
    if required_order == SpectralDecayOrder::InverseSquare
        && matches!(
            record.evidence,
            SpectralTailEvidence::FirstDifferenceFallback { .. }
        )
    {
        return Err(OdeBridgeError::InsufficientSpectralDecayOrder);
    }
    let b = record.binding;
    check_eq(expected.subject, b.subject, |expected, actual| {
        OdeBridgeError::SubjectMismatch { expected, actual }
    })?;
    check_eq(expected.trajectory, b.trajectory, |expected, actual| {
        OdeBridgeError::TrajectoryMismatch { expected, actual }
    })?;
    if kernel::mul_u128_wide(b.terminal_time, expected.time_scale.get())
        != kernel::mul_u128_wide(expected.terminal_time, b.time_scale.get())
    {
        return Err(OdeBridgeError::SpectralHorizonMismatch {
            expected_time: expected.terminal_time,
            expected_scale: expected.time_scale,
            actual_time: b.terminal_time,
            actual_scale: b.time_scale,
        });
    }
    check_eq(expected.projector, b.projector, |expected, actual| {
        OdeBridgeError::ProjectorMismatch { expected, actual }
    })?;
    let lhs_k = u128::from(b.k_num.get()) * u128::from(expected.k_den.get());
    let rhs_k = u128::from(expected.k_num.get()) * u128::from(b.k_den.get());
    if lhs_k != rhs_k {
        return Err(OdeBridgeError::CutoffMismatch);
    }
    check_eq(expected.helicity_den, b.helicity_den, |expected, actual| {
        OdeBridgeError::HelicityDenominatorMismatch { expected, actual }
    })?;
    let (k_num, k_den, helicity_den) = (b.k_num.get(), b.k_den.get(), b.helicity_den.get());
    let ok = match record.evidence {
        SpectralTailEvidence::FirstDifferenceFallback {
            c0,
            budget,
            sigma_num,
            sigma_den,
            coeff_scale,
            budget_scale,
        } => kernel::first_power_tail_admits(
            c0,
            budget,
            k_num,
            k_den,
            sigma_num.get(),
            sigma_den.get(),
            coeff_scale.get(),
            budget_scale.get(),
            helicity_den,
            proposed_radius,
        ),
        SpectralTailEvidence::SecondDifferenceCurrentMap {
            c1,
            budget,
            coeff_scale,
            budget_scale,
        } => kernel::second_power_tail_admits(
            c1,
            budget,
            k_num,
            k_den,
            coeff_scale.get(),
            budget_scale.get(),
            helicity_den,
            proposed_radius,
        ),
        SpectralTailEvidence::FarBlockCertificate {
            partition,
            c0,
            b_far,
            budget,
            coeff_scale,
            budget_scale,
        } => {
            if partition != FarBlockPartition::CurrentSpectralSubprojections {
                return Err(OdeBridgeError::NonCommutingFarBlockSplit);
            }
            kernel::far_block_tail_admits(
                c0,
                b_far,
                budget,
                k_num,
                k_den,
                coeff_scale.get(),
                budget_scale.get(),
                helicity_den,
                proposed_radius,
            )
        }
    }
    .ok_or(OdeBridgeError::ArithmeticLimit)?;
    if ok {
        Ok(())
    } else {
        Err(OdeBridgeError::InsufficientTailRadius)
    }
}

/// Advance the `||L_g||`-free guide-resolvent exact-branch perturbation radius (Eq. 10.1):
/// `rho_next = ceil(((1 + c) * rho_in + defect) / (1 - c))`, where `c = c_num / c_den < 1`
/// bounds the non-guide operator-norm contraction `(h/2) ||N||_op` and `defect` is measured in
/// the same Hilbert state norm as `rho_in`.
pub fn guide_resolvent_step(
    rho_in: u128,
    defect: u128,
    c_num: u64,
    c_den: NonZeroU64,
) -> Result<u128, OdeBridgeError> {
    if c_num >= c_den.get() {
        return Err(OdeBridgeError::NotContractive);
    }
    kernel::guide_resolvent_step(rho_in, defect, c_num, c_den.get())
        .ok_or(OdeBridgeError::ArithmeticLimit)
}

/// Constant-memory streaming verifier bridging a chain of implicit Hall midpoint slabs
/// to the continuous-time semidiscrete Hall ODE helicity exchange.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OdeChainVerifier {
    subject: SubjectId,
    scale: OdeScale,
    initial_state: StateId,
    frontier_state: StateId,
    energy_cap: u128,
    form_cap_lq: u128,
    helicity_cap_ch: u128,
    initial_eta: u128,
    eta: u128,
    current_time: u128,
    rate_lower: i128,
    rate_upper: i128,
    slab_count: u64,
}

impl OdeChainVerifier {
    /// Start a new ODE-bridge chain at `t = 0` from authoritative initial physical premises.
    pub const fn new(certification: &OdeChainCertification) -> Self {
        Self {
            subject: certification.subject,
            scale: certification.scale,
            initial_state: certification.initial_state,
            frontier_state: certification.initial_state,
            energy_cap: certification.energy_cap,
            form_cap_lq: certification.form_cap_lq,
            helicity_cap_ch: certification.helicity_cap_ch,
            initial_eta: certification.initial_eta,
            eta: certification.initial_eta,
            current_time: 0,
            rate_lower: 0,
            rate_upper: 0,
            slab_count: 0,
        }
    }

    /// Subject bound to this verifier.
    pub const fn subject(&self) -> SubjectId {
        self.subject
    }

    /// Common scales bound to this verifier.
    pub const fn scale(&self) -> OdeScale {
        self.scale
    }

    /// Initial comparator state digest `v(0^-)` bound to this verifier.
    pub const fn initial_state(&self) -> StateId {
        self.initial_state
    }

    /// Current frontier comparator state digest `v(t_n^-)` bound to this verifier.
    pub const fn frontier_state(&self) -> StateId {
        self.frontier_state
    }

    /// Current certified frontier time `t_n` in `norm_scale` units.
    pub const fn current_time(&self) -> u128 {
        self.current_time
    }

    /// Current outward state error radius `eta(t_n)` in `norm_scale` units.
    pub const fn current_eta(&self) -> u128 {
        self.eta
    }

    /// Conserved fluctuation energy cap `energy_cap` in `norm_scale` units.
    pub const fn energy_cap(&self) -> u128 {
        self.energy_cap
    }

    /// Number of slabs admitted so far.
    pub const fn slab_count(&self) -> u64 {
        self.slab_count
    }

    /// Verify and accumulate one ODE comparator slab atomically against an authoritative
    /// [`SlabCertification`]. On any error, the verifier state is unchanged.
    pub fn push_slab(
        &mut self,
        certification: &SlabCertification,
        evidence: OdeSlabEvidence,
    ) -> Result<OdeSlabReceipt, OdeBridgeError> {
        if evidence != certification.slab {
            return Err(OdeBridgeError::UncertifiedSlab);
        }
        check_eq(self.subject, evidence.subject, |expected, actual| {
            OdeBridgeError::SubjectMismatch { expected, actual }
        })?;
        check_eq(self.scale, evidence.scale, |expected, actual| {
            OdeBridgeError::ScaleMismatch { expected, actual }
        })?;
        if certification.certified_energy_cap < self.energy_cap {
            return Err(OdeBridgeError::InsufficientGrowthEnergyDomain {
                required_energy_cap: self.energy_cap,
                certified_energy_cap: certification.certified_energy_cap,
            });
        }
        check_eq(
            self.frontier_state,
            evidence.prev_state,
            |expected, actual| OdeBridgeError::StateMismatch { expected, actual },
        )?;
        let expected_end = evidence
            .start_time
            .checked_add(evidence.duration.get())
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        if evidence.start_time != self.current_time || evidence.end_time != expected_end {
            return Err(OdeBridgeError::TimeDiscontinuity {
                expected_start: self.current_time,
                actual_start: evidence.start_time,
                actual_end: evidence.end_time,
            });
        }
        if evidence.comparator_integral_lower > evidence.comparator_integral_upper {
            return Err(OdeBridgeError::InvertedInterval);
        }
        let s = self.scale.norm_scale.get();
        let exp_scale = self.scale.exp_scale.get();
        if evidence.exp_ah_upper < exp_scale {
            return Err(OdeBridgeError::InvalidExponentialCertificate);
        }
        let x_scaled = if evidence.growth_alpha > 0 {
            // Verify exp_ah_upper >= exp(alpha * h / s^2) on the unit-step domain alpha*h <= s^2.
            let x_sc = kernel::scale_unit_growth(
                evidence.growth_alpha,
                evidence.duration.get(),
                s,
                exp_scale,
            )
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
            if x_sc > exp_scale {
                return Err(OdeBridgeError::InvalidExponentialCertificate);
            }
            let exp_ok = kernel::verify_exp_upper_unit(x_sc, evidence.exp_ah_upper, exp_scale)
                .ok_or(OdeBridgeError::ArithmeticLimit)?;
            if !exp_ok {
                return Err(OdeBridgeError::InvalidExponentialCertificate);
            }
            x_sc
        } else {
            0
        };
        let tube = kernel::advance_slab_tube(
            self.eta,
            evidence.seam_jump,
            evidence.growth_alpha,
            evidence.defect_delta,
            evidence.duration.get(),
            s,
            x_scaled,
            evidence.exp_ah_upper,
            exp_scale,
        )
        .ok_or(OdeBridgeError::ArithmeticLimit)?;

        let slab_rate_radius = if self.form_cap_lq == 0 {
            0
        } else {
            let i1 = tube.i1_upper.ok_or(OdeBridgeError::ArithmeticLimit)?;
            kernel::energy_aware_rate_radius(
                self.form_cap_lq,
                self.energy_cap,
                evidence.comparator_norm_cap,
                i1,
                tube.i2_upper,
                s,
                self.scale.work_den.get(),
            )
            .ok_or(OdeBridgeError::ArithmeticLimit)?
        };

        let rad_i =
            i128::try_from(slab_rate_radius).map_err(|_| OdeBridgeError::ArithmeticLimit)?;
        let slab_lo = evidence
            .comparator_integral_lower
            .checked_sub(rad_i)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let slab_hi = evidence
            .comparator_integral_upper
            .checked_add(rad_i)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let next_lo = self
            .rate_lower
            .checked_add(slab_lo)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let next_hi = self
            .rate_upper
            .checked_add(slab_hi)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let next_count = self
            .slab_count
            .checked_add(1)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;

        // Commit only after every check succeeds.
        self.frontier_state = evidence.end_state;
        self.eta = tube.eta_out;
        self.current_time = evidence.end_time;
        self.rate_lower = next_lo;
        self.rate_upper = next_hi;
        self.slab_count = next_count;

        Ok(OdeSlabReceipt {
            frontier_time: evidence.end_time,
            eta_out: tube.eta_out,
            slab_rate_radius,
            slab_count: next_count,
        })
    }

    /// Finalize the conditional trajectory receipt by matching `endpoint` against the
    /// authoritative [`EndpointCertification`], the verifier's bound endpoints, and `expected`,
    /// then intersecting the streamed rate-integral enclosure with the endpoint-helicity enclosure.
    pub fn finalize(
        &self,
        expected: ExpectedEndpoint,
        certification: &EndpointCertification,
        endpoint: EndpointHelicityEvidence,
    ) -> Result<OdeExchangeReceipt, OdeBridgeError> {
        if endpoint != certification.endpoint {
            return Err(OdeBridgeError::UncertifiedEndpoint);
        }
        let (expected_reported_state, expected_terminal_time) = expected.target();
        let sub_err = |expected, actual| OdeBridgeError::SubjectMismatch { expected, actual };
        let scale_err = |expected, actual| OdeBridgeError::ScaleMismatch { expected, actual };
        let state_err = |expected, actual| OdeBridgeError::StateMismatch { expected, actual };
        let time_err = |expected, actual| OdeBridgeError::TerminalTimeMismatch { expected, actual };
        check_eq(expected_terminal_time, self.current_time, time_err)?;
        check_eq(self.subject, endpoint.subject, sub_err)?;
        check_eq(self.scale, endpoint.scale, scale_err)?;
        check_eq(self.initial_state, endpoint.initial_state, state_err)?;
        check_eq(
            self.frontier_state,
            endpoint.comparator_terminal_state,
            state_err,
        )?;
        check_eq(
            expected_reported_state,
            endpoint.reported_terminal_state,
            state_err,
        )?;
        check_eq(expected_terminal_time, endpoint.terminal_time, time_err)?;
        let (mut disc_lo, mut disc_hi) = match (expected, endpoint.helicity_source) {
            (
                ExpectedEndpoint::StageSequence {
                    stage_sequence: exp_seq,
                    stage_count: exp_cnt,
                    ..
                },
                EndpointHelicitySource::StageSumWithFaradayCorrection {
                    stage_work: sw,
                    faraday_correction: fc,
                },
            ) => {
                for (sub, sc, init, term, seq, cnt, dur) in [
                    (
                        sw.subject,
                        sw.scale,
                        sw.initial_state,
                        sw.reported_terminal_state,
                        sw.stage_sequence,
                        sw.stage_count,
                        sw.total_duration,
                    ),
                    (
                        fc.subject,
                        fc.scale,
                        fc.initial_state,
                        fc.reported_terminal_state,
                        fc.stage_sequence,
                        fc.stage_count,
                        fc.total_duration,
                    ),
                ] {
                    check_eq(self.subject, sub, sub_err)?;
                    check_eq(self.scale, sc, scale_err)?;
                    check_eq(self.initial_state, init, state_err)?;
                    check_eq(expected_reported_state, term, state_err)?;
                    check_eq(exp_seq, seq, |expected, actual| {
                        OdeBridgeError::StageSequenceMismatch { expected, actual }
                    })?;
                    check_eq(exp_cnt, cnt, |expected, actual| {
                        OdeBridgeError::StageCountMismatch { expected, actual }
                    })?;
                    check_eq(expected_terminal_time, dur, time_err)?;
                }
                if sw.lower > sw.upper || fc.lower > fc.upper {
                    return Err(OdeBridgeError::InvertedInterval);
                }
                if exp_cnt == 0 {
                    // An empty discrete stage sequence cannot advance time, move states, or emit nonzero sums.
                    if expected_terminal_time != 0 || self.initial_state != expected_reported_state
                    {
                        return Err(OdeBridgeError::InvalidStageHorizon {
                            terminal_time: expected_terminal_time,
                            stage_count: 0,
                            initial_state: self.initial_state,
                            reported_terminal_state: expected_reported_state,
                        });
                    }
                    if sw.lower > 0 || sw.upper < 0 || fc.lower > 0 || fc.upper < 0 {
                        return Err(OdeBridgeError::InconsistentReadoutIntervals);
                    }
                    (0, 0)
                } else {
                    if expected_terminal_time == 0 {
                        // Every native midpoint stage has strictly positive Duration, so a
                        // nonempty stage sequence cannot cover a zero horizon.
                        return Err(OdeBridgeError::InvalidStageHorizon {
                            terminal_time: 0,
                            stage_count: exp_cnt,
                            initial_state: self.initial_state,
                            reported_terminal_state: expected_reported_state,
                        });
                    }
                    if self.initial_state == expected_reported_state {
                        // Overflow-free check that the widened sum [sw.lo + fc.lo, sw.hi + fc.hi] contains 0.
                        let lo_le_zero = (sw.lower <= 0 && fc.lower <= 0)
                            || !((sw.lower > 0 && fc.lower > 0) || (sw.lower + fc.lower > 0));
                        let hi_ge_zero = (sw.upper >= 0 && fc.upper >= 0)
                            || !((sw.upper < 0 && fc.upper < 0) || (sw.upper + fc.upper < 0));
                        if !lo_le_zero || !hi_ge_zero {
                            return Err(OdeBridgeError::InconsistentReadoutIntervals);
                        }
                        (0, 0)
                    } else {
                        let lo = sw
                            .lower
                            .checked_add(fc.lower)
                            .ok_or(OdeBridgeError::ArithmeticLimit)?;
                        let hi = sw
                            .upper
                            .checked_add(fc.upper)
                            .ok_or(OdeBridgeError::ArithmeticLimit)?;
                        (lo, hi)
                    }
                }
            }
            (
                ExpectedEndpoint::Direct { .. },
                EndpointHelicitySource::DirectEndpointDifference {
                    subject,
                    scale,
                    initial_state,
                    reported_terminal_state,
                    helicity_diff_lower,
                    helicity_diff_upper,
                },
            ) => {
                check_eq(self.subject, subject, sub_err)?;
                check_eq(self.scale, scale, scale_err)?;
                check_eq(self.initial_state, initial_state, state_err)?;
                check_eq(expected_reported_state, reported_terminal_state, state_err)?;
                if expected_terminal_time == 0 {
                    // An empty chain cannot move from initial_state because every step has duration > 0.
                    check_eq(self.initial_state, expected_reported_state, state_err)?;
                }
                if helicity_diff_lower > helicity_diff_upper {
                    return Err(OdeBridgeError::InvertedInterval);
                }
                (helicity_diff_lower, helicity_diff_upper)
            }
            _ => return Err(OdeBridgeError::HelicitySourceMismatch),
        };
        if self.initial_state == expected_reported_state {
            // Identical initial and reported discrete states have exact difference H(z_0) - H(z_0) == 0.
            if disc_lo > 0 || disc_hi < 0 {
                return Err(OdeBridgeError::InconsistentReadoutIntervals);
            }
            disc_lo = 0;
            disc_hi = 0;
        }
        let rate_interval = kernel::intersect_intervals(
            self.rate_lower,
            self.rate_upper,
            self.rate_lower,
            self.rate_upper,
        )
        .ok_or(OdeBridgeError::InvertedInterval)?;

        let endpoint_eta = self
            .eta
            .checked_add(endpoint.terminal_mismatch)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let term_rad_u = kernel::endpoint_helicity_radius(
            self.helicity_cap_ch,
            self.energy_cap,
            endpoint.terminal_state_norm,
            endpoint_eta,
            self.scale.norm_scale.get(),
            self.scale.work_den.get(),
        )
        .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let init_rad_u = kernel::initial_endpoint_helicity_radius(
            self.helicity_cap_ch,
            self.energy_cap,
            self.initial_eta,
            self.scale.norm_scale.get(),
            self.scale.work_den.get(),
        )
        .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let ep_rad_u = term_rad_u
            .checked_add(init_rad_u)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let ep_rad = i128::try_from(ep_rad_u).map_err(|_| OdeBridgeError::ArithmeticLimit)?;
        let ep_lo = disc_lo
            .checked_sub(ep_rad)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let ep_hi = disc_hi
            .checked_add(ep_rad)
            .ok_or(OdeBridgeError::ArithmeticLimit)?;
        let endpoint_interval = kernel::intersect_intervals(ep_lo, ep_hi, ep_lo, ep_hi)
            .ok_or(OdeBridgeError::InvertedInterval)?;

        let intersected = kernel::intersect_intervals(
            rate_interval.lower,
            rate_interval.upper,
            endpoint_interval.lower,
            endpoint_interval.upper,
        )
        .ok_or(OdeBridgeError::InconsistentReadoutIntervals)?;

        Ok(OdeExchangeReceipt {
            subject: self.subject,
            norm_scale: self.scale.norm_scale,
            work_den: self.scale.work_den,
            terminal_time: self.current_time,
            comparator_terminal_state: self.frontier_state,
            reported_terminal_state: endpoint.reported_terminal_state,
            terminal_eta: self.eta,
            endpoint_eta,
            rate_interval,
            endpoint_interval,
            intersected,
            slab_count: self.slab_count,
        })
    }
}

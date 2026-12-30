//! Typed verification verdicts, refusal payloads, observations, and reward decomposition.

use std::fmt;

use crate::hall_ct::{HallCtDiagnostics, HallCtSpectrum};

/// High-level verification outcome of a single step or completed episode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerdictKind {
    /// All numerical, safety, budget, and mathematical certificate gates passed.
    Certified,
    /// A soundness, tolerance, safety, or mathematical bound check failed.
    Refuted,
    /// The solver or sufficient condition could not settle admissibility.
    Inconclusive,
    /// Logical operation credits were insufficient for the requested work.
    BudgetExhausted,
    /// The proposed action violated schema, domain, or task-family bounds.
    InvalidAction,
    /// Cooperative cancellation was observed before completion.
    Cancelled,
}

impl VerdictKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Certified => 0,
            Self::Refuted => 1,
            Self::Inconclusive => 2,
            Self::BudgetExhausted => 3,
            Self::InvalidAction => 4,
            Self::Cancelled => 5,
        }
    }
}

/// Outward numerical bounds recorded by the active `mhd` verifier on a certified step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum CertificateRecord {
    /// Unforced pure-Hall local ODE time-error and frozen-current uniqueness bounds.
    PureHallTemporalAndFrozen {
        /// Upper bound on local continuous-time ODE error in T.
        temporal_error_tesla: f64,
        /// Upper bound on the dimensionless local growth factor.
        temporal_growth_upper: f64,
        /// Upper bound on the frozen midpoint contraction ratio (`< 1`).
        contraction_upper: f64,
        /// Upper bound on unweighted endpoint density error in T.
        frozen_error_tesla: f64,
    },
    /// Mesh-uniform resistive Hall midpoint Jacobian coercivity bounds.
    ResistiveCoercivity {
        /// Upper bound on the Hall shear constant `L` in m/s.
        shear_bound: f64,
        /// Upper bound on the dimensionless coercivity deficit (`< 1`).
        coercivity_deficit: f64,
        /// Lower bound on the Hodge-metric minimum singular value (`> 0`).
        coercivity_margin: f64,
        /// Upper bound on the Hodge inverse norm.
        hodge_inverse_bound: f64,
        /// Upper bound on the Euclidean inverse norm.
        euclidean_inverse_bound: f64,
    },
    /// Tier-1 anchored midpoint branch continuation certificate.
    BranchWitness {
        /// Number of continuation slabs verified by `BranchVerifier`.
        slabs: u64,
        /// Outward physical Euclidean l2 endpoint error bound in Wb.
        endpoint_l2_error_wb: f64,
        /// Whether high-precision terminal point attachment succeeded.
        point_attached: bool,
    },
    /// Multi-step layered Hall wave comparison certificate from `WaveRun`.
    MaterialWave {
        /// Number of verified wave steps completed.
        steps: u64,
        /// Reference-to-graph spatial error bound in T sqrt(m).
        spatial_bound: f64,
        /// Initial sample mismatch bound in T sqrt(m).
        initial_bound: f64,
        /// Accumulated midpoint residual defect bound in T sqrt(m).
        accumulated_defect: f64,
        /// Terminal field error upper bound in T sqrt(m).
        field_error: f64,
    },
    /// Coupled 3D periodic Stokes-MHD `BigInt` energy balance within the joule limit, with optional
    /// midpoint binding.
    StokesCoupledEnergy {
        /// Number of coupled fluid-electromagnetic trials needed to accept the step.
        coupling_iterations: u32,
        /// Maximum momentum residual with the accepted Lorentz load, in m/s^2.
        max_momentum_residual: f64,
        /// Maximum absolute discrete velocity divergence, in 1/s.
        max_divergence: f64,
        /// Maximum absolute electric continuity residual, in A.
        max_current_residual_amperes: f64,
        /// Signed nearest-even discrete full-step energy balance, in J.
        energy_balance_joules: f64,
        /// Outward upper bound on the exact full-step energy balance magnitude, in J.
        energy_balance_ceiling_joules: f64,
        /// Total allocated Ohmic energy deposited during this step, in J.
        ohmic_heat_joules: f64,
        /// Total viscous dissipation integrated over this step, in J.
        viscous_dissipation_joules: f64,
        /// Tier-1 `MidpointModel` exact heat unit exponent when midpoint binding is configured.
        midpoint_heat_exponent: Option<i32>,
    },
}

/// Machine-readable breakdown of every soundness and resource gate evaluated on a step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GateReport {
    /// Primary governing-equation residual gate passed (Faraday residual for Hall-CT,
    /// coupled momentum and electric continuity residuals for periodic Stokes-MHD).
    pub faraday_ok: bool,
    /// Discrete divergence gate passed (magnetic flux for Hall-CT, velocity for Stokes-MHD).
    pub divergence_ok: bool,
    /// Discrete energy balance was within the configured limit.
    pub energy_ok: bool,
    /// Active mathematical certificate gate passed.
    pub certificate_ok: bool,
    /// Task-level physical safety envelope (peak current density or per-cell thermal hotspot) passed.
    pub safety_ok: bool,
    /// Logical operation credit budget was not exceeded.
    pub budget_ok: bool,
    /// Record from the active verifier when `certificate_ok` is `true`. Its values are outward
    /// bounds, except for Stokes-MHD, where only the energy balance ceiling is one.
    pub certificate: Option<CertificateRecord>,
}

impl GateReport {
    /// Gate report with all checks false and no certificate.
    pub const fn failed() -> Self {
        Self {
            faraday_ok: false,
            divergence_ok: false,
            energy_ok: false,
            certificate_ok: false,
            safety_ok: false,
            budget_ok: false,
            certificate: None,
        }
    }

    /// Return `true` iff every hard validity, certificate, safety, and budget gate passed.
    pub const fn all_passed(&self) -> bool {
        self.faraday_ok
            && self.divergence_ok
            && self.energy_ok
            && self.certificate_ok
            && self.safety_ok
            && self.budget_ok
            && self.certificate.is_some()
    }
}

/// Typed refusal payload preserving exact numeric failure diagnostics without string parsing.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum RefusalReason {
    /// Action violated schema, finiteness, bounds, or task-family requirements.
    InvalidAction(&'static str),
    /// Implicit midpoint iteration did not meet the Faraday residual tolerance.
    DidNotConverge {
        /// Iterations executed before stopping.
        iterations: u32,
        /// Final maximum absolute Faraday residual in Wb.
        residual: f64,
    },
    /// Discrete magnetic divergence exceeded the configured limit.
    DivergenceExceeded {
        /// Measured maximum divergence in Wb.
        actual: f64,
        /// Allowed limit in Wb.
        limit: f64,
    },
    /// Exact discrete magnetic energy balance defect exceeded the limit.
    EnergyBalanceExceeded {
        /// Outward absolute energy balance defect.
        defect: f64,
        /// Allowed limit.
        limit: f64,
    },
    /// Local continuous-time ODE error bound exceeded the step tolerance.
    TemporalToleranceExceeded {
        /// Certified upper bound in T.
        upper: f64,
        /// Allowed limit in T.
        limit: f64,
    },
    /// Normalized local temporal growth coefficient reached or exceeded `2^16`.
    TemporalGrowthExceeded {
        /// Upper bound on normalized growth.
        upper: f64,
    },
    /// Frozen midpoint contraction bound reached or exceeded one.
    NotContractive {
        /// Outward upper bound on the contraction factor.
        upper: f64,
    },
    /// Midpoint residual did not close the frozen current ball.
    FrozenResidualTooLarge,
    /// Resistive coercivity deficit reached or exceeded one, or margin fell below task floor.
    CoercivityFailed {
        /// Outward upper bound on the Hall shear constant `L`.
        shear_bound: f64,
        /// Outward upper bound on the coercivity deficit.
        coercivity_deficit: f64,
    },
    /// Analytic branch contraction bound failed at a continuation slab.
    BranchContractionFailed {
        /// Zero-based failing slab index.
        slab: u32,
        /// Outward contraction upper bound (`>= 1`).
        bound: f64,
    },
    /// Branch uniqueness radius could not bridge the incoming slab seam error.
    BranchRadiusFailed {
        /// Zero-based failing slab index.
        slab: u32,
        /// Candidate uniqueness radius capped by contraction.
        proposed_radius: f64,
        /// Incoming endpoint coordinate error from the preceding slab.
        previous_endpoint_error: f64,
    },
    /// Certified endpoint or wave error bound exceeded the task target limit.
    ErrorBoundExceeded {
        /// Certified upper bound.
        bound: f64,
        /// Allowed target ceiling.
        limit: f64,
    },
    /// Terminal point attachment was required by the action but fell back to the slab bound.
    PointAttachmentUnavailable,
    /// Task safety envelope (peak current density) was violated.
    SafetyLimitExceeded {
        /// Measured peak current density in A/m^2.
        max_current_density: f64,
        /// Allowed ceiling in A/m^2.
        limit: f64,
    },
    /// Coupled Stokes-MHD fluid-electromagnetic iteration did not converge within `coupling_iterations`.
    CouplingDidNotConverge {
        /// Completed fluid coupling trials.
        iterations: u32,
        /// Maximum endpoint momentum residual with the final trial's Lorentz load, in m/s^2.
        momentum_residual: f64,
    },
    /// Electric potential continuity solve did not converge or stagnated.
    ElectricPotentialDidNotConverge {
        /// Completed potential solver iterations.
        iterations: u32,
        /// Maximum measured absolute cell continuity residual, in A.
        residual_amperes: f64,
    },
    /// Native periodic Stokes per-density work balance defect exceeded `limits.fluid.work_balance`.
    FluidWorkBalanceExceeded {
        /// Measured absolute native per-density work balance defect.
        defect: f64,
        /// Allowed native work balance limit.
        limit: f64,
    },
    /// Coupled Stokes-MHD momentum residual exceeded the configured limit.
    MomentumResidualExceeded {
        /// Measured maximum momentum residual in m/s^2.
        residual: f64,
        /// Allowed limit in m/s^2.
        limit: f64,
    },
    /// The Ohmic heat of one cell could exceed the task thermal hotspot limit.
    ThermalHotspotExceeded {
        /// Upper bound in J on the heat that any one cell gets from the exact flow over the step, or
        /// the largest reported cell heat if that is greater.
        max_cell_heat: f64,
        /// Allowed per-cell thermal ceiling in J.
        limit: f64,
    },
    /// Tier-1 exact `MidpointModel` current/resistance replay binding failed.
    MidpointReplayFailed,
    /// Logical operation credit budget was exhausted.
    BudgetExhausted {
        /// Credits requested by the failing phase when reported by the solver, or `None` when
        /// the underlying solver reports exhaustion without a requested count.
        requested: Option<u64>,
        /// Credits remaining at refusal.
        remaining: u64,
    },
    /// Cooperative cancellation token was triggered.
    Cancelled,
    /// Nonfinite arithmetic or fixed-width quantization overflow occurred.
    NonFinite,
    /// Tier-1 or wave verifier rejected the synthesized witness.
    VerifierRejected,
}

/// Continuous objective metrics kept strictly separate from binary soundness gates.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ObjectiveScore {
    /// Dimensionless progress toward the task horizon or goal in `[0.0, 1.0]`.
    pub progress: f64,
    /// Nonnegative distance to the target state or band (`0.0` when inside target).
    /// `StokesShearControl` measures from the kinetic energy farthest outside the band that the
    /// exact flow could have, and adds the Ohmic heat in J that the exact flow may lack.
    pub target_error: f64,
    /// Nonnegative certificate slack or stability margin (higher is safer/tighter).
    pub certificate_margin: f64,
    /// Logical operation credits charged during this step or episode.
    pub work_credits: u64,
}

/// Instantaneous scalar physical diagnostics for a 3D periodic Stokes-MHD state.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StokesObservation {
    /// Current total fluid kinetic energy in J.
    pub kinetic_energy: f64,
    /// Cumulative allocated Ohmic heat deposited across accepted steps in J.
    pub cumulative_ohmic_heat: f64,
    /// Cumulative viscous dissipation integrated across accepted steps in J.
    pub cumulative_viscous_dissipation: f64,
    /// Maximum measured absolute discrete velocity divergence in 1/s.
    pub max_divergence: f64,
    /// Maximum absolute face normal velocity in m/s.
    pub max_velocity: f64,
    /// Last accepted step's Ohmic heat in J (`0.0` at step 0).
    pub last_ohmic_heat: f64,
    /// Last accepted step's viscous dissipation in J (`0.0` at step 0).
    pub last_viscous_dissipation: f64,
    /// Last accepted step's exact discrete full-step energy balance in J (`0.0` at step 0).
    pub last_energy_balance: f64,
    /// Last accepted step's maximum electric continuity residual in A (`0.0` at step 0).
    pub last_current_residual_amperes: f64,
}

/// Backend-specific physical observation payload.
#[derive(Clone, Debug, PartialEq)]
pub enum ObservationPayload {
    /// Constrained-transport Hall-MHD diagnostics and compact 3D Fourier spectrum.
    HallCt {
        /// Instantaneous scalar physical diagnostics.
        diagnostics: HallCtDiagnostics,
        /// Compact 3D Fourier spectral summary (top modes and isotropic shell power).
        spectrum: HallCtSpectrum,
    },
    /// Coupled 3D periodic Stokes-MHD scalar diagnostics and cumulative energy channels.
    Stokes(StokesObservation),
}

/// Compact deterministic observation emitted after reset and after every step.
#[derive(Clone, Debug, PartialEq)]
pub struct Observation {
    /// Current installed simulation time in seconds.
    pub time: f64,
    /// Installed simulation step count.
    pub step: u64,
    /// Target physical horizon time in seconds (`0.0` for single-shot witness tasks).
    pub horizon_time: f64,
    /// Remaining logical operation credits.
    pub remaining_budget: u64,
    /// Total logical operation credits spent so far in this episode.
    pub spent_budget: u64,
    /// Backend-specific physical diagnostics and spectral or energy summaries.
    pub payload: ObservationPayload,
}

impl Observation {
    /// Borrow Hall-CT diagnostics when this observation comes from a Hall-CT task.
    pub const fn hall_diagnostics(&self) -> Option<&HallCtDiagnostics> {
        match &self.payload {
            ObservationPayload::HallCt { diagnostics, .. } => Some(diagnostics),
            ObservationPayload::Stokes(_) => None,
        }
    }

    /// Borrow Hall-CT spectral summary when this observation comes from a Hall-CT task.
    pub const fn hall_spectrum(&self) -> Option<&HallCtSpectrum> {
        match &self.payload {
            ObservationPayload::HallCt { spectrum, .. } => Some(spectrum),
            ObservationPayload::Stokes(_) => None,
        }
    }

    /// Borrow Stokes-MHD diagnostics when this observation comes from a `StokesShearControl` task.
    pub const fn stokes(&self) -> Option<&StokesObservation> {
        match &self.payload {
            ObservationPayload::Stokes(stokes) => Some(stokes),
            ObservationPayload::HallCt { .. } => None,
        }
    }
}

/// Complete typed result of a single RLVR environment step.
#[derive(Clone, Debug, PartialEq)]
pub struct StepOutcome {
    /// High-level verdict class for this transition.
    pub verdict: VerdictKind,
    /// Detailed gate-by-gate soundness and certificate report.
    pub gates: GateReport,
    /// Structured refusal payload when `verdict != VerdictKind::Certified`.
    pub refusal: Option<RefusalReason>,
    /// Task objective metrics decoupled from the binary verification gate.
    pub objective: ObjectiveScore,
    /// Whether the episode has terminated (goal met, budget exhausted, or step cap reached).
    pub done: bool,
    /// Post-step observation (identical to pre-step state on transactional rollback).
    pub observation: Observation,
}

impl StepOutcome {
    /// Return `true` iff the step was certified and every hard gate passed.
    pub const fn is_certified(&self) -> bool {
        matches!(self.verdict, VerdictKind::Certified) && self.gates.all_passed()
    }
}

/// Canonical SHA-256 digest binding a task specification, initial state, and action trace.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct TranscriptDigest(pub [u8; 32]);

impl TranscriptDigest {
    /// Raw 32-byte SHA-256 digest.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Lowercase hexadecimal representation (64 ASCII characters).
    pub fn to_hex(&self) -> String {
        let mut out = String::with_capacity(64);
        for byte in self.0 {
            use std::fmt::Write as _;
            let _ = write!(&mut out, "{byte:02x}");
        }
        out
    }
}

impl fmt::Debug for TranscriptDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TranscriptDigest({})", self.to_hex())
    }
}

impl fmt::Display for TranscriptDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Episode-level verifiable grading record returned at any point or episode end.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EpisodeVerdict {
    /// `true` iff the episode achieved its task goal with every accepted step certified.
    pub verified: bool,
    /// Terminal verdict class for the episode.
    pub verdict: VerdictKind,
    /// Total actions submitted to `step`.
    pub steps_attempted: u64,
    /// Number of steps accepted and certified.
    pub steps_accepted: u64,
    /// Number of steps refused or invalid (transactional rollbacks).
    pub steps_refused: u64,
    /// Total logical operation credits billed across accepted and refused attempts.
    pub total_work_credits: u64,
    /// Terminal objective summary.
    pub terminal_objective: ObjectiveScore,
    /// Largest value over accepted steps of the quantity listed for each task family, or `0.0`
    /// if none.
    ///
    /// `AdaptiveWhistler`: the larger of the time error bound and the midpoint solution error
    /// bound of a single step, in T. `ResistiveControl`: dimensionless coercivity deficit.
    /// `BranchWitnessSynthesis`: endpoint error, in Wb. `MaterialWaveDesign`: field error, in
    /// T sqrt(m). Seeded tasks of that family are decided by the accumulated defect instead.
    /// `StokesShearControl`: energy balance ceiling, in J.
    pub worst_certified_error: f64,
    /// Canonical SHA-256 digest binding `(task, seed, initial_state, actions)`.
    pub transcript_digest: TranscriptDigest,
}

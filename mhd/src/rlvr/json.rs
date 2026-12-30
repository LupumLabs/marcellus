//! Zero-dependency strict RFC 8259 JSON serialization and bounded schema parsing for RLVR agents.
//!
//! Enables external LLM policies, Python harnesses, and CLI graders to exchange
//! [`Action`], [`Observation`], [`StepOutcome`], [`EpisodeVerdict`], and [`SuiteReport`]
//! values over stdio or HTTP without adding external serialization dependencies.

use std::fmt::Write as _;

use crate::hall_ct::{HallCtDiagnostics, HallCtMode, HallCtSpectrum};

use super::{
    Action, CertificateRecord, CoilDrive, Difficulty, EpisodeSummary, EpisodeVerdict, FamilyReport,
    GateReport, MAX_COIL_DRIVES, MAX_DESIGN_CELLS, ObjectiveScore, Observation, ObservationPayload,
    RefusalReason, RlvrError, SolverProposal, StepOutcome, StokesObservation, SuiteReport,
    TaskKind, VerdictKind,
};

/// Maximum UTF-8 byte length admitted by [`Action::from_json`].
pub const MAX_JSON_BYTES: usize = 65_536;

/// Maximum JSON container nesting depth admitted by [`Action::from_json`].
pub const MAX_JSON_DEPTH: usize = 16;

/// Maximum key/value fields admitted in any single JSON object during parsing.
const MAX_JSON_FIELDS: usize = 32;

/// Maximum decoded UTF-8 byte length of a single JSON string literal during action parsing.
const MAX_JSON_STRING_BYTES: usize = 256;

/// Maximum decoded UTF-8 byte length of any JSON object key across all RLVR parsers.
const MAX_JSON_KEY_BYTES: usize = 64;

/// Maximum total JSON values admitted during action parsing.
const DEFAULT_MAX_JSON_NODES: usize = 256;

/// Maximum JSON array length admitted during action parsing.
const MAX_JSON_ARRAY_LEN: usize = MAX_DESIGN_CELLS;

impl Action {
    /// Serialize this action into strict RFC 8259 JSON.
    ///
    /// Rejects actions exceeding nested resource caps or containing nonfinite floats.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        self.check_resource_caps()?;
        let mut w = JsonWriter::new(128)?;
        write_action(&mut w, self)?;
        Ok(w.finish())
    }

    /// Parse an [`Action`] from strict RFC 8259 JSON under hard byte, depth, and array caps.
    ///
    /// Rejects trailing bytes, duplicate object keys, unknown fields, nonfinite numbers,
    /// invalid integer ranges, and arrays exceeding [`MAX_COIL_DRIVES`] or [`MAX_DESIGN_CELLS`].
    /// Object keys may appear in any order.
    pub fn from_json(input: &str) -> Result<Self, RlvrError> {
        if input.len() > MAX_JSON_BYTES {
            return Err(RlvrError::InvalidJson("JSON input exceeds byte limit"));
        }
        let mut parser = JsonParser::new(input);
        let root = parser.parse_value(0)?;
        parser.skip_ws();
        if !parser.is_eof() {
            return Err(RlvrError::InvalidJson("unexpected trailing characters"));
        }
        decode_action(&root)
    }
}

impl Observation {
    /// Serialize this observation into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(512)?;
        write_observation(&mut w, self)?;
        Ok(w.finish())
    }
}

impl StepOutcome {
    /// Serialize this step outcome (verdict, gates, refusal, objective, done, observation) into JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(768)?;
        write_step_outcome(&mut w, self)?;
        Ok(w.finish())
    }
}

impl EpisodeVerdict {
    /// Serialize this episode-level grading record into strict RFC 8259 JSON.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let mut w = JsonWriter::new(384)?;
        write_episode_verdict(&mut w, self)?;
        Ok(w.finish())
    }
}

impl SuiteReport {
    /// Serialize this aggregate benchmark suite report into strict RFC 8259 JSON.
    ///
    /// Full-width `u64` fields (including split-derived `seed` and work-credit counters) are
    /// emitted as exact JSON integers; consumers reconstructing episode seeds should parse
    /// integers with 64-bit precision rather than binary64-only JSON number decoding.
    pub fn to_json(&self) -> Result<String, RlvrError> {
        let cap = 512usize.saturating_add(self.episodes.len().saturating_mul(256));
        let mut w = JsonWriter::new(cap)?;
        write_suite_report(&mut w, self)?;
        Ok(w.finish())
    }
}

// ============================================================================
// Strict RFC 8259 JSON writer (zero dependencies, fallible growth)
// ============================================================================

pub(super) struct JsonWriter {
    buf: String,
    scratch: String,
}

impl JsonWriter {
    pub(super) fn new(cap: usize) -> Result<Self, RlvrError> {
        let mut buf = String::new();
        buf.try_reserve(cap).map_err(|_| RlvrError::Allocation)?;
        let mut scratch = String::new();
        scratch.try_reserve(64).map_err(|_| RlvrError::Allocation)?;
        Ok(Self { buf, scratch })
    }

    pub(super) fn finish(self) -> String {
        self.buf
    }

    pub(super) fn push_raw(&mut self, s: &str) -> Result<(), RlvrError> {
        self.buf
            .try_reserve(s.len())
            .map_err(|_| RlvrError::Allocation)?;
        self.buf.push_str(s);
        Ok(())
    }

    pub(super) fn push_char(&mut self, ch: char) -> Result<(), RlvrError> {
        self.buf
            .try_reserve(ch.len_utf8())
            .map_err(|_| RlvrError::Allocation)?;
        self.buf.push(ch);
        Ok(())
    }

    pub(super) fn write_key(&mut self, first: &mut bool, key: &str) -> Result<(), RlvrError> {
        if !*first {
            self.push_char(',')?;
        }
        *first = false;
        self.write_str(key)?;
        self.push_char(':')
    }

    pub(super) fn write_str(&mut self, s: &str) -> Result<(), RlvrError> {
        self.push_char('"')?;
        for ch in s.chars() {
            match ch {
                '"' => self.push_raw("\\\"")?,
                '\\' => self.push_raw("\\\\")?,
                '\u{0008}' => self.push_raw("\\b")?,
                '\u{000C}' => self.push_raw("\\f")?,
                '\n' => self.push_raw("\\n")?,
                '\r' => self.push_raw("\\r")?,
                '\t' => self.push_raw("\\t")?,
                c if (c as u32) < 0x20 => {
                    self.scratch.clear();
                    let _ = write!(&mut self.scratch, "\\u{:04x}", c as u32);
                    let tmp = self.scratch.as_str();
                    self.buf
                        .try_reserve(tmp.len())
                        .map_err(|_| RlvrError::Allocation)?;
                    self.buf.push_str(tmp);
                }
                c => self.push_char(c)?,
            }
        }
        self.push_char('"')
    }

    pub(super) fn write_bool(&mut self, v: bool) -> Result<(), RlvrError> {
        self.push_raw(if v { "true" } else { "false" })
    }

    pub(super) fn write_null(&mut self) -> Result<(), RlvrError> {
        self.push_raw("null")
    }

    pub(super) fn write_u64(&mut self, v: u64) -> Result<(), RlvrError> {
        self.scratch.clear();
        let _ = write!(&mut self.scratch, "{v}");
        let tmp = self.scratch.as_str();
        self.buf
            .try_reserve(tmp.len())
            .map_err(|_| RlvrError::Allocation)?;
        self.buf.push_str(tmp);
        Ok(())
    }

    pub(super) fn write_i64(&mut self, v: i64) -> Result<(), RlvrError> {
        self.scratch.clear();
        let _ = write!(&mut self.scratch, "{v}");
        let tmp = self.scratch.as_str();
        self.buf
            .try_reserve(tmp.len())
            .map_err(|_| RlvrError::Allocation)?;
        self.buf.push_str(tmp);
        Ok(())
    }

    pub(super) fn write_f64(&mut self, v: f64) -> Result<(), RlvrError> {
        if !v.is_finite() {
            return Err(RlvrError::InvalidJson("nonfinite floating-point value"));
        }
        // Normalize -0.0 to 0.0 and use compact scientific notation for extreme magnitudes
        // so serialized floats stay compact while preserving exact Ryū round-trip bits.
        let canon = if v == 0.0 { 0.0 } else { v };
        self.scratch.clear();
        let mag = canon.abs();
        if canon == 0.0 || (1e-4..1e12).contains(&mag) {
            let _ = write!(&mut self.scratch, "{canon}");
        } else {
            let _ = write!(&mut self.scratch, "{canon:e}");
        }
        let tmp = self.scratch.as_str();
        self.buf
            .try_reserve(tmp.len())
            .map_err(|_| RlvrError::Allocation)?;
        self.buf.push_str(tmp);
        Ok(())
    }

    pub(super) fn write_f64_slice(&mut self, values: &[f64]) -> Result<(), RlvrError> {
        self.push_char('[')?;
        for (i, &v) in values.iter().enumerate() {
            if i > 0 {
                self.push_char(',')?;
            }
            self.write_f64(v)?;
        }
        self.push_char(']')
    }

    fn write_i32_array3(&mut self, values: [i32; 3]) -> Result<(), RlvrError> {
        self.push_char('[')?;
        for (i, v) in values.into_iter().enumerate() {
            if i > 0 {
                self.push_char(',')?;
            }
            self.write_i64(i64::from(v))?;
        }
        self.push_char(']')
    }

    fn write_usize_array3(&mut self, values: [usize; 3]) -> Result<(), RlvrError> {
        self.push_char('[')?;
        for (i, v) in values.into_iter().enumerate() {
            if i > 0 {
                self.push_char(',')?;
            }
            self.write_u64(v as u64)?;
        }
        self.push_char(']')
    }
}

pub(super) const fn task_kind_str(kind: TaskKind) -> &'static str {
    match kind {
        TaskKind::AdaptiveWhistler => "adaptive_whistler",
        TaskKind::ResistiveControl => "resistive_control",
        TaskKind::BranchWitnessSynthesis => "branch_witness_synthesis",
        TaskKind::MaterialWaveDesign => "material_wave_design",
        TaskKind::StokesShearControl => "stokes_shear_control",
    }
}

pub(super) const fn difficulty_str(diff: Difficulty) -> &'static str {
    match diff {
        Difficulty::Easy => "easy",
        Difficulty::Medium => "medium",
        Difficulty::Hard => "hard",
    }
}

const fn verdict_kind_str(verdict: VerdictKind) -> &'static str {
    match verdict {
        VerdictKind::Certified => "certified",
        VerdictKind::Refuted => "refuted",
        VerdictKind::Inconclusive => "inconclusive",
        VerdictKind::BudgetExhausted => "budget_exhausted",
        VerdictKind::InvalidAction => "invalid_action",
        VerdictKind::Cancelled => "cancelled",
    }
}

fn write_solver(w: &mut JsonWriter, solver: SolverProposal) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match solver {
        SolverProposal::Picard => {
            w.write_key(&mut first, "kind")?;
            w.write_str("picard")?;
        }
        SolverProposal::Anderson { depth } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("anderson")?;
            w.write_key(&mut first, "depth")?;
            w.write_u64(u64::from(depth))?;
        }
        SolverProposal::Newton { krylov_dim } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("newton")?;
            w.write_key(&mut first, "krylov_dim")?;
            w.write_u64(u64::from(krylov_dim))?;
        }
        SolverProposal::NewtonBackground {
            krylov_dim,
            background_k,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("newton_background")?;
            w.write_key(&mut first, "krylov_dim")?;
            w.write_u64(u64::from(krylov_dim))?;
            w.write_key(&mut first, "background_k")?;
            w.write_f64(background_k)?;
        }
    }
    w.push_char('}')
}

fn write_coil_drive(w: &mut JsonWriter, drive: CoilDrive) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "axis")?;
    w.write_u64(u64::from(drive.axis))?;
    w.write_key(&mut first, "wavevector")?;
    w.write_i32_array3(drive.wavevector.map(i32::from))?;
    w.write_key(&mut first, "amplitude")?;
    w.write_f64(drive.amplitude)?;
    w.write_key(&mut first, "phase_rad")?;
    w.write_f64(drive.phase_rad)?;
    w.push_char('}')
}

pub(super) fn write_action(w: &mut JsonWriter, action: &Action) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match action {
        Action::AdaptiveStep {
            timestep,
            solver,
            relaxation,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("adaptive_step")?;
            w.write_key(&mut first, "timestep")?;
            w.write_f64(*timestep)?;
            w.write_key(&mut first, "solver")?;
            write_solver(w, *solver)?;
            w.write_key(&mut first, "relaxation")?;
            w.write_f64(*relaxation)?;
        }
        Action::DrivenStep {
            timestep,
            solver,
            relaxation,
            drives,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("driven_step")?;
            w.write_key(&mut first, "timestep")?;
            w.write_f64(*timestep)?;
            w.write_key(&mut first, "solver")?;
            write_solver(w, *solver)?;
            w.write_key(&mut first, "relaxation")?;
            w.write_f64(*relaxation)?;
            w.write_key(&mut first, "drives")?;
            w.push_char('[')?;
            for (i, &drive) in drives.iter().enumerate() {
                if i > 0 {
                    w.push_char(',')?;
                }
                write_coil_drive(w, drive)?;
            }
            w.push_char(']')?;
        }
        Action::BranchWitness {
            slabs,
            attach_point,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("branch_witness")?;
            w.write_key(&mut first, "slabs")?;
            w.write_u64(u64::from(*slabs))?;
            w.write_key(&mut first, "attach_point")?;
            w.write_bool(*attach_point)?;
        }
        Action::MaterialProfile {
            hall_coefficients,
            timestep,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("material_profile")?;
            w.write_key(&mut first, "hall_coefficients")?;
            w.write_f64_slice(hall_coefficients)?;
            w.write_key(&mut first, "timestep")?;
            w.write_f64(*timestep)?;
        }
        Action::StokesStep {
            timestep,
            induction,
            anderson_depth,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("stokes_step")?;
            w.write_key(&mut first, "timestep")?;
            w.write_f64(*timestep)?;
            w.write_key(&mut first, "induction")?;
            w.write_f64_slice(induction)?;
            w.write_key(&mut first, "anderson_depth")?;
            w.write_u64(u64::from(*anderson_depth))?;
        }
    }
    w.push_char('}')
}

fn write_hall_diagnostics(w: &mut JsonWriter, d: &HallCtDiagnostics) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "time")?;
    w.write_f64(d.time)?;
    w.write_key(&mut first, "step")?;
    w.write_u64(d.step)?;
    w.write_key(&mut first, "magnetic_energy")?;
    w.write_f64(d.magnetic_energy)?;
    w.write_key(&mut first, "fluctuation_energy")?;
    w.write_f64(d.fluctuation_energy)?;
    w.write_key(&mut first, "guide_flux")?;
    w.write_f64_slice(&d.guide_flux)?;
    w.write_key(&mut first, "ohmic_power")?;
    w.write_f64(d.ohmic_power)?;
    w.write_key(&mut first, "max_divergence")?;
    w.write_f64(d.max_divergence)?;
    w.write_key(&mut first, "max_magnetic_field")?;
    w.write_f64(d.max_magnetic_field)?;
    w.write_key(&mut first, "max_current_density")?;
    w.write_f64(d.max_current_density)?;
    w.write_key(&mut first, "hall_parameter")?;
    match d.hall_parameter {
        Some(v) => w.write_f64(v)?,
        None => w.write_null()?,
    }
    w.push_char('}')
}

fn write_hall_mode(w: &mut JsonWriter, m: &HallCtMode) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "wavevector")?;
    w.write_i32_array3(m.wavevector)?;
    w.write_key(&mut first, "wavenumber_sq")?;
    w.write_u64(m.wavenumber_sq)?;
    w.write_key(&mut first, "amplitude")?;
    w.write_f64(m.amplitude)?;
    w.write_key(&mut first, "phase_rad")?;
    w.write_f64(m.phase_rad)?;
    w.write_key(&mut first, "energy_fraction")?;
    w.write_f64(m.energy_fraction)?;
    w.push_char('}')
}

fn write_hall_spectrum(w: &mut JsonWriter, s: &HallCtSpectrum) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "extents")?;
    w.write_usize_array3(s.extents)?;
    w.write_key(&mut first, "dc_power")?;
    w.write_f64(s.dc_power)?;
    w.write_key(&mut first, "total_fluctuation_power")?;
    w.write_f64(s.total_fluctuation_power)?;
    w.write_key(&mut first, "shell_power")?;
    w.write_f64_slice(&s.shell_power)?;
    w.write_key(&mut first, "dominant_modes")?;
    w.push_char('[')?;
    for (i, m) in s.dominant_modes.iter().enumerate() {
        if i > 0 {
            w.push_char(',')?;
        }
        write_hall_mode(w, m)?;
    }
    w.push_char(']')?;
    w.push_char('}')
}

fn write_stokes_observation(w: &mut JsonWriter, s: &StokesObservation) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "kinetic_energy")?;
    w.write_f64(s.kinetic_energy)?;
    w.write_key(&mut first, "cumulative_ohmic_heat")?;
    w.write_f64(s.cumulative_ohmic_heat)?;
    w.write_key(&mut first, "cumulative_viscous_dissipation")?;
    w.write_f64(s.cumulative_viscous_dissipation)?;
    w.write_key(&mut first, "max_divergence")?;
    w.write_f64(s.max_divergence)?;
    w.write_key(&mut first, "max_velocity")?;
    w.write_f64(s.max_velocity)?;
    w.write_key(&mut first, "last_ohmic_heat")?;
    w.write_f64(s.last_ohmic_heat)?;
    w.write_key(&mut first, "last_viscous_dissipation")?;
    w.write_f64(s.last_viscous_dissipation)?;
    w.write_key(&mut first, "last_energy_balance")?;
    w.write_f64(s.last_energy_balance)?;
    w.write_key(&mut first, "last_current_residual_amperes")?;
    w.write_f64(s.last_current_residual_amperes)?;
    w.push_char('}')
}

pub(super) fn write_observation(w: &mut JsonWriter, obs: &Observation) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "time")?;
    w.write_f64(obs.time)?;
    w.write_key(&mut first, "step")?;
    w.write_u64(obs.step)?;
    w.write_key(&mut first, "horizon_time")?;
    w.write_f64(obs.horizon_time)?;
    w.write_key(&mut first, "remaining_budget")?;
    w.write_u64(obs.remaining_budget)?;
    w.write_key(&mut first, "spent_budget")?;
    w.write_u64(obs.spent_budget)?;
    w.write_key(&mut first, "payload")?;
    w.push_char('{')?;
    let mut p_first = true;
    match &obs.payload {
        ObservationPayload::HallCt {
            diagnostics,
            spectrum,
        } => {
            w.write_key(&mut p_first, "kind")?;
            w.write_str("hall_ct")?;
            w.write_key(&mut p_first, "diagnostics")?;
            write_hall_diagnostics(w, diagnostics)?;
            w.write_key(&mut p_first, "spectrum")?;
            write_hall_spectrum(w, spectrum)?;
        }
        ObservationPayload::Stokes(stokes) => {
            w.write_key(&mut p_first, "kind")?;
            w.write_str("stokes")?;
            w.write_key(&mut p_first, "stokes")?;
            write_stokes_observation(w, stokes)?;
        }
    }
    w.push_char('}')?;
    w.push_char('}')
}

fn write_certificate(w: &mut JsonWriter, cert: &CertificateRecord) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match cert {
        CertificateRecord::PureHallTemporalAndFrozen {
            temporal_error_tesla,
            temporal_growth_upper,
            contraction_upper,
            frozen_error_tesla,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("pure_hall_temporal_and_frozen")?;
            w.write_key(&mut first, "temporal_error_tesla")?;
            w.write_f64(*temporal_error_tesla)?;
            w.write_key(&mut first, "temporal_growth_upper")?;
            w.write_f64(*temporal_growth_upper)?;
            w.write_key(&mut first, "contraction_upper")?;
            w.write_f64(*contraction_upper)?;
            w.write_key(&mut first, "frozen_error_tesla")?;
            w.write_f64(*frozen_error_tesla)?;
        }
        CertificateRecord::ResistiveCoercivity {
            shear_bound,
            coercivity_deficit,
            coercivity_margin,
            hodge_inverse_bound,
            euclidean_inverse_bound,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("resistive_coercivity")?;
            w.write_key(&mut first, "shear_bound")?;
            w.write_f64(*shear_bound)?;
            w.write_key(&mut first, "coercivity_deficit")?;
            w.write_f64(*coercivity_deficit)?;
            w.write_key(&mut first, "coercivity_margin")?;
            w.write_f64(*coercivity_margin)?;
            w.write_key(&mut first, "hodge_inverse_bound")?;
            w.write_f64(*hodge_inverse_bound)?;
            w.write_key(&mut first, "euclidean_inverse_bound")?;
            w.write_f64(*euclidean_inverse_bound)?;
        }
        CertificateRecord::BranchWitness {
            slabs,
            endpoint_l2_error_wb,
            point_attached,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("branch_witness")?;
            w.write_key(&mut first, "slabs")?;
            w.write_u64(*slabs)?;
            w.write_key(&mut first, "endpoint_l2_error_wb")?;
            w.write_f64(*endpoint_l2_error_wb)?;
            w.write_key(&mut first, "point_attached")?;
            w.write_bool(*point_attached)?;
        }
        CertificateRecord::MaterialWave {
            steps,
            spatial_bound,
            initial_bound,
            accumulated_defect,
            field_error,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("material_wave")?;
            w.write_key(&mut first, "steps")?;
            w.write_u64(*steps)?;
            w.write_key(&mut first, "spatial_bound")?;
            w.write_f64(*spatial_bound)?;
            w.write_key(&mut first, "initial_bound")?;
            w.write_f64(*initial_bound)?;
            w.write_key(&mut first, "accumulated_defect")?;
            w.write_f64(*accumulated_defect)?;
            w.write_key(&mut first, "field_error")?;
            w.write_f64(*field_error)?;
        }
        CertificateRecord::StokesCoupledEnergy {
            coupling_iterations,
            max_momentum_residual,
            max_divergence,
            max_current_residual_amperes,
            energy_balance_joules,
            energy_balance_ceiling_joules,
            ohmic_heat_joules,
            viscous_dissipation_joules,
            midpoint_heat_exponent,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("stokes_coupled_energy")?;
            w.write_key(&mut first, "coupling_iterations")?;
            w.write_u64(u64::from(*coupling_iterations))?;
            w.write_key(&mut first, "max_momentum_residual")?;
            w.write_f64(*max_momentum_residual)?;
            w.write_key(&mut first, "max_divergence")?;
            w.write_f64(*max_divergence)?;
            w.write_key(&mut first, "max_current_residual_amperes")?;
            w.write_f64(*max_current_residual_amperes)?;
            w.write_key(&mut first, "energy_balance_joules")?;
            w.write_f64(*energy_balance_joules)?;
            w.write_key(&mut first, "energy_balance_ceiling_joules")?;
            w.write_f64(*energy_balance_ceiling_joules)?;
            w.write_key(&mut first, "ohmic_heat_joules")?;
            w.write_f64(*ohmic_heat_joules)?;
            w.write_key(&mut first, "viscous_dissipation_joules")?;
            w.write_f64(*viscous_dissipation_joules)?;
            w.write_key(&mut first, "midpoint_heat_exponent")?;
            match midpoint_heat_exponent {
                Some(exp) => w.write_i64(i64::from(*exp))?,
                None => w.write_null()?,
            }
        }
    }
    w.push_char('}')
}

fn write_gate_report(w: &mut JsonWriter, g: &GateReport) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "faraday_ok")?;
    w.write_bool(g.faraday_ok)?;
    w.write_key(&mut first, "divergence_ok")?;
    w.write_bool(g.divergence_ok)?;
    w.write_key(&mut first, "energy_ok")?;
    w.write_bool(g.energy_ok)?;
    w.write_key(&mut first, "certificate_ok")?;
    w.write_bool(g.certificate_ok)?;
    w.write_key(&mut first, "safety_ok")?;
    w.write_bool(g.safety_ok)?;
    w.write_key(&mut first, "budget_ok")?;
    w.write_bool(g.budget_ok)?;
    w.write_key(&mut first, "certificate")?;
    match &g.certificate {
        Some(cert) => write_certificate(w, cert)?,
        None => w.write_null()?,
    }
    w.push_char('}')
}

fn write_refusal(w: &mut JsonWriter, r: &RefusalReason) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    match r {
        RefusalReason::InvalidAction(msg) => {
            w.write_key(&mut first, "kind")?;
            w.write_str("invalid_action")?;
            w.write_key(&mut first, "message")?;
            w.write_str(msg)?;
        }
        RefusalReason::DidNotConverge {
            iterations,
            residual,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("did_not_converge")?;
            w.write_key(&mut first, "iterations")?;
            w.write_u64(u64::from(*iterations))?;
            w.write_key(&mut first, "residual")?;
            w.write_f64(*residual)?;
        }
        RefusalReason::DivergenceExceeded { actual, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("divergence_exceeded")?;
            w.write_key(&mut first, "actual")?;
            w.write_f64(*actual)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::EnergyBalanceExceeded { defect, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("energy_balance_exceeded")?;
            w.write_key(&mut first, "defect")?;
            w.write_f64(*defect)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::TemporalToleranceExceeded { upper, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("temporal_tolerance_exceeded")?;
            w.write_key(&mut first, "upper")?;
            w.write_f64(*upper)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::TemporalGrowthExceeded { upper } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("temporal_growth_exceeded")?;
            w.write_key(&mut first, "upper")?;
            w.write_f64(*upper)?;
        }
        RefusalReason::NotContractive { upper } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("not_contractive")?;
            w.write_key(&mut first, "upper")?;
            w.write_f64(*upper)?;
        }
        RefusalReason::FrozenResidualTooLarge => {
            w.write_key(&mut first, "kind")?;
            w.write_str("frozen_residual_too_large")?;
        }
        RefusalReason::CoercivityFailed {
            shear_bound,
            coercivity_deficit,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("coercivity_failed")?;
            w.write_key(&mut first, "shear_bound")?;
            w.write_f64(*shear_bound)?;
            w.write_key(&mut first, "coercivity_deficit")?;
            w.write_f64(*coercivity_deficit)?;
        }
        RefusalReason::BranchContractionFailed { slab, bound } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("branch_contraction_failed")?;
            w.write_key(&mut first, "slab")?;
            w.write_u64(u64::from(*slab))?;
            w.write_key(&mut first, "bound")?;
            w.write_f64(*bound)?;
        }
        RefusalReason::BranchRadiusFailed {
            slab,
            proposed_radius,
            previous_endpoint_error,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("branch_radius_failed")?;
            w.write_key(&mut first, "slab")?;
            w.write_u64(u64::from(*slab))?;
            w.write_key(&mut first, "proposed_radius")?;
            w.write_f64(*proposed_radius)?;
            w.write_key(&mut first, "previous_endpoint_error")?;
            w.write_f64(*previous_endpoint_error)?;
        }
        RefusalReason::ErrorBoundExceeded { bound, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("error_bound_exceeded")?;
            w.write_key(&mut first, "bound")?;
            w.write_f64(*bound)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::PointAttachmentUnavailable => {
            w.write_key(&mut first, "kind")?;
            w.write_str("point_attachment_unavailable")?;
        }
        RefusalReason::SafetyLimitExceeded {
            max_current_density,
            limit,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("safety_limit_exceeded")?;
            w.write_key(&mut first, "max_current_density")?;
            w.write_f64(*max_current_density)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::CouplingDidNotConverge {
            iterations,
            momentum_residual,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("coupling_did_not_converge")?;
            w.write_key(&mut first, "iterations")?;
            w.write_u64(u64::from(*iterations))?;
            w.write_key(&mut first, "momentum_residual")?;
            w.write_f64(*momentum_residual)?;
        }
        RefusalReason::ElectricPotentialDidNotConverge {
            iterations,
            residual_amperes,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("electric_potential_did_not_converge")?;
            w.write_key(&mut first, "iterations")?;
            w.write_u64(u64::from(*iterations))?;
            w.write_key(&mut first, "residual_amperes")?;
            w.write_f64(*residual_amperes)?;
        }
        RefusalReason::FluidWorkBalanceExceeded { defect, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("fluid_work_balance_exceeded")?;
            w.write_key(&mut first, "defect")?;
            w.write_f64(*defect)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::MomentumResidualExceeded { residual, limit } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("momentum_residual_exceeded")?;
            w.write_key(&mut first, "residual")?;
            w.write_f64(*residual)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::ThermalHotspotExceeded {
            max_cell_heat,
            limit,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("thermal_hotspot_exceeded")?;
            w.write_key(&mut first, "max_cell_heat")?;
            w.write_f64(*max_cell_heat)?;
            w.write_key(&mut first, "limit")?;
            w.write_f64(*limit)?;
        }
        RefusalReason::MidpointReplayFailed => {
            w.write_key(&mut first, "kind")?;
            w.write_str("midpoint_replay_failed")?;
        }
        RefusalReason::BudgetExhausted {
            requested,
            remaining,
        } => {
            w.write_key(&mut first, "kind")?;
            w.write_str("budget_exhausted")?;
            w.write_key(&mut first, "requested")?;
            match requested {
                Some(req) => w.write_u64(*req)?,
                None => w.write_null()?,
            }
            w.write_key(&mut first, "remaining")?;
            w.write_u64(*remaining)?;
        }
        RefusalReason::Cancelled => {
            w.write_key(&mut first, "kind")?;
            w.write_str("cancelled")?;
        }
        RefusalReason::NonFinite => {
            w.write_key(&mut first, "kind")?;
            w.write_str("non_finite")?;
        }
        RefusalReason::VerifierRejected => {
            w.write_key(&mut first, "kind")?;
            w.write_str("verifier_rejected")?;
        }
    }
    w.push_char('}')
}

fn write_objective(w: &mut JsonWriter, obj: &ObjectiveScore) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "progress")?;
    w.write_f64(obj.progress)?;
    w.write_key(&mut first, "target_error")?;
    w.write_f64(obj.target_error)?;
    w.write_key(&mut first, "certificate_margin")?;
    w.write_f64(obj.certificate_margin)?;
    w.write_key(&mut first, "work_credits")?;
    w.write_u64(obj.work_credits)?;
    w.push_char('}')
}

pub(super) fn write_step_outcome(w: &mut JsonWriter, out: &StepOutcome) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "verdict")?;
    w.write_str(verdict_kind_str(out.verdict))?;
    w.write_key(&mut first, "gates")?;
    write_gate_report(w, &out.gates)?;
    w.write_key(&mut first, "refusal")?;
    match &out.refusal {
        Some(r) => write_refusal(w, r)?,
        None => w.write_null()?,
    }
    w.write_key(&mut first, "objective")?;
    write_objective(w, &out.objective)?;
    w.write_key(&mut first, "done")?;
    w.write_bool(out.done)?;
    w.write_key(&mut first, "observation")?;
    write_observation(w, &out.observation)?;
    w.push_char('}')
}

pub(super) fn write_episode_verdict(
    w: &mut JsonWriter,
    v: &EpisodeVerdict,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "verified")?;
    w.write_bool(v.verified)?;
    w.write_key(&mut first, "verdict")?;
    w.write_str(verdict_kind_str(v.verdict))?;
    w.write_key(&mut first, "steps_attempted")?;
    w.write_u64(v.steps_attempted)?;
    w.write_key(&mut first, "steps_accepted")?;
    w.write_u64(v.steps_accepted)?;
    w.write_key(&mut first, "steps_refused")?;
    w.write_u64(v.steps_refused)?;
    w.write_key(&mut first, "total_work_credits")?;
    w.write_u64(v.total_work_credits)?;
    w.write_key(&mut first, "terminal_objective")?;
    write_objective(w, &v.terminal_objective)?;
    w.write_key(&mut first, "worst_certified_error")?;
    w.write_f64(v.worst_certified_error)?;
    w.write_key(&mut first, "transcript_digest")?;
    w.write_str(&v.transcript_digest.to_hex())?;
    w.push_char('}')
}

fn write_family_report(w: &mut JsonWriter, fam: &FamilyReport) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "kind")?;
    w.write_str(task_kind_str(fam.kind))?;
    w.write_key(&mut first, "difficulty")?;
    w.write_str(difficulty_str(fam.difficulty))?;
    w.write_key(&mut first, "episodes")?;
    w.write_u64(fam.episodes as u64)?;
    w.write_key(&mut first, "verified_count")?;
    w.write_u64(fam.verified_count as u64)?;
    w.write_key(&mut first, "pass_rate")?;
    w.write_f64(fam.pass_rate)?;
    w.write_key(&mut first, "total_work_credits")?;
    w.write_u64(fam.total_work_credits)?;
    w.write_key(&mut first, "mean_work_credits")?;
    w.write_f64(fam.mean_work_credits)?;
    w.write_key(&mut first, "worst_certified_error")?;
    w.write_f64(fam.worst_certified_error)?;
    w.push_char('}')
}

fn write_episode_summary(w: &mut JsonWriter, ep: &EpisodeSummary) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "kind")?;
    w.write_str(task_kind_str(ep.kind))?;
    w.write_key(&mut first, "difficulty")?;
    w.write_str(difficulty_str(ep.difficulty))?;
    w.write_key(&mut first, "index")?;
    w.write_u64(ep.index)?;
    w.write_key(&mut first, "seed")?;
    w.write_u64(ep.seed)?;
    w.write_key(&mut first, "verdict")?;
    write_episode_verdict(w, &ep.verdict)?;
    w.push_char('}')
}

pub(super) fn write_suite_report(
    w: &mut JsonWriter,
    report: &SuiteReport,
) -> Result<(), RlvrError> {
    w.push_char('{')?;
    let mut first = true;
    w.write_key(&mut first, "split")?;
    w.write_str(report.split.as_str())?;
    w.write_key(&mut first, "total_episodes")?;
    w.write_u64(report.total_episodes as u64)?;
    w.write_key(&mut first, "verified_episodes")?;
    w.write_u64(report.verified_episodes as u64)?;
    w.write_key(&mut first, "pass_rate")?;
    w.write_f64(report.pass_rate)?;
    w.write_key(&mut first, "total_work_credits")?;
    w.write_u64(report.total_work_credits)?;
    w.write_key(&mut first, "mean_work_credits")?;
    w.write_f64(report.mean_work_credits)?;
    w.write_key(&mut first, "worst_certified_error")?;
    w.write_f64(report.worst_certified_error)?;
    w.write_key(&mut first, "suite_digest")?;
    w.write_str(&report.suite_digest.to_hex())?;
    w.write_key(&mut first, "families")?;
    w.push_char('[')?;
    for (i, fam) in report.families.iter().enumerate() {
        if i > 0 {
            w.push_char(',')?;
        }
        write_family_report(w, fam)?;
    }
    w.push_char(']')?;
    w.write_key(&mut first, "episodes")?;
    w.push_char('[')?;
    for (i, ep) in report.episodes.iter().enumerate() {
        if i > 0 {
            w.push_char(',')?;
        }
        write_episode_summary(w, ep)?;
    }
    w.push_char(']')?;
    w.push_char('}')
}

// ============================================================================
// Bounded strict RFC 8259 JSON parser for Action
// ============================================================================

pub(super) enum JsonValue<'a> {
    Bool(bool),
    Number(&'a str),
    String(String),
    Array(Vec<JsonValue<'a>>),
    Object(Vec<(String, JsonValue<'a>)>),
    Null,
}

pub(super) struct JsonParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    max_array_len: usize,
    max_string_bytes: usize,
    max_nodes: usize,
    nodes: usize,
}

impl<'a> JsonParser<'a> {
    pub(super) const fn new(src: &'a str) -> Self {
        Self::with_limits(
            src,
            MAX_JSON_ARRAY_LEN,
            MAX_JSON_STRING_BYTES,
            DEFAULT_MAX_JSON_NODES,
        )
    }

    pub(super) const fn with_limits(
        src: &'a str,
        max_array_len: usize,
        max_string_bytes: usize,
        max_nodes: usize,
    ) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            max_array_len,
            max_string_bytes,
            max_nodes,
            nodes: 0,
        }
    }

    pub(super) const fn is_eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    pub(super) fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    pub(super) fn parse_value(&mut self, depth: usize) -> Result<JsonValue<'a>, RlvrError> {
        if depth > MAX_JSON_DEPTH {
            return Err(RlvrError::InvalidJson("JSON nesting exceeds depth limit"));
        }
        if self.nodes >= self.max_nodes {
            return Err(RlvrError::InvalidJson("JSON value count exceeds cap"));
        }
        self.nodes += 1;
        self.skip_ws();
        let Some(b) = self.peek() else {
            return Err(RlvrError::InvalidJson("unexpected end of JSON input"));
        };
        match b {
            b'{' => self.parse_object(depth + 1),
            b'[' => self.parse_array(depth + 1),
            b'"' => Ok(JsonValue::String(
                self.parse_string_with_limit(self.max_string_bytes)?,
            )),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => Ok(JsonValue::Number(self.parse_number()?)),
            _ => Err(RlvrError::InvalidJson("unexpected JSON token")),
        }
    }

    fn parse_literal(
        &mut self,
        lit: &[u8],
        value: JsonValue<'a>,
    ) -> Result<JsonValue<'a>, RlvrError> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + lit.len()) else {
            return Err(RlvrError::InvalidJson("truncated JSON literal"));
        };
        if slice != lit {
            return Err(RlvrError::InvalidJson("invalid JSON literal"));
        }
        self.pos += lit.len();
        Ok(value)
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue<'a>, RlvrError> {
        if depth > MAX_JSON_DEPTH {
            return Err(RlvrError::InvalidJson("JSON nesting exceeds depth limit"));
        }
        self.pos += 1; // '{'
        self.skip_ws();
        let mut fields: Vec<(String, JsonValue<'a>)> = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(fields));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(RlvrError::InvalidJson("expected string object key"));
            }
            if fields.len() >= MAX_JSON_FIELDS {
                return Err(RlvrError::InvalidJson(
                    "JSON object field count exceeds cap",
                ));
            }
            let key = self.parse_string_with_limit(MAX_JSON_KEY_BYTES)?;
            if fields.iter().any(|(existing, _)| existing == &key) {
                return Err(RlvrError::InvalidJson("duplicate key in JSON object"));
            }
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(RlvrError::InvalidJson("expected ':' after object key"));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            fields.try_reserve(1).map_err(|_| RlvrError::Allocation)?;
            fields.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(fields));
                }
                _ => return Err(RlvrError::InvalidJson("expected ',' or '}' in JSON object")),
            }
        }
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue<'a>, RlvrError> {
        if depth > MAX_JSON_DEPTH {
            return Err(RlvrError::InvalidJson("JSON nesting exceeds depth limit"));
        }
        self.pos += 1; // '['
        self.skip_ws();
        let mut items: Vec<JsonValue<'a>> = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            if items.len() >= self.max_array_len {
                return Err(RlvrError::ActionTooLarge);
            }
            let val = self.parse_value(depth)?;
            items.try_reserve(1).map_err(|_| RlvrError::Allocation)?;
            items.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                }
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(RlvrError::InvalidJson("expected ',' or ']' in JSON array")),
            }
        }
    }

    fn parse_string_with_limit(&mut self, max_bytes: usize) -> Result<String, RlvrError> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let Some(&esc) = self.bytes.get(self.pos) else {
                        return Err(RlvrError::InvalidJson("unterminated escape sequence"));
                    };
                    self.pos += 1;
                    let ch = match esc {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{0008}',
                        b'f' => '\u{000C}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => self.parse_unicode_escape()?,
                        _ => return Err(RlvrError::InvalidJson("invalid escape sequence")),
                    };
                    if out.len() + ch.len_utf8() > max_bytes {
                        return Err(RlvrError::InvalidJson("JSON string exceeds length limit"));
                    }
                    out.try_reserve(ch.len_utf8())
                        .map_err(|_| RlvrError::Allocation)?;
                    out.push(ch);
                }
                0x00..=0x1F => {
                    return Err(RlvrError::InvalidJson(
                        "unescaped control character in JSON string",
                    ));
                }
                _ => {
                    let rest = &self.src[self.pos..];
                    let ch = rest
                        .chars()
                        .next()
                        .ok_or(RlvrError::InvalidJson("invalid UTF-8"))?;
                    self.pos += ch.len_utf8();
                    if out.len() + ch.len_utf8() > max_bytes {
                        return Err(RlvrError::InvalidJson("JSON string exceeds length limit"));
                    }
                    out.try_reserve(ch.len_utf8())
                        .map_err(|_| RlvrError::Allocation)?;
                    out.push(ch);
                }
            }
        }
        Err(RlvrError::InvalidJson("unterminated JSON string"))
    }

    fn parse_hex4(&mut self) -> Result<u16, RlvrError> {
        let Some(slice) = self.bytes.get(self.pos..self.pos + 4) else {
            return Err(RlvrError::InvalidJson("truncated unicode escape"));
        };
        let mut val = 0u16;
        for &b in slice {
            let digit = match b {
                b'0'..=b'9' => u16::from(b - b'0'),
                b'a'..=b'f' => u16::from(b - b'a' + 10),
                b'A'..=b'F' => u16::from(b - b'A' + 10),
                _ => {
                    return Err(RlvrError::InvalidJson(
                        "invalid hex digit in unicode escape",
                    ));
                }
            };
            val = (val << 4) | digit;
        }
        self.pos += 4;
        Ok(val)
    }

    fn parse_unicode_escape(&mut self) -> Result<char, RlvrError> {
        let first = self.parse_hex4()?;
        if (0xD800..=0xDBFF).contains(&first) {
            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                return Err(RlvrError::InvalidJson("unpaired high UTF-16 surrogate"));
            }
            self.pos += 2;
            let second = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&second) {
                return Err(RlvrError::InvalidJson("invalid low UTF-16 surrogate"));
            }
            let cp = 0x10000 + ((u32::from(first - 0xD800) << 10) | u32::from(second - 0xDC00));
            char::from_u32(cp).ok_or(RlvrError::InvalidJson("invalid unicode scalar"))
        } else if (0xDC00..=0xDFFF).contains(&first) {
            Err(RlvrError::InvalidJson("unexpected low UTF-16 surrogate"))
        } else {
            char::from_u32(u32::from(first)).ok_or(RlvrError::InvalidJson("invalid unicode scalar"))
        }
    }

    fn parse_number(&mut self) -> Result<&'a str, RlvrError> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    return Err(RlvrError::InvalidJson("leading zeros in JSON number"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(RlvrError::InvalidJson("invalid JSON number")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RlvrError::InvalidJson(
                    "missing fractional digits in JSON number",
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(RlvrError::InvalidJson(
                    "missing exponent digits in JSON number",
                ));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        Ok(&self.src[start..self.pos])
    }
}

// ============================================================================
// Strict schema decoders for Action
// ============================================================================

pub(super) fn expect_object<'a, 'b>(
    val: &'b JsonValue<'a>,
) -> Result<&'b [(String, JsonValue<'a>)], RlvrError> {
    match val {
        JsonValue::Object(fields) => Ok(fields),
        _ => Err(RlvrError::InvalidJson("expected JSON object")),
    }
}

pub(super) fn find_field<'a, 'b>(
    fields: &'b [(String, JsonValue<'a>)],
    key: &str,
) -> Result<&'b JsonValue<'a>, RlvrError> {
    fields
        .iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or(RlvrError::InvalidJson("missing required JSON field"))
}

pub(super) fn find_optional_field<'a, 'b>(
    fields: &'b [(String, JsonValue<'a>)],
    key: &str,
) -> Option<&'b JsonValue<'a>> {
    fields.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

pub(super) fn require_exact_field_count(
    fields: &[(String, JsonValue<'_>)],
    expected: usize,
) -> Result<(), RlvrError> {
    if fields.len() != expected {
        return Err(RlvrError::InvalidJson("unknown field in JSON object"));
    }
    Ok(())
}

pub(super) fn expect_str<'a>(val: &'a JsonValue<'_>) -> Result<&'a str, RlvrError> {
    match val {
        JsonValue::String(s) => Ok(s.as_str()),
        _ => Err(RlvrError::InvalidJson("expected JSON string")),
    }
}

pub(super) fn expect_bool(val: &JsonValue<'_>) -> Result<bool, RlvrError> {
    match val {
        JsonValue::Bool(b) => Ok(*b),
        _ => Err(RlvrError::InvalidJson("expected JSON boolean")),
    }
}

pub(super) fn expect_f64(val: &JsonValue<'_>) -> Result<f64, RlvrError> {
    let JsonValue::Number(tok) = val else {
        return Err(RlvrError::InvalidJson("expected JSON number"));
    };
    let parsed: f64 = tok
        .parse()
        .map_err(|_| RlvrError::InvalidJson("unparseable JSON float"))?;
    if !parsed.is_finite() {
        return Err(RlvrError::InvalidJson("nonfinite JSON float"));
    }
    Ok(parsed)
}

fn expect_integer_token<'a>(val: &'a JsonValue<'a>) -> Result<&'a str, RlvrError> {
    let JsonValue::Number(tok) = val else {
        return Err(RlvrError::InvalidJson("expected JSON integer"));
    };
    if tok.contains('.') || tok.contains('e') || tok.contains('E') {
        return Err(RlvrError::InvalidJson("expected exact JSON integer"));
    }
    Ok(tok)
}

pub(super) fn expect_u64(val: &JsonValue<'_>) -> Result<u64, RlvrError> {
    let tok = expect_integer_token(val)?;
    if tok.starts_with('-') {
        return Err(RlvrError::InvalidJson("expected non-negative u64"));
    }
    tok.parse()
        .map_err(|_| RlvrError::InvalidJson("u64 integer out of range"))
}

pub(super) fn expect_usize(val: &JsonValue<'_>) -> Result<usize, RlvrError> {
    let v = expect_u64(val)?;
    usize::try_from(v).map_err(|_| RlvrError::InvalidJson("usize integer out of range"))
}

fn expect_u8(val: &JsonValue<'_>) -> Result<u8, RlvrError> {
    let tok = expect_integer_token(val)?;
    if tok.starts_with('-') {
        return Err(RlvrError::InvalidJson("expected non-negative u8"));
    }
    tok.parse()
        .map_err(|_| RlvrError::InvalidJson("u8 integer out of range"))
}

fn expect_i8(val: &JsonValue<'_>) -> Result<i8, RlvrError> {
    let tok = expect_integer_token(val)?;
    tok.parse()
        .map_err(|_| RlvrError::InvalidJson("i8 integer out of range"))
}

fn expect_u32(val: &JsonValue<'_>) -> Result<u32, RlvrError> {
    let tok = expect_integer_token(val)?;
    if tok.starts_with('-') {
        return Err(RlvrError::InvalidJson("expected non-negative u32"));
    }
    tok.parse()
        .map_err(|_| RlvrError::InvalidJson("u32 integer out of range"))
}

pub(super) fn expect_array<'a, 'b>(
    val: &'b JsonValue<'a>,
) -> Result<&'b [JsonValue<'a>], RlvrError> {
    match val {
        JsonValue::Array(items) => Ok(items),
        _ => Err(RlvrError::InvalidJson("expected JSON array")),
    }
}

fn decode_solver(val: &JsonValue<'_>) -> Result<SolverProposal, RlvrError> {
    let fields = expect_object(val)?;
    match expect_str(find_field(fields, "kind")?)? {
        "picard" => {
            require_exact_field_count(fields, 1)?;
            Ok(SolverProposal::Picard)
        }
        "anderson" => {
            let depth = expect_u8(find_field(fields, "depth")?)?;
            require_exact_field_count(fields, 2)?;
            Ok(SolverProposal::Anderson { depth })
        }
        "newton" => {
            let krylov_dim = expect_u8(find_field(fields, "krylov_dim")?)?;
            require_exact_field_count(fields, 2)?;
            Ok(SolverProposal::Newton { krylov_dim })
        }
        "newton_background" => {
            let krylov_dim = expect_u8(find_field(fields, "krylov_dim")?)?;
            let background_k = expect_f64(find_field(fields, "background_k")?)?;
            require_exact_field_count(fields, 3)?;
            Ok(SolverProposal::NewtonBackground {
                krylov_dim,
                background_k,
            })
        }
        _ => Err(RlvrError::InvalidJson("unknown solver kind")),
    }
}

fn decode_coil_drive(val: &JsonValue<'_>) -> Result<CoilDrive, RlvrError> {
    let fields = expect_object(val)?;
    let axis = expect_u8(find_field(fields, "axis")?)?;
    let wv = expect_array(find_field(fields, "wavevector")?)?;
    if wv.len() != 3 {
        return Err(RlvrError::InvalidJson("wavevector must have 3 elements"));
    }
    let wavevector = [expect_i8(&wv[0])?, expect_i8(&wv[1])?, expect_i8(&wv[2])?];
    let amplitude = expect_f64(find_field(fields, "amplitude")?)?;
    let phase_rad = expect_f64(find_field(fields, "phase_rad")?)?;
    require_exact_field_count(fields, 4)?;
    Ok(CoilDrive {
        axis,
        wavevector,
        amplitude,
        phase_rad,
    })
}

pub(super) fn decode_action(val: &JsonValue<'_>) -> Result<Action, RlvrError> {
    let fields = expect_object(val)?;
    match expect_str(find_field(fields, "kind")?)? {
        "adaptive_step" => {
            let timestep = expect_f64(find_field(fields, "timestep")?)?;
            let solver = decode_solver(find_field(fields, "solver")?)?;
            let relaxation = expect_f64(find_field(fields, "relaxation")?)?;
            require_exact_field_count(fields, 4)?;
            Ok(Action::AdaptiveStep {
                timestep,
                solver,
                relaxation,
            })
        }
        "driven_step" => {
            let timestep = expect_f64(find_field(fields, "timestep")?)?;
            let solver = decode_solver(find_field(fields, "solver")?)?;
            let relaxation = expect_f64(find_field(fields, "relaxation")?)?;
            let raw_drives = expect_array(find_field(fields, "drives")?)?;
            if raw_drives.len() > MAX_COIL_DRIVES {
                return Err(RlvrError::ActionTooLarge);
            }
            let mut drives = Vec::new();
            drives
                .try_reserve_exact(raw_drives.len())
                .map_err(|_| RlvrError::Allocation)?;
            for item in raw_drives {
                drives.push(decode_coil_drive(item)?);
            }
            require_exact_field_count(fields, 5)?;
            Ok(Action::DrivenStep {
                timestep,
                solver,
                relaxation,
                drives,
            })
        }
        "branch_witness" => {
            let slabs = expect_u32(find_field(fields, "slabs")?)?;
            let attach_point = expect_bool(find_field(fields, "attach_point")?)?;
            require_exact_field_count(fields, 3)?;
            Ok(Action::BranchWitness {
                slabs,
                attach_point,
            })
        }
        "material_profile" => {
            let raw_ks = expect_array(find_field(fields, "hall_coefficients")?)?;
            if raw_ks.len() > MAX_DESIGN_CELLS {
                return Err(RlvrError::ActionTooLarge);
            }
            let mut hall_coefficients = Vec::new();
            hall_coefficients
                .try_reserve_exact(raw_ks.len())
                .map_err(|_| RlvrError::Allocation)?;
            for item in raw_ks {
                hall_coefficients.push(expect_f64(item)?);
            }
            let timestep = expect_f64(find_field(fields, "timestep")?)?;
            require_exact_field_count(fields, 3)?;
            Ok(Action::MaterialProfile {
                hall_coefficients,
                timestep,
            })
        }
        "stokes_step" => {
            let timestep = expect_f64(find_field(fields, "timestep")?)?;
            let raw_b = expect_array(find_field(fields, "induction")?)?;
            if raw_b.len() != 3 {
                return Err(RlvrError::InvalidJson("induction must have 3 elements"));
            }
            let induction = [
                expect_f64(&raw_b[0])?,
                expect_f64(&raw_b[1])?,
                expect_f64(&raw_b[2])?,
            ];
            let anderson_depth = expect_u8(find_field(fields, "anderson_depth")?)?;
            require_exact_field_count(fields, 4)?;
            Ok(Action::StokesStep {
                timestep,
                induction,
                anderson_depth,
            })
        }
        _ => Err(RlvrError::InvalidJson("unknown action kind")),
    }
}

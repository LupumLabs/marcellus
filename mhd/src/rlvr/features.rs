//! Dense numeric observation feature extraction and normalized continuous action decoding.
//!
//! Designed for neural policies (PPO, GRPO, SAC, evolution strategies) that consume fixed-size
//! finite `f64` feature vectors and emit bounded continuous actions in `[-1.0, 1.0]^D`.

use std::f64::consts::PI;

use crate::{
    CouplingWorkspace,
    hall_ct::{MAX_ANDERSON_DEPTH, MAX_KRYLOV_DIMENSION},
    portable::ln_1p,
};

use super::{
    Action, CoilDrive, MAX_BRANCH_SLABS, MAX_DESIGN_CELLS, Observation, ObservationPayload,
    RlvrError, SolverProposal, TaskGoal, TaskKind, TaskSpec,
};

/// Number of isotropic spectral shells packed into Hall-CT feature vectors.
pub const FEATURE_SHELL_COUNT: usize = 8;

/// Number of dominant canonical Fourier modes packed into Hall-CT feature vectors.
pub const FEATURE_DOMINANT_MODES: usize = 4;

/// Fixed dense observation feature vector length for all Hall-CT task families.
pub const HALL_CT_FEATURE_DIM: usize =
    6 + 13 + FEATURE_SHELL_COUNT + FEATURE_DOMINANT_MODES * 5 + 8;

/// Fixed dense observation feature vector length for [`TaskKind::StokesShearControl`].
pub const STOKES_FEATURE_DIM: usize = 6 + 9 + 8;

/// Documented layout metadata for a dense observation feature vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FeatureSchema {
    /// Task family this schema describes.
    pub kind: TaskKind,
    /// Fixed number of `f64` elements emitted by [`Observation::to_feature_vector`].
    pub dim: usize,
    /// Ordered human-readable feature names (`names.len() == dim`).
    pub names: Vec<&'static str>,
}

/// Documented layout metadata for a normalized continuous action vector in `[-1.0, 1.0]^dim`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionSpaceSpec {
    /// Task family this action space describes.
    pub kind: TaskKind,
    /// Exact length required for the normalized action slice passed to [`decode_normalized_action`].
    pub dim: usize,
    /// Ordered semantic descriptions of each normalized coordinate (`names.len() == dim`).
    pub names: Vec<String>,
}

/// Return the fixed observation [`FeatureSchema`] for `kind`.
///
/// For [`TaskKind::MaterialWaveDesign`], the fixed-width vector encodes strip length and
/// goal scalar tolerances rather than the variable-length `target_reciprocal` profile,
/// which policies inspect directly from [`TaskGoal::MaterialWaveDesign`].
pub fn feature_schema(kind: TaskKind) -> FeatureSchema {
    let mut names = vec![
        "time_fraction",
        "step_fraction",
        "remaining_budget_fraction",
        "spent_budget_fraction",
        "log_time",
        "log_horizon",
    ];
    match kind {
        TaskKind::AdaptiveWhistler
        | TaskKind::ResistiveControl
        | TaskKind::BranchWitnessSynthesis
        | TaskKind::MaterialWaveDesign => {
            names.extend_from_slice(&[
                "log_magnetic_energy",
                "log_fluctuation_energy",
                "log_guide_flux_x",
                "log_guide_flux_y",
                "log_guide_flux_z",
                "log_ohmic_power",
                "log_max_divergence",
                "log_max_magnetic_field",
                "log_max_current_density",
                "has_hall_parameter",
                "log_hall_parameter",
                "log_dc_power",
                "log_total_fluctuation_power",
                "log_shell_power_0",
                "log_shell_power_1",
                "log_shell_power_2",
                "log_shell_power_3",
                "log_shell_power_4",
                "log_shell_power_5",
                "log_shell_power_6",
                "log_shell_power_7",
                "mode0_kx_norm",
                "mode0_ky_norm",
                "mode0_kz_norm",
                "mode0_log_amplitude",
                "mode0_energy_fraction",
                "mode1_kx_norm",
                "mode1_ky_norm",
                "mode1_kz_norm",
                "mode1_log_amplitude",
                "mode1_energy_fraction",
                "mode2_kx_norm",
                "mode2_ky_norm",
                "mode2_kz_norm",
                "mode2_log_amplitude",
                "mode2_energy_fraction",
                "mode3_kx_norm",
                "mode3_ky_norm",
                "mode3_kz_norm",
                "mode3_log_amplitude",
                "mode3_energy_fraction",
            ]);
            let goal_names: [&'static str; 8] = match kind {
                TaskKind::AdaptiveWhistler => [
                    "goal_log_max_temporal_error",
                    "goal_log_max_timestep",
                    "goal_log_background_k",
                    "goal_pad_3",
                    "goal_pad_4",
                    "goal_pad_5",
                    "goal_pad_6",
                    "goal_pad_7",
                ],
                TaskKind::ResistiveControl => [
                    "goal_log_target_energy_lo",
                    "goal_log_target_energy_hi",
                    "goal_signed_log_energy_gap_lo",
                    "goal_signed_log_energy_gap_hi",
                    "goal_log_max_emf_amplitude",
                    "goal_log_max_timestep",
                    "goal_current_density_utilization",
                    "goal_min_coercivity_margin",
                ],
                TaskKind::BranchWitnessSynthesis => [
                    "goal_log_step_duration",
                    "goal_log_target_error_wb",
                    "goal_pad_2",
                    "goal_pad_3",
                    "goal_pad_4",
                    "goal_pad_5",
                    "goal_pad_6",
                    "goal_pad_7",
                ],
                TaskKind::MaterialWaveDesign => [
                    "goal_horizon_steps",
                    "goal_log_max_wave_error",
                    "goal_log_max_accumulated_defect",
                    "goal_hall_coeff_lo",
                    "goal_hall_coeff_hi",
                    "goal_log_timestep_lo",
                    "goal_log_timestep_hi",
                    "goal_strip_length_fraction",
                ],
                TaskKind::StokesShearControl => unreachable!(),
            };
            names.extend_from_slice(&goal_names);
            debug_assert_eq!(names.len(), HALL_CT_FEATURE_DIM);
            FeatureSchema {
                kind,
                dim: HALL_CT_FEATURE_DIM,
                names,
            }
        }
        TaskKind::StokesShearControl => {
            names.extend_from_slice(&[
                "log_kinetic_energy",
                "log_cumulative_ohmic_heat",
                "log_cumulative_viscous_dissipation",
                "log_max_divergence",
                "log_max_velocity",
                "log_last_ohmic_heat",
                "log_last_viscous_dissipation",
                "log_last_energy_balance",
                "log_last_current_residual_amperes",
                "goal_log_target_kinetic_lo",
                "goal_log_target_kinetic_hi",
                "goal_signed_log_ke_gap_lo",
                "goal_signed_log_ke_gap_hi",
                "goal_ohmic_progress",
                "goal_log_max_cell_ohmic_heat",
                "goal_log_max_induction_tesla",
                "goal_log_max_timestep",
            ]);
            debug_assert_eq!(names.len(), STOKES_FEATURE_DIM);
            FeatureSchema {
                kind,
                dim: STOKES_FEATURE_DIM,
                names,
            }
        }
    }
}

fn validate_kind_goal_match(task: &TaskSpec) -> Result<(), RlvrError> {
    let matches = matches!(
        (task.kind, &task.goal),
        (
            TaskKind::AdaptiveWhistler,
            TaskGoal::AdaptiveWhistler { .. }
        ) | (
            TaskKind::ResistiveControl,
            TaskGoal::ResistiveControl { .. }
        ) | (
            TaskKind::BranchWitnessSynthesis,
            TaskGoal::BranchWitnessSynthesis { .. }
        ) | (
            TaskKind::MaterialWaveDesign,
            TaskGoal::MaterialWaveDesign { .. }
        ) | (
            TaskKind::StokesShearControl,
            TaskGoal::StokesShearControl { .. }
        )
    );
    if matches {
        Ok(())
    } else {
        Err(RlvrError::InvalidTask)
    }
}

/// Return the normalized continuous [`ActionSpaceSpec`] for `task`.
pub fn action_space_spec(task: &TaskSpec) -> Result<ActionSpaceSpec, RlvrError> {
    validate_kind_goal_match(task)?;
    let names: Vec<String> = match &task.goal {
        TaskGoal::AdaptiveWhistler { .. } => vec![
            "timestep_norm".into(),
            "solver_kind_norm".into(),
            "solver_param_norm".into(),
            "relaxation_norm".into(),
        ],
        TaskGoal::ResistiveControl { .. } => vec![
            "timestep_norm".into(),
            "solver_kind_norm".into(),
            "solver_param_norm".into(),
            "relaxation_norm".into(),
            "coil0_x_amplitude_norm".into(),
            "coil0_x_phase_norm".into(),
            "coil1_y_amplitude_norm".into(),
            "coil1_y_phase_norm".into(),
            "coil2_z_amplitude_norm".into(),
            "coil2_z_phase_norm".into(),
        ],
        TaskGoal::BranchWitnessSynthesis { .. } => {
            vec!["slabs_norm".into(), "attach_point_sign".into()]
        }
        TaskGoal::MaterialWaveDesign {
            target_reciprocal, ..
        } => {
            let n = target_reciprocal.len();
            if n == 0 || n > MAX_DESIGN_CELLS {
                return Err(RlvrError::InvalidTask);
            }
            let mut out = Vec::new();
            out.try_reserve_exact(n + 1)
                .map_err(|_| RlvrError::Allocation)?;
            out.push("timestep_norm".into());
            for i in 0..n {
                out.push(format!("hall_coeff_{i}_norm"));
            }
            out
        }
        TaskGoal::StokesShearControl { .. } => vec![
            "timestep_norm".into(),
            "induction_bx_norm".into(),
            "induction_by_norm".into(),
            "induction_bz_norm".into(),
            "anderson_depth_norm".into(),
        ],
    };
    Ok(ActionSpaceSpec {
        kind: task.kind,
        dim: names.len(),
        names,
    })
}

impl Observation {
    /// Extract a fixed-size, finite, well-scaled numeric feature vector conditioned on `task`.
    ///
    /// Length matches `feature_schema(task.kind).dim` (`HALL_CT_FEATURE_DIM` or `STOKES_FEATURE_DIM`).
    /// Fails closed if `task.kind` disagrees with `task.goal`, if `self.payload` does not match
    /// `task.kind`, or if any floating-point field in `self` (including truncated spectral entries,
    /// mode phases, and `diagnostics.time`) is nonfinite.
    pub fn to_feature_vector(&self, task: &TaskSpec) -> Result<Vec<f64>, RlvrError> {
        validate_kind_goal_match(task)?;
        if !self.time.is_finite() || !self.horizon_time.is_finite() {
            return Err(RlvrError::InvalidTask);
        }
        let dim = feature_schema(task.kind).dim;
        let mut out = Vec::new();
        out.try_reserve_exact(dim)
            .map_err(|_| RlvrError::Allocation)?;

        let time_frac = if self.horizon_time > 0.0 {
            (self.time / self.horizon_time).clamp(0.0, 1.0)
        } else {
            0.0
        };
        let step_frac = if task.max_steps > 0 {
            (self.step as f64 / f64::from(task.max_steps)).clamp(0.0, 1.0)
        } else {
            0.0
        };
        let denom_budget = task.budget_credits.max(1) as f64;
        let rem_frac = (self.remaining_budget as f64 / denom_budget).clamp(0.0, 1.0);
        let spent_frac = (self.spent_budget as f64 / denom_budget).clamp(0.0, 1.0);

        out.push(time_frac);
        out.push(step_frac);
        out.push(rem_frac);
        out.push(spent_frac);
        out.push(signed_log1p(self.time)?);
        out.push(signed_log1p(self.horizon_time)?);

        match (&self.payload, &task.goal) {
            (
                ObservationPayload::HallCt {
                    diagnostics: d,
                    spectrum: s,
                },
                goal,
            ) if !matches!(goal, TaskGoal::StokesShearControl { .. }) => {
                // Validate finiteness of every Hall payload float, including fields omitted or truncated.
                if !d.time.is_finite()
                    || s.shell_power.iter().any(|p| !p.is_finite())
                    || s.dominant_modes.iter().any(|m| {
                        !(m.amplitude.is_finite()
                            && m.phase_rad.is_finite()
                            && m.energy_fraction.is_finite())
                    })
                {
                    return Err(RlvrError::InvalidTask);
                }
                out.push(signed_log1p(d.magnetic_energy)?);
                out.push(signed_log1p(d.fluctuation_energy)?);
                for g in d.guide_flux {
                    out.push(signed_log1p(g)?);
                }
                out.push(signed_log1p(d.ohmic_power)?);
                out.push(signed_log1p(d.max_divergence)?);
                out.push(signed_log1p(d.max_magnetic_field)?);
                out.push(signed_log1p(d.max_current_density)?);
                match d.hall_parameter {
                    Some(hp) => {
                        out.push(1.0);
                        out.push(signed_log1p(hp)?);
                    }
                    None => {
                        out.push(0.0);
                        out.push(0.0);
                    }
                }
                out.push(signed_log1p(s.dc_power)?);
                out.push(signed_log1p(s.total_fluctuation_power)?);

                for i in 0..FEATURE_SHELL_COUNT {
                    let power = s.shell_power.get(i).copied().unwrap_or(0.0);
                    out.push(signed_log1p(power)?);
                }
                let max_ext = s.extents.into_iter().max().unwrap_or(1).max(1) as f64;
                for i in 0..FEATURE_DOMINANT_MODES {
                    if let Some(m) = s.dominant_modes.get(i) {
                        out.push((f64::from(m.wavevector[0]) / max_ext).clamp(-1.0, 1.0));
                        out.push((f64::from(m.wavevector[1]) / max_ext).clamp(-1.0, 1.0));
                        out.push((f64::from(m.wavevector[2]) / max_ext).clamp(-1.0, 1.0));
                        out.push(signed_log1p(m.amplitude)?);
                        if !m.energy_fraction.is_finite() {
                            return Err(RlvrError::InvalidTask);
                        }
                        out.push(m.energy_fraction.clamp(0.0, 1.0));
                    } else {
                        out.extend_from_slice(&[0.0; 5]);
                    }
                }

                match goal {
                    TaskGoal::AdaptiveWhistler {
                        max_step_temporal_error,
                        max_timestep,
                        background_k,
                        ..
                    } => {
                        out.push(signed_log1p(*max_step_temporal_error)?);
                        out.push(signed_log1p(*max_timestep)?);
                        out.push(signed_log1p(*background_k)?);
                        out.extend_from_slice(&[0.0; 5]);
                    }
                    TaskGoal::ResistiveControl {
                        target_energy_lo,
                        target_energy_hi,
                        max_emf_amplitude,
                        max_timestep,
                        max_current_density_limit,
                        min_coercivity_margin,
                        ..
                    } => {
                        out.push(signed_log1p(*target_energy_lo)?);
                        out.push(signed_log1p(*target_energy_hi)?);
                        out.push(signed_log1p(d.fluctuation_energy - *target_energy_lo)?);
                        out.push(signed_log1p(d.fluctuation_energy - *target_energy_hi)?);
                        out.push(signed_log1p(*max_emf_amplitude)?);
                        out.push(signed_log1p(*max_timestep)?);
                        let j_util = if *max_current_density_limit > 0.0 {
                            (d.max_current_density / *max_current_density_limit).clamp(0.0, 4.0)
                        } else {
                            0.0
                        };
                        out.push(j_util);
                        out.push(min_coercivity_margin.clamp(0.0, 1.0));
                    }
                    TaskGoal::BranchWitnessSynthesis {
                        step_duration,
                        target_error_wb,
                    } => {
                        out.push(signed_log1p(*step_duration)?);
                        out.push(signed_log1p(*target_error_wb)?);
                        out.extend_from_slice(&[0.0; 6]);
                    }
                    TaskGoal::MaterialWaveDesign {
                        target_reciprocal,
                        horizon_steps,
                        max_wave_error,
                        max_accumulated_defect,
                        hall_coeff_bounds,
                        timestep_bounds,
                        ..
                    } => {
                        out.push(signed_log1p(f64::from(*horizon_steps))?);
                        out.push(signed_log1p(*max_wave_error)?);
                        out.push(signed_log1p(*max_accumulated_defect)?);
                        out.push(signed_log1p(hall_coeff_bounds[0])?);
                        out.push(signed_log1p(hall_coeff_bounds[1])?);
                        out.push(signed_log1p(timestep_bounds[0])?);
                        out.push(signed_log1p(timestep_bounds[1])?);
                        out.push(
                            (target_reciprocal.len() as f64 / MAX_DESIGN_CELLS as f64)
                                .clamp(0.0, 1.0),
                        );
                    }
                    TaskGoal::StokesShearControl { .. } => {
                        return Err(RlvrError::InvalidTask);
                    }
                }
            }
            (
                ObservationPayload::Stokes(s),
                TaskGoal::StokesShearControl {
                    target_kinetic_lo,
                    target_kinetic_hi,
                    min_ohmic_heat,
                    max_cell_ohmic_heat,
                    max_induction_tesla,
                    max_timestep,
                    ..
                },
            ) => {
                out.push(signed_log1p(s.kinetic_energy)?);
                out.push(signed_log1p(s.cumulative_ohmic_heat)?);
                out.push(signed_log1p(s.cumulative_viscous_dissipation)?);
                out.push(signed_log1p(s.max_divergence)?);
                out.push(signed_log1p(s.max_velocity)?);
                out.push(signed_log1p(s.last_ohmic_heat)?);
                out.push(signed_log1p(s.last_viscous_dissipation)?);
                out.push(signed_log1p(s.last_energy_balance)?);
                out.push(signed_log1p(s.last_current_residual_amperes)?);

                out.push(signed_log1p(*target_kinetic_lo)?);
                out.push(signed_log1p(*target_kinetic_hi)?);
                out.push(signed_log1p(s.kinetic_energy - *target_kinetic_lo)?);
                out.push(signed_log1p(s.kinetic_energy - *target_kinetic_hi)?);
                let ohmic_prog = if *min_ohmic_heat > 0.0 {
                    (s.cumulative_ohmic_heat / *min_ohmic_heat).clamp(0.0, 2.0)
                } else {
                    1.0
                };
                out.push(ohmic_prog);
                out.push(signed_log1p(*max_cell_ohmic_heat)?);
                out.push(signed_log1p(*max_induction_tesla)?);
                out.push(signed_log1p(*max_timestep)?);
            }
            _ => return Err(RlvrError::InvalidTask),
        }

        if out.len() != dim || out.iter().any(|v| !v.is_finite()) {
            return Err(RlvrError::InvalidTask);
        }
        Ok(out)
    }
}

/// Deterministically decode a normalized continuous action vector in `[-1.0, 1.0]^dim` into a
/// structurally valid, task-bounded [`Action`].
///
/// For horizon-capped families ([`TaskKind::ResistiveControl`] and [`TaskKind::StokesShearControl`]),
/// the static timestep upper bound is `min(max_timestep, horizon_time)` so normalized actions stay
/// valid even on short-horizon tasks; multi-step rollouts must still ensure subsequent steps do not
/// cross the remaining horizon time.
///
/// Fails closed if `task.kind` disagrees with `task.goal`, if `raw.len() != action_space_spec(task)?.dim`,
/// or if any coordinate is nonfinite or outside `[-1.0, 1.0]`.
pub fn decode_normalized_action(task: &TaskSpec, raw: &[f64]) -> Result<Action, RlvrError> {
    let spec = action_space_spec(task)?;
    if raw.len() != spec.dim {
        return Err(RlvrError::InvalidActionVector(
            "normalized action length does not match task action dimension",
        ));
    }
    for &x in raw {
        if !x.is_finite() || !(-1.0..=1.0).contains(&x) {
            return Err(RlvrError::InvalidActionVector(
                "normalized action entries must be finite and lie in [-1.0, 1.0]",
            ));
        }
    }

    match &task.goal {
        TaskGoal::AdaptiveWhistler {
            max_timestep,
            background_k,
            ..
        } => {
            if !max_timestep.is_finite() || *max_timestep <= 0.0 || !background_k.is_finite() {
                return Err(RlvrError::InvalidTask);
            }
            let min_dt = (*max_timestep * 0.02)
                .max(f64::from_bits(1))
                .min(*max_timestep);
            let timestep = lerp_clamped(min_dt, *max_timestep, to_unit(raw[0]));
            let solver = decode_hall_solver(raw[1], raw[2], Some(*background_k));
            let relaxation = lerp_clamped(0.25, 1.0, to_unit(raw[3]));
            Ok(Action::AdaptiveStep {
                timestep,
                solver,
                relaxation,
            })
        }
        TaskGoal::ResistiveControl {
            horizon_time,
            max_emf_amplitude,
            max_timestep,
            ..
        } => {
            if !horizon_time.is_finite()
                || *horizon_time <= 0.0
                || !max_timestep.is_finite()
                || *max_timestep <= 0.0
                || !max_emf_amplitude.is_finite()
                || *max_emf_amplitude < 0.0
            {
                return Err(RlvrError::InvalidTask);
            }
            let max_dt = max_timestep.min(*horizon_time);
            let min_dt = (max_dt * 0.05).max(f64::from_bits(1)).min(max_dt);
            let timestep = lerp_clamped(min_dt, max_dt, to_unit(raw[0]));
            let solver = decode_hall_solver(raw[1], raw[2], None);
            let relaxation = lerp_clamped(0.25, 1.0, to_unit(raw[3]));
            const COIL_BASIS: [(u8, [i8; 3]); 3] = [(0, [0, 1, 0]), (1, [1, 0, 0]), (2, [0, 1, 0])];
            let mut drives = Vec::new();
            drives
                .try_reserve_exact(3)
                .map_err(|_| RlvrError::Allocation)?;
            for (idx, &(axis, wavevector)) in COIL_BASIS.iter().enumerate() {
                let amp = (raw[4 + 2 * idx] * *max_emf_amplitude)
                    .clamp(-*max_emf_amplitude, *max_emf_amplitude);
                let phase_rad = (raw[5 + 2 * idx] * PI).clamp(-PI, PI);
                if amp != 0.0 {
                    drives.push(CoilDrive {
                        axis,
                        wavevector,
                        amplitude: amp,
                        phase_rad,
                    });
                }
            }
            Ok(Action::DrivenStep {
                timestep,
                solver,
                relaxation,
                drives,
            })
        }
        TaskGoal::BranchWitnessSynthesis { .. } => {
            let max_offset = MAX_BRANCH_SLABS - 1;
            let offset = (to_unit(raw[0]) * f64::from(max_offset)).round() as u32;
            let slabs = 1 + offset.min(max_offset);
            let attach_point = raw[1] >= 0.0;
            Ok(Action::BranchWitness {
                slabs,
                attach_point,
            })
        }
        TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            hall_coeff_bounds,
            timestep_bounds,
            ..
        } => {
            let n = target_reciprocal.len();
            if !(1..=MAX_DESIGN_CELLS).contains(&n)
                || !hall_coeff_bounds[0].is_finite()
                || !hall_coeff_bounds[1].is_finite()
                || hall_coeff_bounds[0] <= 0.0
                || hall_coeff_bounds[1] < hall_coeff_bounds[0]
                || !timestep_bounds[0].is_finite()
                || !timestep_bounds[1].is_finite()
                || timestep_bounds[0] <= 0.0
                || timestep_bounds[1] < timestep_bounds[0]
            {
                return Err(RlvrError::InvalidTask);
            }
            let timestep = lerp_clamped(timestep_bounds[0], timestep_bounds[1], to_unit(raw[0]));
            let mut hall_coefficients = Vec::new();
            hall_coefficients
                .try_reserve_exact(n)
                .map_err(|_| RlvrError::Allocation)?;
            for &coord in &raw[1..=n] {
                hall_coefficients.push(lerp_clamped(
                    hall_coeff_bounds[0],
                    hall_coeff_bounds[1],
                    to_unit(coord),
                ));
            }
            Ok(Action::MaterialProfile {
                hall_coefficients,
                timestep,
            })
        }
        TaskGoal::StokesShearControl {
            horizon_time,
            max_induction_tesla,
            max_timestep,
            ..
        } => {
            if !horizon_time.is_finite()
                || *horizon_time <= 0.0
                || !max_timestep.is_finite()
                || *max_timestep <= 0.0
                || !max_induction_tesla.is_finite()
                || *max_induction_tesla < 0.0
            {
                return Err(RlvrError::InvalidTask);
            }
            let max_dt = max_timestep.min(*horizon_time);
            let min_dt = (max_dt * 0.05).max(f64::from_bits(1)).min(max_dt);
            let timestep = lerp_clamped(min_dt, max_dt, to_unit(raw[0]));
            let induction = [
                (raw[1] * *max_induction_tesla).clamp(-*max_induction_tesla, *max_induction_tesla),
                (raw[2] * *max_induction_tesla).clamp(-*max_induction_tesla, *max_induction_tesla),
                (raw[3] * *max_induction_tesla).clamp(-*max_induction_tesla, *max_induction_tesla),
            ];
            let max_depth = CouplingWorkspace::max_depth().min(8) as u8;
            let anderson_depth = if raw[4] < -0.5 {
                0
            } else {
                let u = ((raw[4] + 0.5) / 1.5).clamp(0.0, 1.0);
                let idx = (u * f64::from(max_depth - 1)).round() as u8;
                1 + idx.min(max_depth - 1)
            };
            Ok(Action::StokesStep {
                timestep,
                induction,
                anderson_depth,
            })
        }
    }
}

fn signed_log1p(x: f64) -> Result<f64, RlvrError> {
    if !x.is_finite() {
        return Err(RlvrError::InvalidTask);
    }
    if x == 0.0 {
        return Ok(0.0);
    }
    let mag = ln_1p(x.abs());
    Ok(if x.is_sign_negative() { -mag } else { mag })
}

fn to_unit(x: f64) -> f64 {
    (0.5 * (x + 1.0)).clamp(0.0, 1.0)
}

fn lerp_clamped(lo: f64, hi: f64, u: f64) -> f64 {
    // Convex combination `lo * (1 - u) + hi * u` avoids overflow on wide finite intervals.
    let val = lo * (1.0 - u) + hi * u;
    if !val.is_finite() {
        return if u < 0.5 { lo } else { hi };
    }
    val.clamp(lo, hi)
}

fn decode_hall_solver(kind_raw: f64, param_raw: f64, background_k: Option<f64>) -> SolverProposal {
    let u_param = to_unit(param_raw);
    let anderson_depth = 1
        + ((u_param * (MAX_ANDERSON_DEPTH - 1) as f64).round() as u8)
            .min((MAX_ANDERSON_DEPTH - 1) as u8);
    let krylov_dim = 1
        + ((u_param * (MAX_KRYLOV_DIMENSION - 1) as f64).round() as u8)
            .min((MAX_KRYLOV_DIMENSION - 1) as u8);
    if kind_raw < -0.5 {
        SolverProposal::Picard
    } else if kind_raw < 0.0 {
        SolverProposal::Anderson {
            depth: anderson_depth,
        }
    } else if kind_raw >= 0.5
        && let Some(bg) = background_k
    {
        SolverProposal::NewtonBackground {
            krylov_dim,
            background_k: bg,
        }
    } else {
        SolverProposal::Newton { krylov_dim }
    }
}

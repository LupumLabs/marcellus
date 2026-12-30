//! Bounded, physically structured RLVR action spaces and zero-allocation EMF synthesis.

use std::f64::consts::TAU;

use crate::{
    CouplingWorkspace,
    hall_ct::{HallCtModel, MAX_ANDERSON_DEPTH, MAX_KRYLOV_DIMENSION},
    portable::sin_cos_turns,
};

use super::RlvrError;

/// Maximum number of Fourier/coil EMF modes allowed in a single [`Action::DrivenStep`].
pub const MAX_COIL_DRIVES: usize = 8;

/// Maximum number of material cells admitted in a single [`Action::MaterialProfile`].
pub const MAX_DESIGN_CELLS: usize = 64;

/// Maximum number of continuation slabs admitted in [`Action::BranchWitness`].
pub const MAX_BRANCH_SLABS: u32 = 128;

/// Maximum number of actions recorded in a single episode transcript.
pub const MAX_TRANSCRIPT_ACTIONS: usize = 4096;

/// Solver engine selection proposed by a policy for one implicit midpoint step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum SolverProposal {
    /// Plain fixed-point Picard iteration.
    Picard,
    /// Anderson acceleration with history depth in `1..=MAX_ANDERSON_DEPTH`.
    Anderson {
        /// Active Anderson history depth.
        depth: u8,
    },
    /// Matrix-free right-preconditioned Newton-GMRES with mean background reference.
    Newton {
        /// Krylov subspace dimension in `1..=MAX_KRYLOV_DIMENSION`.
        krylov_dim: u8,
    },
    /// Matrix-free Newton-GMRES with an explicit background Hall coefficient for inclusions.
    NewtonBackground {
        /// Krylov subspace dimension in `1..=MAX_KRYLOV_DIMENSION`.
        krylov_dim: u8,
        /// Finite signed background Hall coefficient `k_0`.
        background_k: f64,
    },
}

impl SolverProposal {
    /// Validate solver bounds and parameter finiteness.
    pub fn validate(self) -> Result<(), &'static str> {
        match self {
            Self::Picard => Ok(()),
            Self::Anderson { depth } => {
                if (1..=MAX_ANDERSON_DEPTH).contains(&usize::from(depth)) {
                    Ok(())
                } else {
                    Err("anderson depth out of range")
                }
            }
            Self::Newton { krylov_dim } => {
                if (1..=MAX_KRYLOV_DIMENSION).contains(&usize::from(krylov_dim)) {
                    Ok(())
                } else {
                    Err("newton krylov dimension out of range")
                }
            }
            Self::NewtonBackground {
                krylov_dim,
                background_k,
            } => {
                if !(1..=MAX_KRYLOV_DIMENSION).contains(&usize::from(krylov_dim)) {
                    return Err("newton krylov dimension out of range");
                }
                if !background_k.is_finite() {
                    return Err("newton background coefficient must be finite");
                }
                Ok(())
            }
        }
    }
}

/// One compact sinusoidal edge-EMF coil actuation mode on the periodic 3D grid.
///
/// Synthesizes `amplitude * sin(2 pi (k_x x/nx + k_y y/ny + k_z z/nz) + phase_rad)`
/// onto edge component `axis` (`0 = x`, `1 = y`, `2 = z`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoilDrive {
    /// Target lower-edge axis (`0 = x`, `1 = y`, `2 = z`).
    pub axis: u8,
    /// Periodic integer spatial wavevector `[kx, ky, kz]`.
    pub wavevector: [i8; 3],
    /// Signed edge-EMF amplitude in V, bounded by the task's `max_emf_amplitude`.
    pub amplitude: f64,
    /// Phase offset in radians; must be finite and lie in `[-2*pi, 2*pi]`.
    pub phase_rad: f64,
}

impl CoilDrive {
    /// Validate axis index, finiteness, phase range `[-2*pi, 2*pi]`, and amplitude bound.
    pub fn validate(self, max_amplitude: f64) -> Result<(), &'static str> {
        if self.axis > 2 {
            return Err("coil drive axis must be 0, 1, or 2");
        }
        if !self.amplitude.is_finite() || !self.phase_rad.is_finite() {
            return Err("coil drive amplitude and phase must be finite");
        }
        if self.phase_rad.abs() > TAU {
            return Err("coil drive phase_rad must lie in [-2*pi, 2*pi]");
        }
        if self.amplitude.abs() > max_amplitude {
            return Err("coil drive amplitude exceeds task limit");
        }
        Ok(())
    }
}

/// Typed action submitted by an RL policy or agent to [`crate::rlvr::RlvrEnv::step`].
#[derive(Clone, Debug, PartialEq)]
pub enum Action {
    /// Unforced adaptive midpoint step with solver and relaxation choice (`AdaptiveWhistler`).
    AdaptiveStep {
        /// Positive finite timestep in seconds.
        timestep: f64,
        /// Nonlinear proposal engine.
        solver: SolverProposal,
        /// Fixed-point / Newton relaxation factor in `(0.0, 1.0]`.
        relaxation: f64,
    },
    /// Externally driven resistive Hall step with bounded sinusoidal coil modes (`ResistiveControl`).
    DrivenStep {
        /// Positive finite timestep in seconds.
        timestep: f64,
        /// Nonlinear proposal engine.
        solver: SolverProposal,
        /// Fixed-point / Newton relaxation factor in `(0.0, 1.0]`.
        relaxation: f64,
        /// At most [`MAX_COIL_DRIVES`] sinusoidal edge-EMF modes.
        drives: Vec<CoilDrive>,
    },
    /// Continuation slab-partition proposal for Tier-1 branch certification (`BranchWitnessSynthesis`).
    BranchWitness {
        /// Uniform slab count in `1..=MAX_BRANCH_SLABS`.
        slabs: u32,
        /// Whether terminal point attachment is required to accept the certificate.
        attach_point: bool,
    },
    /// Periodic layered Hall-coefficient profile and timestep proposal (`MaterialWaveDesign`).
    MaterialProfile {
        /// Proposed per-site positive Hall coefficients along the x-strip.
        hall_coefficients: Vec<f64>,
        /// Positive finite midpoint timestep in seconds.
        timestep: f64,
    },
    /// Coupled 3D periodic Stokes-MHD step with per-step 3-axis induction (`StokesShearControl`).
    StokesStep {
        /// Positive finite timestep in seconds.
        timestep: f64,
        /// Uniform imposed magnetic induction `[Bx, By, Bz]` in T.
        induction: [f64; 3],
        /// Zero selects Picard. Positive values up to [`CouplingWorkspace::max_depth`] select Anderson mixing.
        anderson_depth: u8,
    },
}

impl Action {
    /// Enforce hard memory bounds on nested action payloads before retention, hashing, or cloning.
    pub fn check_resource_caps(&self) -> Result<(), RlvrError> {
        match self {
            Self::DrivenStep { drives, .. } if drives.len() > MAX_COIL_DRIVES => {
                Err(RlvrError::ActionTooLarge)
            }
            Self::MaterialProfile {
                hall_coefficients, ..
            } if hall_coefficients.len() > MAX_DESIGN_CELLS => Err(RlvrError::ActionTooLarge),
            _ => Ok(()),
        }
    }

    /// Enforce nested length caps and normalize excessive vector capacities before retention.
    pub(crate) fn into_bounded(self) -> Result<Self, RlvrError> {
        self.check_resource_caps()?;
        match self {
            Self::DrivenStep {
                timestep,
                solver,
                relaxation,
                drives,
            } if drives.capacity() > MAX_COIL_DRIVES => {
                let mut compact = Vec::new();
                compact
                    .try_reserve_exact(drives.len())
                    .map_err(|_| RlvrError::Allocation)?;
                compact.extend(drives);
                Ok(Self::DrivenStep {
                    timestep,
                    solver,
                    relaxation,
                    drives: compact,
                })
            }
            Self::MaterialProfile {
                hall_coefficients,
                timestep,
            } if hall_coefficients.capacity() > MAX_DESIGN_CELLS => {
                let mut compact = Vec::new();
                compact
                    .try_reserve_exact(hall_coefficients.len())
                    .map_err(|_| RlvrError::Allocation)?;
                compact.extend(hall_coefficients);
                Ok(Self::MaterialProfile {
                    hall_coefficients: compact,
                    timestep,
                })
            }
            other => Ok(other),
        }
    }

    /// Structural validation independent of task-specific numeric ranges.
    pub fn validate_structural(&self) -> Result<(), &'static str> {
        match self {
            Self::AdaptiveStep {
                timestep,
                solver,
                relaxation,
            } => {
                validate_step_scalars(*timestep, *relaxation)?;
                solver.validate()
            }
            Self::DrivenStep {
                timestep,
                solver,
                relaxation,
                drives,
            } => {
                validate_step_scalars(*timestep, *relaxation)?;
                solver.validate()?;
                if drives.len() > MAX_COIL_DRIVES {
                    return Err("too many coil drives");
                }
                for drive in drives {
                    drive.validate(f64::INFINITY)?;
                }
                Ok(())
            }
            Self::BranchWitness { slabs, .. } => {
                if *slabs == 0 || *slabs > MAX_BRANCH_SLABS {
                    Err("branch slab count out of range")
                } else {
                    Ok(())
                }
            }
            Self::MaterialProfile {
                hall_coefficients,
                timestep,
            } => {
                if !timestep.is_finite() || *timestep <= 0.0 {
                    return Err("timestep must be finite and positive");
                }
                if hall_coefficients.is_empty() || hall_coefficients.len() > MAX_DESIGN_CELLS {
                    return Err("material profile length out of range");
                }
                if hall_coefficients.iter().any(|k| !k.is_finite()) {
                    return Err("material profile contains nonfinite coefficient");
                }
                Ok(())
            }
            Self::StokesStep {
                timestep,
                induction,
                anderson_depth,
            } => {
                if !timestep.is_finite() || *timestep <= 0.0 {
                    return Err("timestep must be finite and positive");
                }
                if !induction.iter().all(|b| b.is_finite()) {
                    return Err("imposed induction components must be finite");
                }
                if usize::from(*anderson_depth) > CouplingWorkspace::max_depth() {
                    return Err("stokes coupling anderson depth out of range");
                }
                Ok(())
            }
        }
    }
}

fn validate_step_scalars(timestep: f64, relaxation: f64) -> Result<(), &'static str> {
    if !timestep.is_finite() || timestep <= 0.0 {
        return Err("timestep must be finite and positive");
    }
    if !relaxation.is_finite() || relaxation <= 0.0 || relaxation > 1.0 {
        return Err("relaxation must lie in (0.0, 1.0]");
    }
    Ok(())
}

/// Synthesize bounded coil-drive modes into a preallocated dense edge-EMF buffer in place.
///
/// Validates every drive against `max_amplitude` before writing and ensures all
/// accumulated edge values are finite.
pub(crate) fn synthesize_emf(
    model: &HallCtModel,
    drives: &[CoilDrive],
    max_amplitude: f64,
    out: &mut [[f64; 3]],
) -> Result<(), &'static str> {
    if drives.len() > MAX_COIL_DRIVES {
        return Err("too many coil drives");
    }
    for drive in drives {
        drive.validate(max_amplitude)?;
    }
    if out.len() != model.site_count() {
        return Err("internal EMF buffer length mismatch");
    }
    out.fill([0.0; 3]);
    if drives.is_empty() {
        return Ok(());
    }

    let [nx, ny, nz] = model.extents();
    let inv = [1.0 / nx as f64, 1.0 / ny as f64, 1.0 / nz as f64];
    for (site, slot) in out.iter_mut().enumerate() {
        let [x, y, z] = model
            .coordinates(site)
            .expect("site index within model.site_count()");
        let fx = x as f64 * inv[0];
        let fy = y as f64 * inv[1];
        let fz = z as f64 * inv[2];
        for drive in drives {
            if drive.amplitude == 0.0 {
                continue;
            }
            let turns = f64::from(drive.wavevector[0]) * fx
                + f64::from(drive.wavevector[1]) * fy
                + f64::from(drive.wavevector[2]) * fz
                + drive.phase_rad / TAU;
            let (sin_val, _) = sin_cos_turns(turns);
            let val = drive.amplitude * sin_val;
            let axis = usize::from(drive.axis);
            let sum = slot[axis] + val;
            if !sum.is_finite() {
                return Err("synthesized external EMF overflowed");
            }
            slot[axis] = sum;
        }
    }
    Ok(())
}

//! Deterministic seeded procedural task generators and RLVR curriculum specifications.

use std::{f64::consts::TAU, num::NonZeroU32};

use num_bigint::{BigInt, BigUint};

use crate::{
    Axis3, Grid3, GridLimits, SolveOptions, StepLimits, Stokes3Limits, TransverseTransfer,
    binary64::{nearest, units},
    certs::hall::resistance::{HatMoments, hat_moments},
    hall_ct::{
        HallCtGridLimits, HallCtLimits, HallCtSpec,
        certify::wave::{WaveGraph, WaveReference},
    },
    sha256::Sha256,
};

use super::RlvrError;

/// Portable IEEE-754 sine and cosine of `turns * 2*pi` using only basic floating operations.
///
/// Avoids platform-dependent libm `sin`/`cos` so seeded task generation and coil EMF
/// synthesis produce bit-identical fields and transcript digests across targets.
pub(crate) fn det_sin_cos_turns(turns: f64) -> (f64, f64) {
    let t = turns - turns.round();
    let q = (t * 4.0).round();
    let u = t - q * 0.25;
    let x = u * TAU;
    let x2 = x * x;
    let s = x
        * (1.0
            - x2 / 6.0
                * (1.0
                    - x2 / 20.0
                        * (1.0
                            - x2 / 42.0
                                * (1.0
                                    - x2 / 72.0
                                        * (1.0
                                            - x2 / 110.0
                                                * (1.0 - x2 / 156.0 * (1.0 - x2 / 210.0)))))));
    let c = 1.0
        - x2 / 2.0
            * (1.0
                - x2 / 12.0
                    * (1.0
                        - x2 / 30.0
                            * (1.0
                                - x2 / 56.0
                                    * (1.0
                                        - x2 / 90.0
                                            * (1.0
                                                - x2 / 132.0
                                                    * (1.0 - x2 / 182.0 * (1.0 - x2 / 240.0)))))));
    match (q as i32).rem_euclid(4) {
        0 => (s, c),
        1 => (c, -s),
        2 => (-s, -c),
        _ => (-c, s),
    }
}

/// Conservative outward upper bound on the piecewise-linear form norm
/// `sqrt(sum_i |s_{i+1} - s_i|^2 / rho_i)` on the unit grid.
///
/// Uses upward-rounded IEEE-754 arithmetic (`next_up` margins) so the returned bound
/// is never smaller than the exact real derivative form norm required by `WaveRun`.
pub(crate) fn piecewise_linear_form_norm_up(
    target_reciprocal: &[u32],
    samples: &[[f64; 2]],
) -> Result<f64, RlvrError> {
    let n = target_reciprocal.len();
    if n < 3 || samples.len() != n {
        return Err(RlvrError::InvalidTask);
    }
    let mut sum_up = 0.0_f64;
    for i in 0..n {
        let rho = target_reciprocal[i];
        if rho == 0 {
            return Err(RlvrError::InvalidTask);
        }
        let s0 = samples[i];
        let s1 = samples[(i + 1) % n];
        if !(s0[0].is_finite() && s0[1].is_finite() && s1[0].is_finite() && s1[1].is_finite()) {
            return Err(RlvrError::InvalidTask);
        }
        let dy_raw = (s1[0] - s0[0]).abs();
        let dz_raw = (s1[1] - s0[1]).abs();
        let dy_up = if dy_raw == 0.0 { 0.0 } else { dy_raw.next_up() };
        let dz_up = if dz_raw == 0.0 { 0.0 } else { dz_raw.next_up() };
        let dy2_up = (dy_up * dy_up).next_up();
        let dz2_up = (dz_up * dz_up).next_up();
        let diff_sq_up = if dy_up == 0.0 && dz_up == 0.0 {
            0.0
        } else {
            (dy2_up + dz2_up).next_up()
        };
        let term_up = if diff_sq_up == 0.0 {
            0.0
        } else {
            (diff_sq_up / f64::from(rho)).next_up()
        };
        sum_up = if term_up == 0.0 {
            sum_up
        } else {
            (sum_up + term_up).next_up()
        };
        if !sum_up.is_finite() {
            return Err(RlvrError::InvalidTask);
        }
    }
    if sum_up == 0.0 {
        return Ok(0.0);
    }
    let root = sum_up.sqrt();
    let root_up = if root * root < sum_up {
        root.next_up()
    } else {
        root
    };
    if !root_up.is_finite() {
        return Err(RlvrError::InvalidTask);
    }
    Ok(root_up)
}

/// Curriculum difficulty tier controlling grid scale, stiffness, inclusions, and budget tightness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Difficulty {
    /// Small grid, mild stiffness, generous work-credit headroom.
    Easy,
    /// Moderate 3D grid with localized material contrast and tighter bounds.
    Medium,
    /// Larger 3D grid, strong localized contrast, and tight tolerances and budget.
    Hard,
}

impl Difficulty {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Easy => 0,
            Self::Medium => 1,
            Self::Hard => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Easy),
            1 => Some(Self::Medium),
            2 => Some(Self::Hard),
            _ => None,
        }
    }
}

/// Verifiable RLVR task family built directly on `mhd`'s formal certificates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TaskKind {
    /// Adaptive pure-Hall time-stepping and solver selection gated by `certify_temporal` + `certify_frozen`.
    AdaptiveWhistler,
    /// Closed-loop active resistive Hall control via bounded coil drives gated by `certify_resistive_coercivity`.
    ResistiveControl,
    /// Tier-1 continuation slab witness synthesis gated by `certify_midpoint_branch`.
    BranchWitnessSynthesis,
    /// Periodic layered Hall-coefficient inverse design verified by multi-step `WaveRun`.
    MaterialWaveDesign,
    /// Closed-loop 3D periodic Stokes-MHD shear braking and Ohmic heating control via 3-axis induction.
    StokesShearControl,
}

impl TaskKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::AdaptiveWhistler => 0,
            Self::ResistiveControl => 1,
            Self::BranchWitnessSynthesis => 2,
            Self::MaterialWaveDesign => 3,
            Self::StokesShearControl => 4,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::AdaptiveWhistler),
            1 => Some(Self::ResistiveControl),
            2 => Some(Self::BranchWitnessSynthesis),
            3 => Some(Self::MaterialWaveDesign),
            4 => Some(Self::StokesShearControl),
            _ => None,
        }
    }
}

/// Task-family-specific verification parameters and terminal goal bounds.
#[derive(Clone, Debug)]
pub enum TaskGoal {
    /// Reach `horizon_time` with every step passing local ODE temporal and frozen-current checks.
    AdaptiveWhistler {
        /// Target physical horizon time in seconds.
        horizon_time: f64,
        /// Maximum allowed local ODE error per step in T (`certify_temporal`).
        max_step_temporal_error: f64,
        /// Maximum single-step duration admitted by the task in seconds.
        max_timestep: f64,
        /// Background Hall coefficient (useful hint for inclusion-aware Newton).
        background_k: f64,
    },
    /// Steer fluctuation magnetic energy into `[target_energy_lo, target_energy_hi]` safely.
    ResistiveControl {
        /// Target physical horizon time in seconds (optional ceiling; reaching band also wins).
        horizon_time: f64,
        /// Lower bound of the target fluctuation energy band.
        target_energy_lo: f64,
        /// Upper bound of the target fluctuation energy band.
        target_energy_hi: f64,
        /// Maximum allowed absolute sinusoidal EMF amplitude per coil drive in V.
        max_emf_amplitude: f64,
        /// Maximum single-step duration admitted by the task in seconds.
        max_timestep: f64,
        /// Maximum allowed peak edge current density `|J|` in A/m^2.
        max_current_density_limit: f64,
        /// Minimum required resistive coercivity margin (`sigma_min` lower bound in `(0, 1]`).
        min_coercivity_margin: f64,
    },
    /// Synthesize a Tier-1 `BranchVerifier` certificate for a pre-committed exact dyadic step.
    BranchWitnessSynthesis {
        /// Exact dyadic timestep of the committed pure-Hall transition to certify.
        step_duration: f64,
        /// Maximum certified physical Euclidean l2 endpoint error in Wb.
        target_error_wb: f64,
    },
    /// Design a periodic 1D Hall-coefficient profile passing multi-step `WaveRun` bounds.
    MaterialWaveDesign {
        /// Positive integer reciprocal resistance profile per x-cell (`1..=4`).
        target_reciprocal: Vec<u32>,
        /// Registered forward-link hat moments derived from `target_reciprocal`.
        hat_moments: Vec<HatMoments>,
        /// Exact initial transverse field samples `[By, Bz]` per x-site.
        reference_samples: Vec<[f64; 2]>,
        /// Shared `WaveReference` passed to `WaveRun`.
        reference: WaveReference,
        /// Number of midpoint steps verified inside each `WaveRun` evaluation.
        horizon_steps: u32,
        /// Maximum allowed `WaveCertificate::field_error` in T sqrt(m).
        max_wave_error: f64,
        /// Maximum allowed `WaveCertificate::accumulated_defect` in T sqrt(m).
        max_accumulated_defect: f64,
        /// Allowed Hall-coefficient search range `[min_k, max_k]`.
        hall_coeff_bounds: [f64; 2],
        /// Allowed midpoint timestep range `[min_dt, max_dt]`.
        timestep_bounds: [f64; 2],
    },
    /// Brake 3D periodic shear kinetic energy into a target band with Ohmic heating under hotspot limits.
    StokesShearControl {
        /// Target physical horizon time ceiling in seconds.
        horizon_time: f64,
        /// Lower bound of the terminal fluid kinetic energy band in J.
        target_kinetic_lo: f64,
        /// Upper bound of the terminal fluid kinetic energy band in J.
        target_kinetic_hi: f64,
        /// Minimum cumulative Ohmic heat required across accepted steps in J.
        min_ohmic_heat: f64,
        /// Maximum per-cell Ohmic heat permitted in any single step in J (thermal safety envelope).
        max_cell_ohmic_heat: f64,
        /// Maximum absolute imposed magnetic induction per axis (`|Bx|, |By|, |Bz|`) in T.
        max_induction_tesla: f64,
        /// Maximum single-step duration admitted by the task in seconds.
        max_timestep: f64,
        /// Optional Tier-1 `MidpointModel` binary current exponent; when `Some`, every step must
        /// bind `MidpointModel`. Canonical seeded generation sets `None` so unconstrained 3-axis
        /// induction works across all tiers; custom tasks setting `Some` are bound to their
        /// explicit specification and are not reconstructed by seeded `replay_and_verify`.
        midpoint_current_exponent: Option<i16>,
    },
}

/// Backend-specific physical model specification, initial state, and solver limits.
#[derive(Clone, Debug)]
pub enum TaskPhysics {
    /// 3D periodic constrained-transport Hall-MHD specification (`HallCtModel`).
    HallCt {
        /// Underlying Hall-CT physical model specification.
        model_spec: HallCtSpec,
        /// Initial divergence-free lower-face magnetic flux field.
        initial_flux: Vec<[f64; 3]>,
        /// Solver and conservation gate limits.
        limits: HallCtLimits,
    },
    /// 3D periodic coupled Stokes-MHD specification (`PeriodicMhd3`).
    PeriodicStokes {
        /// Periodic 3D grid cell counts `[nx, ny, nz]`.
        shape: [usize; 3],
        /// Periodic physical domain lengths `[lx, ly, lz]` in m.
        lengths: [f64; 3],
        /// Uniform fluid mass density in kg/m^3.
        density: f64,
        /// Uniform kinematic viscosity in m^2/s.
        viscosity: f64,
        /// Per-face electrical conductivity in S/m (native `Grid3::faces` order).
        conductivity: Vec<f64>,
        /// Default uniform imposed magnetic induction `[Bx, By, Bz]` in T.
        default_induction: [f64; 3],
        /// Transverse velocity/force transfer scheme.
        transfer: TransverseTransfer,
        /// Initial divergence-free face normal velocity field in m/s (native `Grid3::faces` order).
        initial_velocity: Vec<f64>,
        /// Coupled fluid-electromagnetic tolerances and iteration bounds.
        limits: StepLimits,
    },
}

/// Complete deterministic specification of one verifiable RLVR task instance.
#[derive(Clone, Debug)]
pub struct TaskSpec {
    /// Task family.
    pub kind: TaskKind,
    /// Curriculum difficulty tier.
    pub difficulty: Difficulty,
    /// Seed used to generate this instance.
    pub seed: u64,
    /// Backend-specific physical model, initial state, and solver limits.
    pub physics: TaskPhysics,
    /// Episode logical work-credit budget.
    pub budget_credits: u64,
    /// Maximum actions permitted before episode termination.
    pub max_steps: u32,
    /// Family-specific verification rules and goal bounds.
    pub goal: TaskGoal,
}

impl TaskSpec {
    /// Deterministically generate a validated RLVR task instance from `(kind, difficulty, seed)`.
    pub fn generate(kind: TaskKind, difficulty: Difficulty, seed: u64) -> Result<Self, RlvrError> {
        let mut rng = SeededRng::new(seed, kind.tag(), difficulty.tag());
        match kind {
            TaskKind::AdaptiveWhistler => generate_adaptive_whistler(difficulty, seed, &mut rng),
            TaskKind::ResistiveControl => generate_resistive_control(difficulty, seed, &mut rng),
            TaskKind::BranchWitnessSynthesis => generate_branch_witness(difficulty, seed, &mut rng),
            TaskKind::MaterialWaveDesign => {
                generate_material_wave_design(difficulty, seed, &mut rng)
            }
            TaskKind::StokesShearControl => {
                generate_stokes_shear_control(difficulty, seed, &mut rng)
            }
        }
    }

    /// Canonical SHA-256 digest of the task's initial physical field (magnetic flux or velocity).
    pub(crate) fn initial_state_digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        match &self.physics {
            TaskPhysics::HallCt { initial_flux, .. } => {
                h.update(b"mhd::rlvr::initial_flux::v1");
                h.update_usize(initial_flux.len());
                for row in initial_flux {
                    for &v in row {
                        h.update_f64(v);
                    }
                }
            }
            TaskPhysics::PeriodicStokes {
                initial_velocity, ..
            } => {
                h.update(b"mhd::rlvr::initial_velocity::v1");
                h.update_usize(initial_velocity.len());
                for &v in initial_velocity {
                    h.update_f64(v);
                }
            }
        }
        h.finalize()
    }
}

/// Deterministic SplitMix64 PRNG for zero-dependency cross-platform task generation.
#[derive(Clone, Copy, Debug)]
struct SeededRng {
    state: u64,
}

impl SeededRng {
    fn new(seed: u64, kind_tag: u8, diff_tag: u8) -> Self {
        let domain = (u64::from(kind_tag) << 8) | u64::from(diff_tag);
        let mixed = splitmix64(seed ^ domain.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        Self { state: mixed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        splitmix64(self.state)
    }

    /// Uniform `f64` in `[0.0, 1.0)`.
    fn next_unit_f64(&mut self) -> f64 {
        // Use top 53 bits for exact dyadic uniform sampling in [0, 1).
        let bits = self.next_u64() >> 11;
        (bits as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// Uniform `f64` in `[lo, hi)`.
    fn next_range(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * self.next_unit_f64()
    }

    /// Uniform `usize` in `0..upper` (requires `upper > 0`), computed in `u64` for 32/64-bit portability.
    fn next_usize(&mut self, upper: usize) -> usize {
        (self.next_u64() % (upper as u64)) as usize
    }
}

const fn splitmix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn default_rlvr_limits(max_iterations: u32) -> HallCtLimits {
    HallCtLimits {
        max_iterations: NonZeroU32::new(max_iterations).expect("nonzero max_iterations"),
        faraday_residual: 1e-12,
        divergence: 1e-12,
        energy_balance: 1e-10,
        relaxation: 1.0,
    }
}

fn seeded_divergence_free_flux(
    model: &crate::hall_ct::HallCtModel,
    amp: f64,
    guide_flux: [f64; 3],
    rng: &mut SeededRng,
) -> Result<Vec<[f64; 3]>, RlvrError> {
    let sites = model.site_count();
    let [nx, ny, nz] = model.extents();
    let phi_x = rng.next_unit_f64();
    let phi_y = rng.next_unit_f64();
    let phi_z = rng.next_unit_f64();
    let mut potential = Vec::new();
    potential
        .try_reserve_exact(sites)
        .map_err(|_| RlvrError::Allocation)?;
    for site in 0..sites {
        let [x, y, z] = model.coordinates(site).expect("valid site");
        let fx = x as f64 / nx as f64;
        let fy = y as f64 / ny as f64;
        let fz = z as f64 / nz as f64;
        let (sx, _) = det_sin_cos_turns(fy + fz + phi_x);
        let (_, cy) = det_sin_cos_turns(fx + fz + phi_y);
        let (sz, _) = det_sin_cos_turns(fx + fy + phi_z);
        potential.push([amp * sx, amp * cy, amp * sz]);
    }
    Ok(model.flux_from_potential(&potential, guide_flux)?)
}

fn generate_adaptive_whistler(
    difficulty: Difficulty,
    seed: u64,
    rng: &mut SeededRng,
) -> Result<TaskSpec, RlvrError> {
    let (extents, spacing, bg_k, inclusion_k, amp, horizon, max_err, max_dt, budget, max_steps) =
        match difficulty {
            Difficulty::Easy => (
                [1, 1, 8],
                [0.5, 0.5, 0.5],
                0.25,
                None,
                0.02,
                0.04,
                5e-4,
                0.04,
                400_000,
                32,
            ),
            Difficulty::Medium => (
                [4, 2, 4],
                [0.5, 0.5, 0.5],
                0.2,
                Some(1.5),
                0.015,
                0.02,
                1e-3,
                0.02,
                1_500_000,
                32,
            ),
            Difficulty::Hard => (
                [4, 4, 4],
                [0.5, 0.5, 0.5],
                0.2,
                Some(3.0),
                0.012,
                0.02,
                1e-3,
                0.02,
                3_000_000,
                40,
            ),
        };
    let sites = extents[0] * extents[1] * extents[2];
    let limits_grid = HallCtGridLimits { max_sites: sites };
    let mut model_spec = HallCtSpec::uniform(extents, spacing, bg_k, 0.0, limits_grid)?;
    if let Some(inc_k) = inclusion_k {
        let inc_site = rng.next_usize(sites);
        model_spec.hall_coefficient[inc_site] = inc_k;
    }
    let model = model_spec.clone().build(limits_grid)?;
    let guide_z = rng.next_range(0.2, 0.35);
    let initial_flux = if extents == [1, 1, 8] {
        // Pure circularly polarized z-propagating whistler wave (zero exact divergence).
        let phase0 = rng.next_unit_f64();
        let mut flux = Vec::new();
        flux.try_reserve_exact(sites)
            .map_err(|_| RlvrError::Allocation)?;
        for z in 0..8 {
            let (s, c) = det_sin_cos_turns((z as f64) / 8.0 + phase0);
            flux.push([amp * c, amp * s, guide_z]);
        }
        flux
    } else {
        seeded_divergence_free_flux(&model, amp, [0.0, 0.0, guide_z], rng)?
    };
    Ok(TaskSpec {
        kind: TaskKind::AdaptiveWhistler,
        difficulty,
        seed,
        physics: TaskPhysics::HallCt {
            model_spec,
            initial_flux,
            limits: default_rlvr_limits(48),
        },
        budget_credits: budget,
        max_steps,
        goal: TaskGoal::AdaptiveWhistler {
            horizon_time: horizon,
            max_step_temporal_error: max_err,
            max_timestep: max_dt,
            background_k: bg_k,
        },
    })
}

fn generate_resistive_control(
    difficulty: Difficulty,
    seed: u64,
    rng: &mut SeededRng,
) -> Result<TaskSpec, RlvrError> {
    let (extents, spacing, k_base, eta, max_emf, max_dt, max_j, min_margin, budget, max_steps) =
        match difficulty {
            Difficulty::Easy => (
                [4, 2, 2],
                [0.5, 0.5, 0.5],
                0.2,
                0.15,
                0.25,
                0.05,
                40.0,
                0.25,
                600_000,
                20,
            ),
            Difficulty::Medium => (
                [4, 4, 2],
                [0.5, 0.5, 0.5],
                0.3,
                0.12,
                0.2,
                0.04,
                35.0,
                0.35,
                1_200_000,
                24,
            ),
            Difficulty::Hard => (
                [4, 4, 4],
                [0.5, 0.5, 0.5],
                0.4,
                0.1,
                0.18,
                0.03,
                30.0,
                0.45,
                2_500_000,
                30,
            ),
        };
    let sites = extents[0] * extents[1] * extents[2];
    let limits_grid = HallCtGridLimits { max_sites: sites };
    let mut model_spec = HallCtSpec::uniform(extents, spacing, k_base, eta, limits_grid)?;
    if difficulty == Difficulty::Hard {
        for k in &mut model_spec.hall_coefficient {
            *k = k_base * rng.next_range(0.5, 1.5);
        }
    }
    let model = model_spec.clone().build(limits_grid)?;
    let initial_flux = seeded_divergence_free_flux(&model, 0.025, [0.0, 0.0, 0.15], rng)?;
    let state0 = crate::hall_ct::HallCtState::new(
        std::sync::Arc::clone(&model),
        initial_flux.clone(),
        0.0,
        1e-12,
    )?;
    let e0 = state0.diagnostics()?.fluctuation_energy;
    // Alternate between damping and energizing targets based on seed parity.
    let (target_energy_lo, target_energy_hi) = if seed.is_multiple_of(2) {
        (0.0, (e0 * 0.65).max(1e-6))
    } else {
        (e0 * 1.35, e0 * 3.5 + 1e-3)
    };
    Ok(TaskSpec {
        kind: TaskKind::ResistiveControl,
        difficulty,
        seed,
        physics: TaskPhysics::HallCt {
            model_spec,
            initial_flux,
            limits: default_rlvr_limits(48),
        },
        budget_credits: budget,
        max_steps,
        goal: TaskGoal::ResistiveControl {
            horizon_time: max_dt * f64::from(max_steps),
            target_energy_lo,
            target_energy_hi,
            max_emf_amplitude: max_emf,
            max_timestep: max_dt,
            max_current_density_limit: max_j,
            min_coercivity_margin: min_margin,
        },
    })
}

fn generate_branch_witness(
    difficulty: Difficulty,
    seed: u64,
    rng: &mut SeededRng,
) -> Result<TaskSpec, RlvrError> {
    let (extents, k, step_duration, amp, target_error_wb, budget, max_steps) = match difficulty {
        Difficulty::Easy => ([2, 2, 2], 0.25, 1.0 / 32.0, 0.015, 1e-3, 1_000_000, 8),
        Difficulty::Medium => ([4, 2, 2], 0.5, 1.0 / 16.0, 0.02, 5e-4, 3_000_000, 8),
        Difficulty::Hard => ([4, 2, 2], 0.75, 1.0 / 8.0, 0.025, 5e-4, 6_000_000, 8),
    };
    let sites = extents[0] * extents[1] * extents[2];
    let limits_grid = HallCtGridLimits { max_sites: sites };
    let model_spec = HallCtSpec::uniform(extents, [1.0; 3], k, 0.0, limits_grid)?;
    let model = model_spec.clone().build(limits_grid)?;
    let guide = [0.0, 0.0, rng.next_range(0.15, 0.3)];
    let initial_flux = seeded_divergence_free_flux(&model, amp, guide, rng)?;
    Ok(TaskSpec {
        kind: TaskKind::BranchWitnessSynthesis,
        difficulty,
        seed,
        physics: TaskPhysics::HallCt {
            model_spec,
            initial_flux,
            limits: default_rlvr_limits(64),
        },
        budget_credits: budget,
        max_steps,
        goal: TaskGoal::BranchWitnessSynthesis {
            step_duration,
            target_error_wb,
        },
    })
}

fn generate_material_wave_design(
    difficulty: Difficulty,
    seed: u64,
    rng: &mut SeededRng,
) -> Result<TaskSpec, RlvrError> {
    let (n, graph, horizon_steps, max_wave_error, max_defect, budget, max_steps) = match difficulty
    {
        Difficulty::Easy => (4usize, WaveGraph::Raw, 2u32, 64.0, 1e-6, 400_000, 12),
        Difficulty::Medium => (6usize, WaveGraph::Corrected, 3u32, 64.0, 1e-6, 800_000, 12),
        Difficulty::Hard => (
            8usize,
            WaveGraph::Corrected,
            4u32,
            64.0,
            1e-6,
            1_500_000,
            12,
        ),
    };
    let mut target_reciprocal = Vec::new();
    target_reciprocal
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    for _ in 0..n {
        target_reciprocal.push(1 + (rng.next_usize(3) as u32));
    }
    let mut hats = Vec::new();
    hats.try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    for i in 0..n {
        let l = target_reciprocal[(i + n - 1) % n];
        let r = target_reciprocal[i];
        let h = hat_moments(3 * l + r, l + 3 * r).ok_or(RlvrError::InvalidTask)?;
        hats.push(h);
    }

    let phase0 = rng.next_unit_f64();
    let amp = 0.25;
    let mut reference_samples = Vec::new();
    reference_samples
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    let mut initial_flux = Vec::new();
    initial_flux
        .try_reserve_exact(n)
        .map_err(|_| RlvrError::Allocation)?;
    for i in 0..n {
        let (s, c) = det_sin_cos_turns((i as f64) / (n as f64) + phase0);
        let sample = [amp * c, amp * s];
        reference_samples.push(sample);
        initial_flux.push([1.0, sample[0], sample[1]]);
    }

    // Rigorous outward upper bound on the piecewise-linear derivative form norm
    // sqrt(sum_i |s_{i+1} - s_i|^2 / rho_i) required by WaveRun.
    let exact_norm_up = piecewise_linear_form_norm_up(&target_reciprocal, &reference_samples)?;
    let energy_norm = (exact_norm_up * 1.05).max(exact_norm_up.next_up());

    let limits_grid = HallCtGridLimits { max_sites: n };
    // Base model starts with a uniform guess k = 0.5; the policy submits improved profiles.
    let model_spec = HallCtSpec::uniform([n, 1, 1], [1.0; 3], 0.5, 0.0, limits_grid)?;
    let reference = WaveReference {
        guide: 1.0,
        resistance_unit: 0.25,
        coefficient_floor: 0.25,
        energy_norm,
        graph,
    };

    Ok(TaskSpec {
        kind: TaskKind::MaterialWaveDesign,
        difficulty,
        seed,
        physics: TaskPhysics::HallCt {
            model_spec,
            initial_flux,
            limits: default_rlvr_limits(64),
        },
        budget_credits: budget,
        max_steps,
        goal: TaskGoal::MaterialWaveDesign {
            target_reciprocal,
            hat_moments: hats,
            reference_samples,
            reference,
            horizon_steps,
            max_wave_error,
            max_accumulated_defect: max_defect,
            hall_coeff_bounds: [0.25, 1.0],
            timestep_bounds: [1e-4, 0.0625],
        },
    })
}

/// Compute exact single-rounded staggered MAC kinetic energy
/// `0.5 * density * cell_volume * sum(u_f^2)` matching Navier's `kinetic_before_joules`.
///
/// Uses exact `BigInt` binary64 word arithmetic (multiples of `2^-1074`) and rounds once
/// to nearest-even so subnormal totals never underflow through intermediate squaring.
pub(crate) fn stokes_kinetic_energy(
    density: f64,
    cell_volume: f64,
    velocity: &[f64],
) -> Result<f64, RlvrError> {
    if !(density.is_finite() && density > 0.0 && cell_volume.is_finite() && cell_volume > 0.0) {
        return Err(RlvrError::InvalidTask);
    }
    let mut sum_sq = BigInt::default();
    for &u in velocity {
        if !u.is_finite() {
            return Err(RlvrError::InvalidTask);
        }
        if u != 0.0 {
            let word = units(u);
            sum_sq += &word * &word;
        }
    }
    let mass_units = units(density) * units(cell_volume);
    let one = BigUint::from(1_u8);
    // `mass_units` is in 2^-2148, `sum_sq` is in 2^-2148, and factor 0.5 shifts by -1 -> 2^-4297.
    let ke = nearest(mass_units * sum_sq, &one, -4297);
    if !ke.is_finite() {
        return Err(RlvrError::InvalidTask);
    }
    Ok(ke)
}

fn default_stokes_limits(coupling_iterations: u32, energy_joules: f64) -> StepLimits {
    StepLimits {
        fluid: Stokes3Limits {
            workspace_values: 100_000,
            momentum: 1e-11,
            divergence: 1e-11,
            velocity_imaginary: 1e-11,
            pressure_imaginary: 1e-11,
            work_balance: 1e-9,
        },
        electric: SolveOptions {
            tolerance_amperes: 1e-11,
            max_iterations: 256,
        },
        coupling_iterations: NonZeroU32::new(coupling_iterations)
            .expect("nonzero coupling_iterations"),
        energy_joules,
    }
}

fn generate_stokes_shear_control(
    difficulty: Difficulty,
    seed: u64,
    rng: &mut SeededRng,
) -> Result<TaskSpec, RlvrError> {
    let shape = [4usize, 4, 4];
    let lengths = [4.0_f64, 4.0, 4.0];
    let cells = shape[0] * shape[1] * shape[2];
    let faces = cells * 3;
    let grid = Grid3::new(shape, lengths, GridLimits { cells, faces })
        .map_err(|_| RlvrError::InvalidTask)?;
    let density = 1.0_f64;

    let (
        viscosity,
        default_induction,
        transfer,
        amps,
        max_induction,
        max_dt,
        max_cell_heat,
        lo_frac,
        hi_frac,
        min_ohmic_frac,
        budget,
        max_steps,
    ) = match difficulty {
        Difficulty::Easy => (
            0.10,
            [0.0, 0.5, 0.0],
            TransverseTransfer::Midpoint,
            [1.0, 0.0, 0.0],
            2.0,
            0.25,
            0.20,
            0.25,
            0.55,
            0.25,
            2_000_000,
            20,
        ),
        Difficulty::Medium => (
            0.08,
            [0.0, 0.5, 0.5],
            TransverseTransfer::Midpoint,
            [0.85, 0.65, 0.0],
            2.0,
            0.20,
            0.22,
            0.25,
            0.55,
            0.25,
            3_000_000,
            24,
        ),
        Difficulty::Hard => (
            0.05,
            [0.5, 0.5, 0.5],
            TransverseTransfer::OrientedQuadratic,
            [0.75, 0.60, 0.50],
            2.5,
            0.15,
            0.22,
            0.20,
            0.50,
            0.30,
            4_000_000,
            30,
        ),
    };

    // Use small exact dyadic conductivities so optional Tier-1 MidpointModel resistance
    // normalization stays well-conditioned across all difficulties.
    const MED_TABLE: [f64; 4] = [0.5, 1.0, 1.5, 2.0];
    const HARD_TABLE: [f64; 4] = [0.5, 1.0, 2.0, 3.0];
    let layer_shift = rng.next_usize(4);
    let mut conductivity = Vec::new();
    conductivity
        .try_reserve_exact(faces)
        .map_err(|_| RlvrError::Allocation)?;
    for face in grid.faces() {
        let [x, y, z] = grid.coordinates(face.tail()).expect("valid cell");
        let sigma = match difficulty {
            Difficulty::Easy => 1.0,
            Difficulty::Medium => MED_TABLE[(y + layer_shift) % 4],
            Difficulty::Hard => HARD_TABLE[(x + y + z + layer_shift) % 4],
        };
        conductivity.push(sigma);
    }

    // Build exact discrete divergence-free periodic shear:
    // u_x depends only on y, u_y depends only on z, u_z depends only on x.
    let phi_y = rng.next_unit_f64();
    let phi_z = rng.next_unit_f64();
    let phi_x = rng.next_unit_f64();
    let mut initial_velocity = Vec::new();
    initial_velocity
        .try_reserve_exact(faces)
        .map_err(|_| RlvrError::Allocation)?;
    for face in grid.faces() {
        let [x, y, z] = grid.coordinates(face.tail()).expect("valid cell");
        let u = match face.axis() {
            Axis3::X => {
                if amps[0] == 0.0 {
                    0.0
                } else {
                    let (_, c) = det_sin_cos_turns((y as f64) / (shape[1] as f64) + phi_y);
                    amps[0] * c
                }
            }
            Axis3::Y => {
                if amps[1] == 0.0 {
                    0.0
                } else {
                    let (_, c) = det_sin_cos_turns((z as f64) / (shape[2] as f64) + phi_z);
                    amps[1] * c
                }
            }
            Axis3::Z => {
                if amps[2] == 0.0 {
                    0.0
                } else {
                    let (_, c) = det_sin_cos_turns((x as f64) / (shape[0] as f64) + phi_x);
                    amps[2] * c
                }
            }
        };
        initial_velocity.push(u);
    }

    let e0 = stokes_kinetic_energy(density, grid.cell_volume(), &initial_velocity)?;
    let limits = default_stokes_limits(24, 1e-9);

    Ok(TaskSpec {
        kind: TaskKind::StokesShearControl,
        difficulty,
        seed,
        physics: TaskPhysics::PeriodicStokes {
            shape,
            lengths,
            density,
            viscosity,
            conductivity,
            default_induction,
            transfer,
            initial_velocity,
            limits,
        },
        budget_credits: budget,
        max_steps,
        goal: TaskGoal::StokesShearControl {
            horizon_time: max_dt * f64::from(max_steps),
            target_kinetic_lo: e0 * lo_frac,
            target_kinetic_hi: e0 * hi_frac,
            min_ohmic_heat: e0 * min_ohmic_frac,
            max_cell_ohmic_heat: max_cell_heat,
            max_induction_tesla: max_induction,
            max_timestep: max_dt,
            midpoint_current_exponent: None,
        },
    })
}

//! Coupled fixed-guide incompressible Hall-Alfven time-stepper on `hall_ct`'s periodic MAC grid.
//!
//! Advances coupled lower-face velocity `u` (m/s), lower-face magnetic flux `b` (Wb), and
//! zero-mean cell pressure `p` (Pa) using an implicit midpoint (Crank-Nicolson) discretization
//! built directly on [`FixedGuideTangent`] and `hall_ct`'s constrained-transport induction
//! operators:
//!
//! - Induction: `db/dt = -C (E_res(b) + E_hall(b) + E_mot(u))` with discrete `div(b) = 0`, where
//!   `E_mot(u) = -(1/2) m(u)` gives `-C E_mot(u) = +(1/2) C m(u)`.
//! - Momentum: `rho V du/dt = F_L(b) + (rho nu / V) F_visc(u) + F_press(p)` with discrete
//!   `div(A u) = 0`, where `F_L(b) = L(q) / (2 mu V)` and `q = C^T (h^2 b)`.
//!
//! While the unrounded discrete equations preserve exact zero divergence, floating-point state
//! admission and step acceptance enforce caller-configured tolerances in [`CoupledHallLimits`].
//! At every accepted step, outward-bounded physical-space residuals, outward-bounded discrete
//! velocity and magnetic divergences, work pairing `<u, L> + <hodge b, C m> = 0`, and
//! outward-bounded total energy balance `E_kin + E_mag + viscous_dissipation +
//! resistive_dissipation` are verified before state mutation.
//!
//! # Scope and trust boundary
//!
//! The runtime uses binary64, portable Fourier transforms and exponent-scaled
//! stencils. With `cert`, `cert::ct_induction::tangent::evaluate` independently
//! checks integer tangents and work pairings under the supplied premises.

mod arithmetic;
#[cfg(any(test, feature = "cert"))]
mod binder;
mod operators;
#[cfg(any(test, feature = "cert"))]
mod pairing;
mod spectral;

#[cfg(any(test, feature = "cert"))]
pub use binder::{NativeCtBindError, NativeCtQuantization, NativeCtTangentBinding};

use std::{array, num::NonZeroU32, sync::Arc};

use operators::{
    checked_enclosure_f64, du_divergence_is_exact_zero, kinetic_energy_scaled,
    lorentz_divergence_is_exact_zero, lorentz_load_doubled_scaled, magnetic_energy_scaled,
    max_velocity_divergence_up, motional_voltage_doubled_scaled, pressure_force_scaled,
    scaled_hodge_dot, scaled_vector_dot, velocity_divergence_is_zero, viscous_force_scaled,
};
use spectral::CoupledSpectral;

use super::{
    HallCtBudget, HallCtError, HallCtGridLimits, HallCtModel, HallCtSpec, HallCtStage,
    arith::{ScaledPairErr, ScaledVal, StackExactSum, exact_mul_pair, exact_sum_pair},
    check_finite,
    fluid_tangent::{FixedGuideTangent, FluidTangentError},
    operator::{
        EmfScratch, backward_curl_weighted_scaled, evaluate_hall_emf_num,
        evaluate_resistive_curl_dt, exact_guide_flux, forward_curl_exact, max_divergence,
        model_volume_exact,
    },
    try_vec_filled,
};
use crate::sha256::Sha256;

/// Refusal to build a coupled fixed-guide model, admit a state, or advance a step.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum CoupledHallError {
    /// Underlying Hall-CT model, allocation, nonfinite, cancellation, or budget error.
    #[error(transparent)]
    Induction(#[from] HallCtError),
    /// Fixed-guide tangent geometry or operator error.
    #[error(transparent)]
    Tangent(#[from] FluidTangentError),
    /// Fluid mass density must be finite and strictly positive.
    #[error("fluid density must be finite and strictly positive")]
    InvalidDensity,
    /// Magnetic permeability must be finite and strictly positive.
    #[error("magnetic permeability must be finite and strictly positive")]
    InvalidPermeability,
    /// Kinematic viscosity must be finite and nonnegative.
    #[error("kinematic viscosity must be finite and nonnegative")]
    InvalidViscosity,
    /// Derived physical scaling factors overflowed or underflowed `f64`.
    #[error("derived physical scaling parameters are out of representable f64 range")]
    InvalidPhysicalScale,
    /// State time was not finite.
    #[error("state time must be finite")]
    InvalidTime,
    /// Timestep was not finite, not strictly positive, did not advance time, or step overflowed.
    #[error("timestep must be finite, positive, advance state time, and not overflow step count")]
    InvalidTimestep,
    /// A configured tolerance or relaxation factor was invalid.
    #[error("step limits must be finite and nonnegative, with relaxation in (0, 1]")]
    InvalidLimits,
    /// A supplied field length did not match the model site count.
    #[error("expected {expected} field rows, received {actual}")]
    FieldShape {
        /// Model site count.
        expected: usize,
        /// Supplied slice length.
        actual: usize,
    },
    /// Workspace did not match the state's model fingerprint or dimensions.
    #[error("coupled workspace does not match state model")]
    WorkspaceMismatch,
    /// Discrete velocity or magnetic divergence exceeded the configured limit.
    #[error(
        "divergence exceeded limits (velocity {velocity:.3e} vs limit {velocity_limit:.3e}, \
         magnetic {magnetic:.3e} vs limit {magnetic_limit:.3e})"
    )]
    DivergenceExceeded {
        /// Outward upper bound on `|div(A u)|` in m^3/s.
        velocity: f64,
        /// Outward upper bound on `|div(b)|` in Wb.
        magnetic: f64,
        /// Configured velocity divergence limit in m^3/s.
        velocity_limit: f64,
        /// Configured magnetic divergence limit in Wb.
        magnetic_limit: f64,
    },
    /// Implicit midpoint iteration did not converge within `max_iterations`.
    #[error(
        "coupled midpoint step did not converge in {iterations} iterations \
         (velocity residual {velocity_residual:.3e}, magnetic residual {magnetic_residual:.3e})"
    )]
    ConvergenceFailed {
        /// Completed preconditioned updates.
        iterations: u32,
        /// Outward upper bound on maximum velocity residual in m/s.
        velocity_residual: f64,
        /// Outward upper bound on maximum magnetic flux residual in Wb.
        magnetic_residual: f64,
    },
    /// Outward-bounded work-pairing defect `|lorentz_work + ideal_magnetic_work|` exceeded limit.
    #[error("work-pairing defect {defect:.3e} J exceeds limit {limit:.3e} J")]
    WorkPairingExceeded {
        /// Outward upper bound on `|lorentz_work + ideal_magnetic_work|` in J.
        defect: f64,
        /// Configured energy limit in J.
        limit: f64,
    },
    /// Outward-bounded total energy balance defect exceeded the configured tolerance.
    #[error("total energy defect {defect:.3e} J exceeds limit {limit:.3e} J")]
    EnergyBalanceExceeded {
        /// Outward upper bound on total energy balance defect in J.
        defect: f64,
        /// Configured limit in J.
        limit: f64,
    },
}

/// Declarative parameters for a coupled fixed-guide Hall-Alfven model.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub struct CoupledHallSpec {
    /// Underlying constrained-transport Hall and resistive induction model spec.
    pub induction: HallCtSpec,
    /// Uniform guide magnetic flux density `[gx, gy, gz]` in T.
    ///
    /// `guide` controls the fixed-guide fluid tangent coupling (motional voltage `u x B_0` and
    /// Lorentz force `J x B_0`). The Hall EMF is evaluated on the evolving magnetic flux `B`,
    /// whose spatial mean is conserved by the unrounded midpoint equations (binary64 rounding of
    /// accepted iterates may introduce ULP-level drift) and may differ from `guide`.
    pub guide: [f64; 3],
    /// Uniform fluid mass density `rho` in kg/m^3.
    pub density: f64,
    /// Uniform magnetic permeability `mu` in H/m.
    pub permeability: f64,
    /// Uniform kinematic viscosity `nu` in m^2/s.
    pub kinematic_viscosity: f64,
}

impl CoupledHallSpec {
    /// Couple an induction spec, including site-dependent Hall coefficients,
    /// to a uniform fluid. [`Self::build`] checks all physical parameters.
    pub fn new(
        induction: HallCtSpec,
        guide: [f64; 3],
        density: f64,
        permeability: f64,
        kinematic_viscosity: f64,
    ) -> Self {
        Self {
            induction,
            guide,
            density,
            permeability,
            kinematic_viscosity,
        }
    }

    /// Build a uniform-parameter coupled Hall-Alfven specification.
    #[allow(clippy::too_many_arguments)]
    pub fn uniform(
        extents: [usize; 3],
        spacing: [f64; 3],
        guide: [f64; 3],
        density: f64,
        permeability: f64,
        kinematic_viscosity: f64,
        hall_coefficient: f64,
        resistivity: f64,
        limits: HallCtGridLimits,
    ) -> Result<Self, CoupledHallError> {
        let induction =
            HallCtSpec::uniform(extents, spacing, hall_coefficient, resistivity, limits)?;
        Ok(Self::new(
            induction,
            guide,
            density,
            permeability,
            kinematic_viscosity,
        ))
    }

    /// Validate parameters and compile an immutable `Arc<CoupledHallModel>`.
    pub fn build(
        self,
        limits: HallCtGridLimits,
    ) -> Result<Arc<CoupledHallModel>, CoupledHallError> {
        if !(self.density.is_finite() && self.density > 0.0) {
            return Err(CoupledHallError::InvalidDensity);
        }
        if !(self.permeability.is_finite() && self.permeability > 0.0) {
            return Err(CoupledHallError::InvalidPermeability);
        }
        if !(self.kinematic_viscosity.is_finite() && self.kinematic_viscosity >= 0.0) {
            return Err(CoupledHallError::InvalidViscosity);
        }
        let induction = self.induction.build(limits)?;
        let tangent = FixedGuideTangent::from_model(&induction, self.guide)?;

        let spacing_s = tangent.spacing().map(ScaledVal::from_f64);
        let guide_s = self.guide.map(ScaledVal::from_f64);
        let motion_left_ex = [
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[0], guide_s[2])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[1], guide_s[0])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[2], guide_s[1])),
        ];
        let motion_right_ex = [
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[0], guide_s[1])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[1], guide_s[2])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[2], guide_s[0])),
        ];
        let h2_ex = spacing_s.map(|x| ScaledPairErr::from_pair(exact_mul_pair(x, x)));
        let area_ex = [
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[1], spacing_s[2])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[2], spacing_s[0])),
            ScaledPairErr::from_pair(exact_mul_pair(spacing_s[0], spacing_s[1])),
        ];
        let area2_ex = area_ex.map(|a| a.mul_exact(a));
        let v_ex = model_volume_exact(&induction);
        let v2_ex = v_ex.mul_exact(v_ex);
        let v3_ex = v2_ex.mul_exact(v_ex);
        let rho_ex = ScaledPairErr::from_f64(self.density);
        let mu_ex = ScaledPairErr::from_f64(self.permeability);
        let nu_ex = ScaledPairErr::from_f64(self.kinematic_viscosity);
        let eta_ex = ScaledPairErr::from_f64(induction.resistivity());
        let rho_v_ex = rho_ex.mul_exact(v_ex);
        let mu_v_ex = mu_ex.mul_exact(v_ex);
        let a_u_sv = scaled_sqrt_pos(rho_v_ex).ok_or(CoupledHallError::InvalidPhysicalScale)?;
        let a_b_sv = scaled_inv_sqrt_pos(mu_v_ex).ok_or(CoupledHallError::InvalidPhysicalScale)?;
        let mu_rho_ex = ScaledPairErr::from_pair(exact_mul_pair(
            ScaledVal::from_f64(self.permeability),
            ScaledVal::from_f64(self.density),
        ));
        let sqrt_mu_rho_ex =
            scaled_sqrt_pair_pos(mu_rho_ex).ok_or(CoupledHallError::InvalidPhysicalScale)?;
        let inv_sqrt_mu_rho_ex = ScaledPairErr::from_f64(1.0).div_exact(sqrt_mu_rho_ex);
        let a_u_ex = ScaledPairErr::from_scaled(a_u_sv);
        let a_b_ex = ScaledPairErr::from_scaled(a_b_sv);
        let a_u_check = a_u_sv
            .to_f64_checked(HallCtStage::Model)
            .map_err(|_| CoupledHallError::InvalidPhysicalScale)?;
        let a_b_check = a_b_sv
            .to_f64_checked(HallCtStage::Model)
            .map_err(|_| CoupledHallError::InvalidPhysicalScale)?;
        let inv_sqrt_check = inv_sqrt_mu_rho_ex
            .to_f64_checked(HallCtStage::Model)
            .map_err(|_| CoupledHallError::InvalidPhysicalScale)?;
        if !(a_u_check.is_finite()
            && a_u_check > 0.0
            && a_b_check.is_finite()
            && a_b_check > 0.0
            && inv_sqrt_check.is_finite()
            && inv_sqrt_check > 0.0)
        {
            return Err(CoupledHallError::InvalidPhysicalScale);
        }
        let mut guide_flux = [0.0; 3];
        for (slot, (&g, &a_ex)) in guide_flux
            .iter_mut()
            .zip(self.guide.iter().zip(area_ex.iter()))
        {
            *slot = ScaledPairErr::from_f64(g)
                .mul_exact(a_ex)
                .to_f64_checked(HallCtStage::Model)
                .map_err(|_| CoupledHallError::InvalidPhysicalScale)?;
        }
        let mut alfven_velocity = [0.0; 3];
        for (slot, &g) in alfven_velocity.iter_mut().zip(self.guide.iter()) {
            if alfven_component_overflows_f64(g, self.permeability, self.density) {
                return Err(CoupledHallError::InvalidPhysicalScale);
            }
            *slot = match ScaledPairErr::from_f64(g)
                .div_exact(sqrt_mu_rho_ex)
                .to_f64_checked(HallCtStage::Model)
            {
                Ok(v) => v,
                Err(_) => g.signum() * f64::MAX,
            };
        }
        let one = ScaledPairErr::from_f64(1.0);
        let viscous_power_scale_ex = rho_ex.mul_exact(nu_ex).div_exact(v_ex);
        let resistive_power_scale_ex = eta_ex.div_exact(mu_ex.mul_exact(v3_ex));
        let work_scale_per_dt_ex = one.div_exact(mu_v_ex).mul_scaled(ScaledVal::new(1.0, -1));

        let mean_hall = mean_scalar(induction.hall_coefficient())?;
        let mut hasher = Sha256::new();
        hasher.update(b"mhd::hall_ct::coupled::v1");
        hasher.update(&induction.fingerprint());
        for g in self.guide {
            hasher.update_f64(g);
        }
        hasher.update_f64(self.density);
        hasher.update_f64(self.permeability);
        hasher.update_f64(self.kinematic_viscosity);
        let fingerprint = hasher.finalize();

        Ok(Arc::new(CoupledHallModel {
            induction,
            tangent,
            density: self.density,
            permeability: self.permeability,
            kinematic_viscosity: self.kinematic_viscosity,
            mean_hall,
            guide_flux,
            alfven_velocity,
            velocity_energy_scale_ex: a_u_ex,
            flux_energy_scale_ex: a_b_ex,
            inv_sqrt_mu_rho_ex,
            motion_left_ex,
            motion_right_ex,
            h2_ex,
            area_ex,
            area2_ex,
            v_ex,
            v2_ex,
            rho_v_ex,
            mu_v_ex,
            viscous_power_scale_ex,
            resistive_power_scale_ex,
            work_scale_per_dt_ex,
            fingerprint,
        }))
    }
}

/// Validated, immutable coupled fixed-guide Hall-Alfven model.
#[derive(Debug)]
pub struct CoupledHallModel {
    induction: Arc<HallCtModel>,
    tangent: FixedGuideTangent,
    density: f64,
    permeability: f64,
    kinematic_viscosity: f64,
    mean_hall: f64,
    guide_flux: [f64; 3],
    alfven_velocity: [f64; 3],
    velocity_energy_scale_ex: ScaledPairErr,
    flux_energy_scale_ex: ScaledPairErr,
    inv_sqrt_mu_rho_ex: ScaledPairErr,
    motion_left_ex: [ScaledPairErr; 3],
    motion_right_ex: [ScaledPairErr; 3],
    h2_ex: [ScaledPairErr; 3],
    area_ex: [ScaledPairErr; 3],
    area2_ex: [ScaledPairErr; 3],
    v_ex: ScaledPairErr,
    v2_ex: ScaledPairErr,
    rho_v_ex: ScaledPairErr,
    mu_v_ex: ScaledPairErr,
    viscous_power_scale_ex: ScaledPairErr,
    resistive_power_scale_ex: ScaledPairErr,
    work_scale_per_dt_ex: ScaledPairErr,
    fingerprint: [u8; 32],
}

impl CoupledHallModel {
    /// Underlying constrained-transport Hall and resistive induction model.
    pub fn induction(&self) -> &Arc<HallCtModel> {
        &self.induction
    }

    /// Validated fixed-guide fluid-magnetic tangent operator.
    pub const fn tangent(&self) -> &FixedGuideTangent {
        &self.tangent
    }

    /// Periodic site extents `[nx, ny, nz]`.
    pub const fn extents(&self) -> [usize; 3] {
        self.tangent.extents()
    }

    /// Total site count `nx * ny * nz`.
    pub const fn site_count(&self) -> usize {
        self.tangent.site_count()
    }

    /// Cell lengths `[hx, hy, hz]` in m.
    pub const fn spacing(&self) -> [f64; 3] {
        self.tangent.spacing()
    }

    /// Cell volume `hx * hy * hz` in m^3.
    pub const fn cell_volume(&self) -> f64 {
        self.tangent.cell_volume()
    }

    /// Uniform guide magnetic flux density `[gx, gy, gz]` in T.
    pub const fn guide(&self) -> [f64; 3] {
        self.tangent.guide()
    }

    /// Uniform face magnetic flux `[gx * hy * hz, gy * hz * hx, gz * hx * hy]` in Wb
    /// corresponding to [`Self::guide`].
    pub const fn guide_flux(&self) -> [f64; 3] {
        self.guide_flux
    }

    /// Fluid mass density `rho` in kg/m^3.
    pub const fn density(&self) -> f64 {
        self.density
    }

    /// Magnetic permeability `mu` in H/m.
    pub const fn permeability(&self) -> f64 {
        self.permeability
    }

    /// Kinematic viscosity `nu` in m^2/s.
    pub const fn kinematic_viscosity(&self) -> f64 {
        self.kinematic_viscosity
    }

    /// Resistivity / magnetic diffusivity `eta` in m^2/s.
    pub fn resistivity(&self) -> f64 {
        self.induction.resistivity()
    }

    /// Componentwise Alfven velocity `guide / sqrt(mu * rho)` in m/s.
    pub const fn alfven_velocity(&self) -> [f64; 3] {
        self.alfven_velocity
    }

    /// Deterministic SHA-256 fingerprint of geometry, guide, and material parameters.
    pub const fn fingerprint(&self) -> [u8; 32] {
        self.fingerprint
    }

    pub(super) const fn velocity_energy_scale_ex(&self) -> ScaledPairErr {
        self.velocity_energy_scale_ex
    }

    pub(super) const fn flux_energy_scale_ex(&self) -> ScaledPairErr {
        self.flux_energy_scale_ex
    }

    pub(super) const fn inv_sqrt_mu_rho_ex(&self) -> ScaledPairErr {
        self.inv_sqrt_mu_rho_ex
    }

    pub(super) const fn motion_left_ex(&self) -> [ScaledPairErr; 3] {
        self.motion_left_ex
    }

    pub(super) const fn motion_right_ex(&self) -> [ScaledPairErr; 3] {
        self.motion_right_ex
    }

    pub(super) const fn h2_ex(&self) -> [ScaledPairErr; 3] {
        self.h2_ex
    }

    pub(super) const fn area_ex(&self) -> [ScaledPairErr; 3] {
        self.area_ex
    }

    pub(super) const fn area2_ex(&self) -> [ScaledPairErr; 3] {
        self.area2_ex
    }

    pub(super) const fn v_ex(&self) -> ScaledPairErr {
        self.v_ex
    }

    pub(super) const fn v2_ex(&self) -> ScaledPairErr {
        self.v2_ex
    }

    pub(super) const fn rho_v_ex(&self) -> ScaledPairErr {
        self.rho_v_ex
    }

    pub(super) const fn mu_v_ex(&self) -> ScaledPairErr {
        self.mu_v_ex
    }
}

/// Acceptance tolerances and iteration limits for coupled implicit midpoint steps.
#[derive(Clone, Copy, Debug, PartialEq)]
#[non_exhaustive]
pub struct CoupledHallLimits {
    /// Maximum preconditioned midpoint updates per step.
    pub max_iterations: NonZeroU32,
    /// Maximum allowed outward-bounded face velocity residual in m/s.
    pub velocity_residual: f64,
    /// Maximum allowed outward-bounded face magnetic flux residual in Wb.
    pub magnetic_residual: f64,
    /// Maximum allowed outward-bounded discrete `|div(A u)|` in m^3/s.
    pub velocity_divergence: f64,
    /// Maximum allowed outward-bounded discrete `|div(b)|` in Wb.
    pub magnetic_divergence: f64,
    /// Maximum allowed outward-bounded total energy balance and work-pairing defect in J.
    pub energy_balance: f64,
    /// Damping factor in `(0.0, 1.0]` applied to preconditioned updates (`1.0` for full step).
    pub relaxation: f64,
}

impl CoupledHallLimits {
    /// Start with zero tolerances and full relaxation. Set the named tolerances
    /// in their respective physical units before stepping inexact data.
    pub const fn new(max_iterations: NonZeroU32) -> Self {
        Self {
            max_iterations,
            velocity_residual: 0.0,
            magnetic_residual: 0.0,
            velocity_divergence: 0.0,
            magnetic_divergence: 0.0,
            energy_balance: 0.0,
            relaxation: 1.0,
        }
    }

    fn validate(&self) -> Result<(), CoupledHallError> {
        let nonneg = [
            self.velocity_residual,
            self.magnetic_residual,
            self.velocity_divergence,
            self.magnetic_divergence,
            self.energy_balance,
        ]
        .into_iter()
        .all(|v| v.is_finite() && v >= 0.0);
        let relax_ok =
            self.relaxation.is_finite() && self.relaxation > 0.0 && self.relaxation <= 1.0;
        if nonneg && relax_ok {
            Ok(())
        } else {
            Err(CoupledHallError::InvalidLimits)
        }
    }
}

/// Measured kinetic, magnetic, dissipation, and work-pairing energy ledger for one step (in J).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoupledEnergyLedger {
    kinetic_before: f64,
    kinetic_after: f64,
    magnetic_before: f64,
    magnetic_after: f64,
    viscous_dissipation: f64,
    resistive_dissipation: f64,
    lorentz_work: f64,
    ideal_magnetic_work: f64,
    work_pairing_defect: f64,
    total_energy_defect: f64,
}

impl CoupledEnergyLedger {
    /// Kinetic energy `(rho V / 2) ||u_0||^2` before the step, in J.
    pub const fn kinetic_before(&self) -> f64 {
        self.kinetic_before
    }

    /// Kinetic energy `(rho V / 2) ||u_1||^2` after the step, in J.
    pub const fn kinetic_after(&self) -> f64 {
        self.kinetic_after
    }

    /// Magnetic energy `(1 / (2 mu V)) <b_0, b_0>_H` before the step, in J.
    pub const fn magnetic_before(&self) -> f64 {
        self.magnetic_before
    }

    /// Magnetic energy `(1 / (2 mu V)) <b_1, b_1>_H` after the step, in J.
    pub const fn magnetic_after(&self) -> f64 {
        self.magnetic_after
    }

    /// Viscous dissipation `dt * (rho nu / V) * viscous_loss(m_u) >= 0`, in J.
    pub const fn viscous_dissipation(&self) -> f64 {
        self.viscous_dissipation
    }

    /// Resistive dissipation `(dt / mu) * ohmic_power(m_b) >= 0`, in J.
    pub const fn resistive_dissipation(&self) -> f64 {
        self.resistive_dissipation
    }

    /// Midpoint Lorentz work on the fluid `(dt / (2 mu V)) * <m_u, L(q_m)>`, in J.
    pub const fn lorentz_work(&self) -> f64 {
        self.lorentz_work
    }

    /// Midpoint ideal motional work on the magnetic field `(dt / (2 mu V)) * <m_b, C m(m_u)>_H`, in J.
    pub const fn ideal_magnetic_work(&self) -> f64 {
        self.ideal_magnetic_work
    }

    /// Outward upper bound on `|lorentz_work + ideal_magnetic_work|`, in J.
    pub const fn work_pairing_defect(&self) -> f64 {
        self.work_pairing_defect
    }

    /// Outward upper bound on the unrounded physical energy balance
    /// `|delta_E_kin + delta_E_mag + viscous + resistive|`, in J (computed from exact
    /// difference-of-squares deltas; independently rounded endpoint energies and dissipations
    /// can reconstruct a larger difference).
    pub const fn total_energy_defect(&self) -> f64 {
        self.total_energy_defect
    }
}

/// Receipt emitted for an accepted coupled fixed-guide Hall-Alfven step.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoupledStepReceipt {
    source_time: f64,
    endpoint_time: f64,
    duration: f64,
    step: u64,
    iterations: u32,
    max_velocity_residual: f64,
    max_magnetic_residual: f64,
    max_velocity_divergence: f64,
    max_magnetic_divergence: f64,
    energy: CoupledEnergyLedger,
}

impl CoupledStepReceipt {
    /// Simulation time before the step, in s.
    pub const fn source_time(&self) -> f64 {
        self.source_time
    }

    /// Simulation time after the step, in s.
    pub const fn endpoint_time(&self) -> f64 {
        self.endpoint_time
    }

    /// Step duration `dt`, in s.
    pub const fn duration(&self) -> f64 {
        self.duration
    }

    /// Monotonic step counter after committing.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Preconditioned midpoint updates performed (0 if initial state already satisfied limits).
    pub const fn iterations(&self) -> u32 {
        self.iterations
    }

    /// Outward upper bound on maximum physical-space velocity residual in m/s.
    pub const fn max_velocity_residual(&self) -> f64 {
        self.max_velocity_residual
    }

    /// Outward upper bound on maximum physical-space magnetic flux residual in Wb.
    pub const fn max_magnetic_residual(&self) -> f64 {
        self.max_magnetic_residual
    }

    /// Outward upper bound on discrete velocity divergence `|div(A u_1)|` in m^3/s.
    pub const fn max_velocity_divergence(&self) -> f64 {
        self.max_velocity_divergence
    }

    /// Outward upper bound on discrete magnetic divergence `|div(b_1)|` in Wb.
    pub const fn max_magnetic_divergence(&self) -> f64 {
        self.max_magnetic_divergence
    }

    /// Step energy and work-pairing ledger.
    pub const fn energy(&self) -> &CoupledEnergyLedger {
        &self.energy
    }
}

/// Reusable scratch buffers and spectral solver for zero-steady-state-allocation coupled steps.
#[derive(Clone, Debug)]
pub struct CoupledHallWorkspace {
    fingerprint: [u8; 32],
    sites: usize,
    spectral: CoupledSpectral,
    next_u: Vec<[f64; 3]>,
    next_b: Vec<[f64; 3]>,
    next_p: Vec<f64>,
    mid_u_scaled: Vec<[ScaledPairErr; 3]>,
    mid_b_scaled: Vec<[ScaledPairErr; 3]>,
    motional_2m_scaled: Vec<[ScaledPairErr; 3]>,
    ideal_cm_scaled: Vec<[ScaledPairErr; 3]>,
    lorentz_2l_scaled: Vec<[ScaledPairErr; 3]>,
    viscous_f_scaled: Vec<[ScaledPairErr; 3]>,
    mid_u_div_scaled: Vec<ScaledPairErr>,
    pressure_f_scaled: Vec<[ScaledPairErr; 3]>,
    res_u: Vec<[f64; 3]>,
    res_b: Vec<[f64; 3]>,
    du: Vec<[f64; 3]>,
    db: Vec<[f64; 3]>,
    current_scaled: Vec<[ScaledPairErr; 3]>,
    face_gather: Vec<[ScaledPairErr; 3]>,
    pairing: Vec<[ScaledPairErr; 3]>,
    cell_emf: Vec<[ScaledPairErr; 3]>,
    edge_emf: Vec<[ScaledPairErr; 3]>,
    hall_curl: Vec<[ScaledPairErr; 3]>,
    res_curl_dt: Vec<[ScaledPairErr; 3]>,
}

impl CoupledHallWorkspace {
    /// Allocate all stepping scratch buffers and FFT tables for `model`.
    ///
    /// Steady-state `advance` steps perform zero heap allocations. Standalone mixed-scale
    /// [`Self::project_velocity_in_place`] calls may grow auxiliary multi-scale expansion
    /// buffers on demand via fallible reservation.
    pub fn for_model(model: &CoupledHallModel) -> Result<Self, CoupledHallError> {
        let sites = model.site_count();
        let vec3 = || try_vec_filled(sites, [0.0; 3]);
        let scaled3 = || try_vec_filled(sites, [ScaledPairErr::ZERO; 3]);
        let scalar = || try_vec_filled(sites, 0.0);
        Ok(Self {
            fingerprint: model.fingerprint(),
            sites,
            spectral: CoupledSpectral::new(model.extents(), sites)?,
            next_u: vec3()?,
            next_b: vec3()?,
            next_p: scalar()?,
            mid_u_scaled: scaled3()?,
            mid_b_scaled: scaled3()?,
            motional_2m_scaled: scaled3()?,
            ideal_cm_scaled: scaled3()?,
            lorentz_2l_scaled: scaled3()?,
            viscous_f_scaled: scaled3()?,
            mid_u_div_scaled: try_vec_filled(sites, ScaledPairErr::ZERO)?,
            pressure_f_scaled: scaled3()?,
            res_u: vec3()?,
            res_b: vec3()?,
            du: vec3()?,
            db: vec3()?,
            current_scaled: scaled3()?,
            face_gather: scaled3()?,
            pairing: scaled3()?,
            cell_emf: scaled3()?,
            edge_emf: scaled3()?,
            hall_curl: scaled3()?,
            res_curl_dt: scaled3()?,
        })
    }

    /// Project a face velocity field onto the discrete `div(A u) = 0` subspace in place,
    /// returning the outward upper bound on `|div(A u)|` in m^3/s.
    ///
    /// Staged in workspace scratch: if budget, cancellation, or arithmetic fails, `velocity`
    /// is left unchanged.
    pub fn project_velocity_in_place(
        &mut self,
        model: &CoupledHallModel,
        velocity: &mut [[f64; 3]],
        budget: &mut HallCtBudget,
    ) -> Result<f64, CoupledHallError> {
        self.check_model(model)?;
        if velocity.len() != self.sites {
            return Err(CoupledHallError::FieldShape {
                expected: self.sites,
                actual: velocity.len(),
            });
        }
        let sites_u64 = self.sites as u64;
        budget.charge(2 * sites_u64)?;
        check_finite_vec3(velocity, HallCtStage::Input)?;
        if velocity_divergence_is_zero(model, velocity) {
            budget.check_cancellation()?;
            return Ok(0.0);
        }
        budget.charge(sites_u64)?;
        self.next_u.copy_from_slice(velocity);
        self.spectral
            .project_velocity_in_place(model, &mut self.next_u, budget)?;
        budget.charge(2 * sites_u64)?;
        let div = max_velocity_divergence_up(model, &self.next_u)?;
        budget.check_cancellation()?;
        velocity.copy_from_slice(&self.next_u);
        Ok(div)
    }

    fn check_model(&self, model: &CoupledHallModel) -> Result<(), CoupledHallError> {
        if self.fingerprint != model.fingerprint() || self.sites != model.site_count() {
            return Err(CoupledHallError::WorkspaceMismatch);
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn scratch_layout(&self) -> (usize, usize, usize, usize) {
        (
            self.next_u.as_ptr() as usize,
            self.next_u.capacity(),
            self.res_b.as_ptr() as usize,
            self.res_b.capacity(),
        )
    }
}

/// Owned `'static` state for coupled fixed-guide incompressible Hall-Alfven evolution.
#[derive(Clone, Debug)]
pub struct CoupledHallState {
    model: Arc<CoupledHallModel>,
    velocity: Vec<[f64; 3]>,
    flux: Vec<[f64; 3]>,
    pressure: Vec<f64>,
    time: f64,
    step: u64,
    velocity_divergence: f64,
    magnetic_divergence: f64,
}

pub(crate) struct CoupledContinuation {
    pub(crate) step: u64,
    pub(crate) pressure: Vec<f64>,
}

impl CoupledHallState {
    /// Admit a validated initial `(velocity, flux)` state at `time` (in s).
    pub fn new(
        model: Arc<CoupledHallModel>,
        velocity: Vec<[f64; 3]>,
        flux: Vec<[f64; 3]>,
        time: f64,
        velocity_divergence_limit: f64,
        magnetic_divergence_limit: f64,
    ) -> Result<Self, CoupledHallError> {
        Self::admit_at(
            model,
            velocity,
            flux,
            time,
            velocity_divergence_limit,
            magnetic_divergence_limit,
            None,
        )
    }

    pub(crate) fn admit_at(
        model: Arc<CoupledHallModel>,
        velocity: Vec<[f64; 3]>,
        flux: Vec<[f64; 3]>,
        time: f64,
        velocity_divergence_limit: f64,
        magnetic_divergence_limit: f64,
        continuation: Option<CoupledContinuation>,
    ) -> Result<Self, CoupledHallError> {
        if !time.is_finite() {
            return Err(CoupledHallError::InvalidTime);
        }
        if !(velocity_divergence_limit.is_finite()
            && velocity_divergence_limit >= 0.0
            && magnetic_divergence_limit.is_finite()
            && magnetic_divergence_limit >= 0.0)
        {
            return Err(CoupledHallError::InvalidLimits);
        }
        let sites = model.site_count();
        if velocity.len() != sites {
            return Err(CoupledHallError::FieldShape {
                expected: sites,
                actual: velocity.len(),
            });
        }
        if flux.len() != sites {
            return Err(CoupledHallError::FieldShape {
                expected: sites,
                actual: flux.len(),
            });
        }
        check_finite_vec3(&velocity, HallCtStage::Input)?;
        check_finite_vec3(&flux, HallCtStage::Input)?;

        let velocity_divergence = max_velocity_divergence_up(&model, &velocity)?;
        let magnetic_divergence = max_divergence(model.induction(), &flux)?;
        if velocity_divergence > velocity_divergence_limit
            || magnetic_divergence > magnetic_divergence_limit
        {
            return Err(CoupledHallError::DivergenceExceeded {
                velocity: velocity_divergence,
                magnetic: magnetic_divergence,
                velocity_limit: velocity_divergence_limit,
                magnetic_limit: magnetic_divergence_limit,
            });
        }
        let (step, pressure) = match continuation {
            None => (0, try_vec_filled(sites, 0.0)?),
            Some(CoupledContinuation { step, pressure }) => {
                if pressure.len() != sites {
                    return Err(CoupledHallError::FieldShape {
                        expected: sites,
                        actual: pressure.len(),
                    });
                }
                for &p in &pressure {
                    check_finite(p, HallCtStage::Input)?;
                }
                (step, pressure)
            }
        };
        Ok(Self {
            model,
            velocity,
            flux,
            pressure,
            time,
            step,
            velocity_divergence,
            magnetic_divergence,
        })
    }

    /// Shared immutable coupled model.
    pub fn model(&self) -> &Arc<CoupledHallModel> {
        &self.model
    }

    /// Lower-face velocities in m/s (x-fastest).
    pub fn velocity(&self) -> &[[f64; 3]] {
        &self.velocity
    }

    /// Lower-face magnetic fluxes in Wb (x-fastest).
    pub fn flux(&self) -> &[[f64; 3]] {
        &self.flux
    }

    /// Cell-centered pressure from the latest accepted step, in Pa (x-fastest).
    ///
    /// The zero-mean gauge is enforced in extended precision before per-cell `binary64` rounding,
    /// so the published array may retain a rounding-scale mean on mixed-scale equilibria.
    pub fn pressure(&self) -> &[f64] {
        &self.pressure
    }

    /// Current simulation time in s.
    pub const fn time(&self) -> f64 {
        self.time
    }

    /// Accepted step count.
    pub const fn step(&self) -> u64 {
        self.step
    }

    /// Latest verified outward upper bound on `|div(A u)|` in m^3/s.
    pub const fn velocity_divergence(&self) -> f64 {
        self.velocity_divergence
    }

    /// Latest verified outward upper bound on `|div(b)|` in Wb.
    pub const fn magnetic_divergence(&self) -> f64 {
        self.magnetic_divergence
    }

    /// Current discrete kinetic energy `(rho V / 2) ||u||^2` in J.
    pub fn kinetic_energy(&self) -> Result<f64, CoupledHallError> {
        Ok(kinetic_energy_scaled(&self.model, &self.velocity)?)
    }

    /// Current discrete magnetic energy `(1 / (2 mu V)) <b, b>_H` in J.
    pub fn magnetic_energy(&self) -> Result<f64, CoupledHallError> {
        Ok(magnetic_energy_scaled(&self.model, &self.flux)?)
    }

    /// Advance by `timestep` (in s) using the preconditioned implicit midpoint scheme.
    ///
    /// Fail-closed: if convergence, divergence, work pairing, energy balance, budget, or
    /// cancellation fails, `self` is left completely unchanged.
    pub fn advance(
        &mut self,
        timestep: f64,
        limits: CoupledHallLimits,
        workspace: &mut CoupledHallWorkspace,
        budget: &mut HallCtBudget,
    ) -> Result<CoupledStepReceipt, CoupledHallError> {
        self.advance_inner(timestep, limits, workspace, budget, || {})
    }

    fn advance_inner(
        &mut self,
        timestep: f64,
        limits: CoupledHallLimits,
        workspace: &mut CoupledHallWorkspace,
        budget: &mut HallCtBudget,
        before_commit_check: impl FnOnce(),
    ) -> Result<CoupledStepReceipt, CoupledHallError> {
        if !(timestep.is_finite() && timestep > 0.0) {
            return Err(CoupledHallError::InvalidTimestep);
        }
        limits.validate()?;
        workspace.check_model(&self.model)?;
        let endpoint_time = self.time + timestep;
        if !(endpoint_time.is_finite() && endpoint_time > self.time) {
            return Err(CoupledHallError::InvalidTimestep);
        }
        let next_step = self
            .step
            .checked_add(1)
            .ok_or(CoupledHallError::InvalidTimestep)?;

        let sites_u64 = self.model.site_count() as u64;
        let model = &self.model;
        // Bill initial candidate copies before touching grid data.
        budget.charge(2 * sites_u64)?;

        workspace.next_u.copy_from_slice(&self.velocity);
        workspace.next_b.copy_from_slice(&self.flux);

        let dt_ex = ScaledPairErr::from_f64(timestep);
        let dt_over_v2 = dt_ex.div_exact(model.v2_ex);

        let (mut max_ru, mut max_rb, mut mean_du, mut mean_db) = eval_coupled_residuals(
            model,
            &self.velocity,
            &self.flux,
            timestep,
            dt_ex,
            dt_over_v2,
            workspace,
            budget,
        )?;
        let mut iterations = 0u32;
        let mut hall_guide: Option<[ScaledPairErr; 3]> = None;
        let mut last_gate_err: Option<CoupledHallError> = None;

        let (vel_div, mag_div, energy) = loop {
            let residuals_ok =
                max_ru <= limits.velocity_residual && max_rb <= limits.magnetic_residual;
            if residuals_ok {
                budget.charge(2 * sites_u64)?;
                let vel_div = max_velocity_divergence_up(model, &workspace.next_u)?;
                let mag_div = max_divergence(model.induction(), &workspace.next_b)?;
                let div_err = if vel_div > limits.velocity_divergence
                    || mag_div > limits.magnetic_divergence
                {
                    Some(CoupledHallError::DivergenceExceeded {
                        velocity: vel_div,
                        magnetic: mag_div,
                        velocity_limit: limits.velocity_divergence,
                        magnetic_limit: limits.magnetic_divergence,
                    })
                } else {
                    None
                };
                let gate_outcome = if let Some(err) = div_err {
                    Err(err)
                } else {
                    match compute_energy_ledger(
                        model,
                        &self.velocity,
                        &self.flux,
                        dt_ex,
                        workspace,
                        budget,
                    ) {
                        Ok(e) if e.work_pairing_defect > limits.energy_balance => {
                            Err(CoupledHallError::WorkPairingExceeded {
                                defect: e.work_pairing_defect,
                                limit: limits.energy_balance,
                            })
                        }
                        Ok(e) if e.total_energy_defect > limits.energy_balance => {
                            Err(CoupledHallError::EnergyBalanceExceeded {
                                defect: e.total_energy_defect,
                                limit: limits.energy_balance,
                            })
                        }
                        Ok(e) => Ok(e),
                        // Budget exhaustion and cancellation always abort immediately; an
                        // unrepresentable provisional energy/dissipation on a non-converged
                        // candidate acts as a failed gate while iterations can still improve it.
                        Err(
                            err @ CoupledHallError::Induction(HallCtError::NonFinite(
                                HallCtStage::Energy,
                            )),
                        ) => Err(err),
                        Err(err) => return Err(err),
                    }
                };
                match gate_outcome {
                    Ok(energy) => break (vel_div, mag_div, energy),
                    Err(err)
                        if iterations >= limits.max_iterations.get()
                            || (max_ru == 0.0 && max_rb == 0.0) =>
                    {
                        return Err(err);
                    }
                    Err(err) => {
                        last_gate_err = Some(err);
                    }
                }
            } else if iterations >= limits.max_iterations.get() {
                return Err(CoupledHallError::ConvergenceFailed {
                    iterations,
                    velocity_residual: max_ru,
                    magnetic_residual: max_rb,
                });
            }

            iterations += 1;
            let hg = match hall_guide {
                Some(hg) => hg,
                None => {
                    let mut computed = [ScaledPairErr::ZERO; 3];
                    if model.mean_hall != 0.0 {
                        budget.charge(sites_u64)?;
                        let mean_flux = exact_guide_flux(&self.flux)?;
                        let mean_hall_ex = ScaledPairErr::from_f64(model.mean_hall);
                        for (slot, (&mf, &area_ex)) in computed
                            .iter_mut()
                            .zip(mean_flux.iter().zip(model.area_ex.iter()))
                        {
                            *slot = mean_hall_ex
                                .mul_exact(ScaledPairErr::from_f64(mf))
                                .div_exact(area_ex);
                        }
                    }
                    hall_guide = Some(computed);
                    computed
                }
            };
            workspace.spectral.apply_preconditioner(
                model,
                timestep,
                hg,
                &workspace.res_u,
                &workspace.res_b,
                mean_du,
                mean_db,
                &mut workspace.du,
                &mut workspace.db,
                budget,
            )?;
            budget.charge(2 * sites_u64)?;
            let relax = limits.relaxation;
            let mut changed = false;
            for ((u_row, du_row), (b_row, db_row)) in workspace
                .next_u
                .iter_mut()
                .zip(workspace.du.iter())
                .zip(workspace.next_b.iter_mut().zip(workspace.db.iter()))
            {
                for a in 0..3 {
                    let next_u = check_finite(u_row[a] - relax * du_row[a], HallCtStage::Solver)?;
                    let next_b = check_finite(b_row[a] - relax * db_row[a], HallCtStage::Solver)?;
                    if next_u.to_bits() != u_row[a].to_bits()
                        || next_b.to_bits() != b_row[a].to_bits()
                    {
                        changed = true;
                    }
                    u_row[a] = next_u;
                    b_row[a] = next_b;
                }
            }
            if !changed {
                return Err(
                    last_gate_err.unwrap_or(CoupledHallError::ConvergenceFailed {
                        iterations,
                        velocity_residual: max_ru,
                        magnetic_residual: max_rb,
                    }),
                );
            }
            last_gate_err = None;
            (max_ru, max_rb, mean_du, mean_db) = eval_coupled_residuals(
                model,
                &self.velocity,
                &self.flux,
                timestep,
                dt_ex,
                dt_over_v2,
                workspace,
                budget,
            )?;
        };

        // Poll cancellation immediately before O(1) buffer-swap state installation.
        before_commit_check();
        budget.check_cancellation()?;

        let source_time = self.time;
        std::mem::swap(&mut self.velocity, &mut workspace.next_u);
        std::mem::swap(&mut self.flux, &mut workspace.next_b);
        std::mem::swap(&mut self.pressure, &mut workspace.next_p);
        self.time = endpoint_time;
        self.step = next_step;
        self.velocity_divergence = vel_div;
        self.magnetic_divergence = mag_div;

        Ok(CoupledStepReceipt {
            source_time,
            endpoint_time,
            duration: timestep,
            step: next_step,
            iterations,
            max_velocity_residual: max_ru,
            max_magnetic_residual: max_rb,
            max_velocity_divergence: vel_div,
            max_magnetic_divergence: mag_div,
            energy,
        })
    }
}

/// Evaluate physical-space implicit midpoint residuals `(res_u, res_b)` and exact cell pressure,
/// retaining `ScaledPairErr` enclosures across every stencil and billing every operator group.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn eval_coupled_residuals(
    model: &CoupledHallModel,
    u0: &[[f64; 3]],
    b0: &[[f64; 3]],
    dt: f64,
    dt_ex: ScaledPairErr,
    dt_over_v2: ScaledPairErr,
    ws: &mut CoupledHallWorkspace,
    budget: &mut HallCtBudget,
) -> Result<(f64, f64, [ScaledPairErr; 3], [ScaledPairErr; 3]), CoupledHallError> {
    let sites = model.site_count() as u64;
    let induction = model.induction();
    let has_res = induction.resistivity() != 0.0;
    let has_hall = induction.hall_coeff_sup() != 0.0;

    // 1. Midpoints + exact zero-mode means of `(next_u - u0)` and `(next_b - b0)` (2 passes).
    budget.charge(2 * sites)?;
    let mut du_all_zero = true;
    let mut du_sums: [StackExactSum; 3] = array::from_fn(|_| StackExactSum::new());
    let mut db_sums: [StackExactSum; 3] = array::from_fn(|_| StackExactSum::new());
    for (((u0_row, u1_row), mus_row), ((b0_row, b1_row), mbs_row)) in u0
        .iter()
        .zip(ws.next_u.iter())
        .zip(ws.mid_u_scaled.iter_mut())
        .zip(
            b0.iter()
                .zip(ws.next_b.iter())
                .zip(ws.mid_b_scaled.iter_mut()),
        )
    {
        if u0_row != u1_row {
            du_all_zero = false;
        }
        for a in 0..3 {
            du_sums[a].add(u1_row[a]);
            du_sums[a].add(-u0_row[a]);
            db_sums[a].add(b1_row[a]);
            db_sums[a].add(-b0_row[a]);
            mus_row[a] = ScaledPairErr::from_pair(exact_sum_pair(u0_row[a], u1_row[a]))
                .mul_scaled(ScaledVal::new(1.0, -1));
            mbs_row[a] = ScaledPairErr::from_pair(exact_sum_pair(b0_row[a], b1_row[a]))
                .mul_scaled(ScaledVal::new(1.0, -1));
        }
    }
    let sites_ex = ScaledPairErr::from_f64(sites as f64);
    let mean_du: [ScaledPairErr; 3] = array::from_fn(|a| {
        let (terms, n) = du_sums[a].exact_terms();
        ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO).div_exact(sites_ex)
    });
    let mean_db: [ScaledPairErr; 3] = array::from_fn(|a| {
        let (terms, n) = db_sums[a].exact_terms();
        ScaledPairErr::sum_exact_vals(&terms[..n], ScaledVal::ZERO).div_exact(sites_ex)
    });

    // 2. Optional resistive curl (1 pass when eta > 0) + Hall EMF/curl (6 passes) or current (1).
    let induct_passes = u64::from(has_res) + if has_hall { 6 } else { 1 };
    budget.charge(sites * induct_passes)?;
    if has_res {
        evaluate_resistive_curl_dt(induction, &ws.mid_b_scaled, dt, &mut ws.res_curl_dt);
    }
    if has_hall {
        let mut emf_scratch = EmfScratch {
            current: &mut ws.current_scaled,
            face_gather: &mut ws.face_gather,
            pairing: &mut ws.pairing,
            cell_emf: &mut ws.cell_emf,
            edge_emf: &mut ws.edge_emf,
        };
        evaluate_hall_emf_num(induction, &ws.mid_b_scaled, &mut emf_scratch);
        forward_curl_exact(induction, &ws.edge_emf, &mut ws.hall_curl);
    } else {
        backward_curl_weighted_scaled(induction, &ws.mid_b_scaled, &mut ws.current_scaled);
    }

    // 3. Motional voltage + ideal Faraday curl + magnetic residual combine (3 passes).
    budget.charge(3 * sites)?;
    motional_voltage_doubled_scaled(model, &ws.mid_u_scaled, &mut ws.motional_2m_scaled);
    forward_curl_exact(induction, &ws.motional_2m_scaled, &mut ws.ideal_cm_scaled);

    let neg_half_dt = dt_ex.mul_scaled(ScaledVal::new(-1.0, -1));
    let mut max_rb_up = 0.0_f64;
    for (site, (&b0_row, (&b1_row, res_row))) in b0
        .iter()
        .zip(ws.next_b.iter().zip(ws.res_b.iter_mut()))
        .enumerate()
    {
        for (a, ((&b0_v, &b1_v), slot)) in b0_row
            .iter()
            .zip(b1_row.iter())
            .zip(res_row.iter_mut())
            .enumerate()
        {
            let db = ScaledPairErr::from_pair(exact_sum_pair(b1_v, -b0_v));
            let ideal_term = neg_half_dt.mul_exact(ws.ideal_cm_scaled[site][a]);
            let res_term = if has_res {
                ws.res_curl_dt[site][a]
            } else {
                ScaledPairErr::ZERO
            };
            let hall_term = if has_hall {
                ws.hall_curl[site][a].mul_exact(dt_over_v2)
            } else {
                ScaledPairErr::ZERO
            };
            let total = ScaledPairErr::sum_slice(&[db, res_term, hall_term, ideal_term]);
            *slot = total.to_f64_checked(HallCtStage::Operator)?;
            max_rb_up = max_rb_up.max(total.abs_up().to_abs_f64_up(HallCtStage::Operator)?);
        }
    }

    // 4. Lorentz load + viscous force (2 passes) + optional midpoint velocity divergence for
    //    commuting viscous pressure source (1 pass when nu > 0) + uncompressed spectral pressure
    //    solve (billed internally) + pressure force & 4-term exact residual combine (3 passes).
    budget.charge(2 * sites)?;
    lorentz_load_doubled_scaled(
        model,
        &ws.current_scaled,
        &ws.mid_b_scaled,
        &mut ws.lorentz_2l_scaled,
        budget,
    )?;
    viscous_force_scaled(model, &ws.mid_u_scaled, &mut ws.viscous_f_scaled);

    let area_ex = model.area_ex();
    let has_visc = model.kinematic_viscosity != 0.0;
    let mut has_mid_u_div = false;
    if has_visc {
        budget.charge(sites)?;
        for (site, slot) in ws.mid_u_div_scaled.iter_mut().enumerate() {
            let plus = induction.plus(site);
            let mut pairs = [(ScaledPairErr::ZERO, ScaledPairErr::ZERO); 3];
            for a in 0..3 {
                let p = plus[a];
                if p != site {
                    let diff = ScaledPairErr::sum_slice(&[
                        ws.mid_u_scaled[p][a],
                        ws.mid_u_scaled[site][a].neg(),
                    ]);
                    pairs[a] = (area_ex[a], diff);
                }
            }
            let d = ScaledPairErr::dot_exact(&pairs);
            if d.hi.m != 0.0 {
                has_mid_u_div = true;
            }
            *slot = d;
        }
    }

    // Clear the common physical denominator `2 * mu * V^3 * dt` across all pressure-source and
    // pressure-Laplacian terms before combining them so non-power-of-two `mu`, `rho`, `V`, or `dt`
    // never inject pre-cancellation division error that hides smaller pressure modes.
    let one = ScaledPairErr::from_f64(1.0);
    let rho_ex = ScaledPairErr::from_f64(model.density);
    let mu_ex = ScaledPairErr::from_f64(model.permeability);
    let nu_ex = ScaledPairErr::from_f64(model.kinematic_viscosity);
    let two_mu_ex = mu_ex.mul_scaled(ScaledVal::new(1.0, 1));
    let v3_ex = model.v2_ex.mul_exact(model.v_ex);
    let common_den_ex = two_mu_ex.mul_exact(v3_ex).mul_exact(dt_ex);
    let press_base_ex = one.div_exact(common_den_ex);
    let press_acc_scale = two_mu_ex.mul_exact(rho_ex).mul_exact(model.v2_ex);
    let press_lorentz_scale = dt_ex.neg();
    let press_viscous_scale = if has_visc && has_mid_u_div {
        two_mu_ex
            .mul_exact(rho_ex)
            .mul_exact(nu_ex)
            .mul_exact(dt_ex)
            .neg()
    } else {
        ScaledPairErr::ZERO
    };
    let press_term_scale = two_mu_ex.mul_exact(model.v_ex).mul_exact(dt_ex).neg();
    let term_scales = [
        press_acc_scale,
        press_lorentz_scale,
        press_viscous_scale,
        ScaledPairErr::ZERO,
    ];
    let next_u = &ws.next_u;
    let lorentz_2l = &ws.lorentz_2l_scaled;
    let mid_u_div = &ws.mid_u_div_scaled;
    let mid_b_ref = &ws.mid_b_scaled;
    let visc_zero = press_viscous_scale.hi.m == 0.0;
    // Commutation on the periodic uniform grid: `div(A F_visc(m_u)) == div(A g_visc)` where
    // `g_visc[s, a] = A_a * (div(A m_u)[s] - div(A m_u)[s - e_a])`, so solenoidal `m_u` has
    // identically zero viscous pressure contribution without compressing `F_visc`.
    ws.spectral.solve_pressure(
        model,
        3,
        &term_scales,
        press_term_scale,
        press_base_ex,
        |k, site, a| match k {
            0 => ScaledPairErr::from_pair(exact_sum_pair(next_u[site][a], -u0[site][a])),
            1 => lorentz_2l[site][a],
            _ => {
                let m = induction.minus(site)[a];
                if m == site {
                    ScaledPairErr::ZERO
                } else {
                    area_ex[a].mul_exact(ScaledPairErr::sum_slice(&[
                        mid_u_div[site],
                        mid_u_div[m].neg(),
                    ]))
                }
            }
        },
        mid_b_ref,
        |b| {
            if !visc_zero {
                return Ok(false);
            }
            if !du_all_zero && !du_divergence_is_exact_zero(model, u0, next_u, b)? {
                return Ok(false);
            }
            lorentz_divergence_is_exact_zero(model, mid_b_ref, b)
        },
        &mut ws.next_p,
        budget,
    )?;

    let res_viscous_scale = if has_visc {
        two_mu_ex
            .mul_exact(rho_ex)
            .mul_exact(nu_ex)
            .mul_exact(dt_ex)
            .neg()
    } else {
        ScaledPairErr::ZERO
    };

    budget.charge(3 * sites)?;
    pressure_force_scaled(model, &ws.next_p, &mut ws.pressure_f_scaled);

    // Combine velocity residual terms with common denominator `2 * mu * rho * V^2` cleared so
    // non-power-of-two `mu`, `rho`, or `V` cannot inject division error before Lorentz-pressure
    // cancellation.
    let mut max_ru_up = 0.0_f64;
    for (site, (((u0_row, u1_row), pf_row), res_row)) in u0
        .iter()
        .zip(ws.next_u.iter())
        .zip(ws.pressure_f_scaled.iter())
        .zip(ws.res_u.iter_mut())
        .enumerate()
    {
        for a in 0..3 {
            let du = ScaledPairErr::from_pair(exact_sum_pair(u1_row[a], -u0_row[a]));
            let res_num = ScaledPairErr::dot_exact(&[
                (press_acc_scale, du),
                (press_lorentz_scale, ws.lorentz_2l_scaled[site][a]),
                (res_viscous_scale, ws.viscous_f_scaled[site][a]),
                (press_term_scale, pf_row[a]),
            ]);
            let res_ex = if res_num.hi.m == 0.0 && res_num.err.m == 0.0 {
                ScaledPairErr::ZERO
            } else {
                res_num.div_exact(press_acc_scale)
            };
            res_row[a] = res_ex.to_f64_checked(HallCtStage::Operator)?;
            max_ru_up = max_ru_up.max(res_ex.abs_up().to_abs_f64_up(HallCtStage::Operator)?);
        }
    }
    Ok((max_ru_up, max_rb_up, mean_du, mean_db))
}

impl arithmetic::Scalar for ScaledPairErr {
    fn plus(self, other: Self) -> Self {
        Self::sum_slice(&[self, other])
    }

    fn times(self, other: Self) -> Self {
        self.mul_exact(other)
    }

    fn sum4(a: Self, b: Self, c: Self, d: Self) -> Self {
        Self::sum_slice(&[a, b, c, d])
    }

    fn difference(a: Self, b: Self, c: Self, d: Self) -> Self {
        Self::bilinear_diff(a, b, c, d)
    }
}

fn compute_energy_ledger(
    model: &CoupledHallModel,
    u0: &[[f64; 3]],
    b0: &[[f64; 3]],
    dt_ex: ScaledPairErr,
    ws: &CoupledHallWorkspace,
    budget: &mut HallCtBudget,
) -> Result<CoupledEnergyLedger, CoupledHallError> {
    let sites = model.site_count() as u64;
    let diss_passes =
        u64::from(model.kinematic_viscosity != 0.0) + u64::from(model.resistivity() != 0.0);
    // 4 endpoint energies + dissipation passes + 2 work dots + 2 difference-of-squares deltas.
    budget.charge((8 + diss_passes) * sites)?;

    let kinetic_before = kinetic_energy_scaled(model, u0)?;
    let kinetic_after = kinetic_energy_scaled(model, &ws.next_u)?;
    let magnetic_before = magnetic_energy_scaled(model, b0)?;
    let magnetic_after = magnetic_energy_scaled(model, &ws.next_b)?;

    let viscous_diss_ex = exact_viscous_dissipation_ex(model, dt_ex, &ws.mid_u_scaled);
    let viscous_dissipation = checked_enclosure_f64(viscous_diss_ex, HallCtStage::Energy)?.max(0.0);

    let resistive_diss_ex = exact_resistive_dissipation_ex(model, dt_ex, &ws.current_scaled);
    let resistive_dissipation =
        checked_enclosure_f64(resistive_diss_ex, HallCtStage::Energy)?.max(0.0);

    let work_scale_ex = dt_ex.mul_exact(model.work_scale_per_dt_ex);
    let lorentz_work_ex =
        work_scale_ex.mul_exact(scaled_vector_dot(&ws.mid_u_scaled, &ws.lorentz_2l_scaled));
    let ideal_work_ex = work_scale_ex.mul_exact(scaled_hodge_dot(
        &model.h2_ex,
        &ws.mid_b_scaled,
        &ws.ideal_cm_scaled,
    ));
    let lorentz_work = checked_enclosure_f64(lorentz_work_ex, HallCtStage::Energy)?;
    let ideal_magnetic_work = checked_enclosure_f64(ideal_work_ex, HallCtStage::Energy)?;
    let unrounded_pairing = ScaledPairErr::sum_slice(&[lorentz_work_ex, ideal_work_ex])
        .abs_up()
        .to_abs_f64_up(HallCtStage::Energy)?;
    let published_pairing =
        ScaledPairErr::from_pair(exact_sum_pair(lorentz_work, ideal_magnetic_work))
            .abs_up()
            .to_abs_f64_up(HallCtStage::Energy)?;
    let work_pairing_defect = unrounded_pairing.max(published_pairing);

    let delta_e_kin_ex = exact_kinetic_delta_ex(model, u0, &ws.next_u);
    let delta_e_mag_ex = exact_magnetic_delta_ex(model, b0, &ws.next_b);
    let balance_ex = arithmetic::balance(
        delta_e_kin_ex,
        delta_e_mag_ex,
        viscous_diss_ex,
        resistive_diss_ex,
    );
    let total_energy_defect = balance_ex.abs_up().to_abs_f64_up(HallCtStage::Energy)?;

    Ok(CoupledEnergyLedger {
        kinetic_before,
        kinetic_after,
        magnetic_before,
        magnetic_after,
        viscous_dissipation,
        resistive_dissipation,
        lorentz_work,
        ideal_magnetic_work,
        work_pairing_defect,
        total_energy_defect,
    })
}

fn exact_kinetic_delta_ex(
    model: &CoupledHallModel,
    u0: &[[f64; 3]],
    u1: &[[f64; 3]],
) -> ScaledPairErr {
    let mut sum = ScaledPairErr::ZERO;
    for (r0, r1) in u0.iter().zip(u1.iter()) {
        for a in 0..3 {
            let diff = ScaledPairErr::from_pair(exact_sum_pair(r1[a], -r0[a]));
            let add = ScaledPairErr::from_pair(exact_sum_pair(r1[a], r0[a]));
            sum = ScaledPairErr::sum_slice(&[sum, diff.mul_exact(add)]);
        }
    }
    sum.mul_exact(model.rho_v_ex.mul_scaled(ScaledVal::new(1.0, -1)))
}

fn exact_magnetic_delta_ex(
    model: &CoupledHallModel,
    b0: &[[f64; 3]],
    b1: &[[f64; 3]],
) -> ScaledPairErr {
    let mut axis_sum = [ScaledPairErr::ZERO; 3];
    for (r0, r1) in b0.iter().zip(b1.iter()) {
        for a in 0..3 {
            let diff = ScaledPairErr::from_pair(exact_sum_pair(r1[a], -r0[a]));
            let add = ScaledPairErr::from_pair(exact_sum_pair(r1[a], r0[a]));
            axis_sum[a] = ScaledPairErr::sum_slice(&[axis_sum[a], diff.mul_exact(add)]);
        }
    }
    let num = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
        axis_sum[a].mul_exact(model.h2_ex[a])
    }));
    num.div_exact(model.mu_v_ex.mul_scaled(ScaledVal::new(1.0, 1)))
}

fn exact_viscous_dissipation_ex(
    model: &CoupledHallModel,
    dt_ex: ScaledPairErr,
    mid_u_scaled: &[[ScaledPairErr; 3]],
) -> ScaledPairErr {
    if model.kinematic_viscosity == 0.0 {
        return ScaledPairErr::ZERO;
    }
    let induction = model.induction();
    let mut axis_sum = [ScaledPairErr::ZERO; 3];
    for site in 0..model.site_count() {
        let plus = induction.plus(site);
        for (b, slot) in axis_sum.iter_mut().enumerate() {
            let p = plus[b];
            if p == site {
                continue;
            }
            for (&up, &uc) in mid_u_scaled[p].iter().zip(mid_u_scaled[site].iter()) {
                let diff = ScaledPairErr::sum_slice(&[up, uc.neg()]);
                *slot = ScaledPairErr::sum_slice(&[*slot, diff.mul_exact(diff)]);
            }
        }
    }
    let loss_ex = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|b| {
        axis_sum[b].mul_exact(model.area2_ex[b])
    }));
    dt_ex
        .mul_exact(model.viscous_power_scale_ex)
        .mul_exact(loss_ex)
}

fn exact_resistive_dissipation_ex(
    model: &CoupledHallModel,
    dt_ex: ScaledPairErr,
    current_scaled: &[[ScaledPairErr; 3]],
) -> ScaledPairErr {
    if model.resistivity() == 0.0 {
        return ScaledPairErr::ZERO;
    }
    let mut axis_sum = [ScaledPairErr::ZERO; 3];
    for row in current_scaled {
        for (slot, &q) in axis_sum.iter_mut().zip(row.iter()) {
            *slot = ScaledPairErr::sum_slice(&[*slot, q.mul_exact(q)]);
        }
    }
    let num = ScaledPairErr::sum_slice(&array::from_fn::<_, 3, _>(|a| {
        axis_sum[a].mul_exact(model.h2_ex[a])
    }));
    dt_ex
        .mul_exact(model.resistive_power_scale_ex)
        .mul_exact(num)
}

fn scaled_sqrt_pos(x: ScaledPairErr) -> Option<ScaledVal> {
    if !(x.hi.m.is_finite() && x.hi.m > 0.0) {
        return None;
    }
    let e = x.hi.e;
    let (half_e, m_hi) = if e & 1 == 0 {
        (e / 2, x.hi.m)
    } else {
        ((e - 1) / 2, 2.0 * x.hi.m)
    };
    let shift = x.lo.e - (2 * half_e);
    let m_lo = if x.lo.m != 0.0 && shift > -120 {
        x.lo.m * 2.0_f64.powi(shift)
    } else {
        0.0
    };
    let s = (m_hi + m_lo).sqrt();
    if s.is_finite() && s > 0.0 {
        Some(ScaledVal::normalize(s, half_e))
    } else {
        None
    }
}

fn scaled_inv_sqrt_pos(x: ScaledPairErr) -> Option<ScaledVal> {
    let s = scaled_sqrt_pos(x)?;
    let inv = 1.0 / s.m;
    if inv.is_finite() && inv > 0.0 {
        Some(ScaledVal::normalize(inv, -s.e))
    } else {
        None
    }
}

fn scaled_sqrt_pair_pos(x: ScaledPairErr) -> Option<ScaledPairErr> {
    let s0 = ScaledPairErr::from_scaled(scaled_sqrt_pos(x)?);
    let q = x.div_exact(s0);
    Some(ScaledPairErr::sum_slice(&[s0, q]).mul_scaled(ScaledVal::new(1.0, -1)))
}

fn exact_f64_int_exp(x: f64) -> (u64, i32) {
    let bits = x.abs().to_bits();
    let raw_exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1_u64 << 52) - 1);
    if raw_exp == 0 {
        (frac, -1074)
    } else {
        ((1_u64 << 52) | frac, raw_exp - 1023 - 52)
    }
}

fn mul_u128_wide(a: u128, b: u128) -> [u64; 4] {
    let a0 = a as u64 as u128;
    let a1 = (a >> 64) as u64 as u128;
    let b0 = b as u64 as u128;
    let b1 = (b >> 64) as u64 as u128;
    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;
    let l0 = p00 as u64;
    let mid = (p00 >> 64) + (p01 as u64 as u128) + (p10 as u64 as u128);
    let l1 = mid as u64;
    let hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (p11 as u64 as u128);
    let l2 = hi as u64;
    let l3 = ((hi >> 64) + (p11 >> 64)) as u64;
    [l0, l1, l2, l3]
}

fn bit_len_u256(x: [u64; 4]) -> u32 {
    for i in (0..4).rev() {
        if x[i] != 0 {
            return (i as u32) * 64 + (64 - x[i].leading_zeros());
        }
    }
    0
}

fn shl_u256(x: [u64; 4], shift: u32) -> [u64; 4] {
    debug_assert!(shift < 256);
    let word_shift = (shift / 64) as usize;
    let bit_shift = shift % 64;
    let mut out = [0u64; 4];
    for i in 0..4 {
        if i + word_shift < 4 {
            out[i + word_shift] |= x[i] << bit_shift;
        }
        if bit_shift != 0 && i + word_shift + 1 < 4 {
            out[i + word_shift + 1] |= x[i] >> (64 - bit_shift);
        }
    }
    out
}

/// Exact test for whether `|g| / sqrt(mu * rho)` overflows binary64 under round-to-nearest-even.
///
/// The exact binary64 overflow threshold is `T = (2^54 - 1) * 2^970` (midpoint between odd
/// `f64::MAX` and `2^1024`), so overflow occurs iff `g^2 >= mu * rho * T^2`.
fn alfven_component_overflows_f64(g: f64, mu: f64, rho: f64) -> bool {
    if g == 0.0 {
        return false;
    }
    let (mg, eg) = exact_f64_int_exp(g);
    let (mm, em) = exact_f64_int_exp(mu);
    let (mr, er) = exact_f64_int_exp(rho);
    let lhs_u128 = (mg as u128) * (mg as u128);
    let lhs = [lhs_u128 as u64, (lhs_u128 >> 64) as u64, 0, 0];
    let lhs_exp = 2 * eg;
    let mr_u128 = (mm as u128) * (mr as u128);
    let t_mant: u128 = (1_u128 << 54) - 1;
    let rhs = mul_u128_wide(mr_u128, t_mant * t_mant);
    let rhs_exp = em + er + 1940;
    let lhs_bits = bit_len_u256(lhs);
    let rhs_bits = bit_len_u256(rhs);
    let lhs_top = lhs_exp + lhs_bits as i32;
    let rhs_top = rhs_exp + rhs_bits as i32;
    if lhs_top != rhs_top {
        return lhs_top > rhs_top;
    }
    let lhs_norm = shl_u256(lhs, 256 - lhs_bits);
    let rhs_norm = shl_u256(rhs, 256 - rhs_bits);
    for i in (0..4).rev() {
        if lhs_norm[i] != rhs_norm[i] {
            return lhs_norm[i] > rhs_norm[i];
        }
    }
    true
}

fn mean_scalar(values: &[f64]) -> Result<f64, CoupledHallError> {
    let mut sum = StackExactSum::new();
    for &v in values {
        sum.add(v);
    }
    let count = u64::try_from(values.len()).map_err(|_| HallCtError::SiteCountOverflow)?;
    Ok(sum.div_u64_to_f64(count, HallCtStage::Model)?)
}

fn check_finite_vec3(field: &[[f64; 3]], stage: HallCtStage) -> Result<(), CoupledHallError> {
    for row in field {
        for &v in row {
            check_finite(v, stage)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hall_ct::CancelToken;
    use std::f64::consts::TAU;

    fn default_limits() -> CoupledHallLimits {
        CoupledHallLimits {
            max_iterations: NonZeroU32::new(32).unwrap(),
            velocity_residual: 1e-12,
            magnetic_residual: 1e-12,
            velocity_divergence: 1e-12,
            magnetic_divergence: 1e-12,
            energy_balance: 1e-12,
            relaxation: 1.0,
        }
    }

    fn stalled_limits(vel_res: f64, mag_res: f64) -> CoupledHallLimits {
        CoupledHallLimits {
            max_iterations: NonZeroU32::new(1).unwrap(),
            velocity_residual: vel_res,
            magnetic_residual: mag_res,
            velocity_divergence: 1e-6,
            magnetic_divergence: 1e-6,
            energy_balance: 1.0,
            relaxation: 1e-30,
        }
    }

    fn zero_limits() -> CoupledHallLimits {
        CoupledHallLimits::new(NonZeroU32::new(4).unwrap())
    }

    #[test]
    fn coupled_spec_retains_site_dependent_hall_coefficients() {
        let limits = HallCtGridLimits { max_sites: 2 };
        let mut induction = HallCtSpec::uniform([2, 1, 1], [1.0; 3], 0.25, 0.0, limits).unwrap();
        induction.hall_coefficient[1] = 0.75;
        let spec = CoupledHallSpec::new(induction, [1.0, 0.0, 0.0], 1.0, 1.0, 0.0);
        let model = spec.build(limits).unwrap();
        assert_eq!(model.induction().hall_coefficient(), &[0.25, 0.75]);
    }

    fn make_runner(
        model: Arc<CoupledHallModel>,
        u0: Vec<[f64; 3]>,
        b0: Vec<[f64; 3]>,
    ) -> (CoupledHallState, CoupledHallWorkspace, HallCtBudget) {
        let ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let state = CoupledHallState::new(model, u0, b0, 0.0, 0.0, 0.0).unwrap();
        (state, ws, HallCtBudget::new(1_000_000))
    }

    #[allow(clippy::too_many_arguments)]
    fn uniform_model(
        extents: [usize; 3],
        spacing: [f64; 3],
        guide: [f64; 3],
        rho: f64,
        mu: f64,
        nu: f64,
        hall: f64,
        eta: f64,
    ) -> Arc<CoupledHallModel> {
        let lim = HallCtGridLimits { max_sites: 256 };
        CoupledHallSpec::uniform(extents, spacing, guide, rho, mu, nu, hall, eta, lim)
            .unwrap()
            .build(lim)
            .unwrap()
    }

    #[test]
    fn ideal_alfven_wave_matches_discrete_midpoint_phase_and_conserves_energy() {
        let extents = [4, 4, 8];
        let spacing = [0.5, 0.5, 0.25];
        let guide = [0.0, 0.0, 1.5];
        let rho = 2.0;
        let mu = 0.5;
        let dt = 0.05;
        let limits_grid = HallCtGridLimits { max_sites: 256 };
        let model =
            CoupledHallSpec::uniform(extents, spacing, guide, rho, mu, 0.0, 0.0, 0.0, limits_grid)
                .unwrap()
                .build(limits_grid)
                .unwrap();

        let sites = model.site_count();
        let mut velocity = vec![[0.0; 3]; sites];
        let mut flux = vec![model.guide_flux(); sites];
        let [nx, ny, nz] = extents;
        let area_x = spacing[1] * spacing[2];
        let u_amp = 0.25;
        let b_amp = 0.1;
        for z in 0..nz {
            let phase = TAU * (z as f64) / (nz as f64);
            for y in 0..ny {
                for x in 0..nx {
                    let site = x + nx * (y + ny * z);
                    velocity[site][0] = u_amp * phase.sin();
                    flux[site][0] += b_amp * area_x * phase.cos();
                }
            }
        }

        let mut state =
            CoupledHallState::new(Arc::clone(&model), velocity, flux, 0.0, 1e-12, 1e-12).unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(10_000_000);
        let e0 = state.kinetic_energy().unwrap() + state.magnetic_energy().unwrap();
        let layout_before = ws.scratch_layout();

        let omega_a = (guide[2] * (TAU / nz as f64).sin() / spacing[2]) / (mu * rho).sqrt();
        let theta_step = 2.0 * (0.5 * dt * omega_a).atan();
        let b_to_u = 1.0 / (mu * rho).sqrt();

        for step in 1..=8 {
            let receipt = state
                .advance(dt, default_limits(), &mut ws, &mut budget)
                .unwrap();
            assert_eq!(receipt.step, step);
            assert_eq!(receipt.iterations, 1);
            assert!(receipt.max_velocity_divergence < 1e-13);
            assert!(receipt.max_magnetic_divergence < 1e-13);
            assert!(receipt.energy.work_pairing_defect < 1e-14);
            assert!(receipt.energy.total_energy_defect < 1e-13);
            assert_eq!(receipt.energy.viscous_dissipation, 0.0);
            assert_eq!(receipt.energy.resistive_dissipation, 0.0);

            let phi_t = (step as f64) * theta_step;
            for z in 0..nz {
                let kz = TAU * (z as f64) / (nz as f64);
                let site = nx * ny * z;
                let expected_u =
                    u_amp * kz.sin() * phi_t.cos() - (b_amp * b_to_u) * kz.sin() * phi_t.sin();
                let expected_bx =
                    b_amp * kz.cos() * phi_t.cos() + (u_amp / b_to_u) * kz.cos() * phi_t.sin();
                assert!((state.velocity()[site][0] - expected_u).abs() < 1e-13);
                let actual_bx = (state.flux()[site][0] - model.guide_flux()[0]) / area_x;
                assert!((actual_bx - expected_bx).abs() < 1e-13);
            }
        }
        assert_eq!(ws.scratch_layout(), layout_before);
        let e_end = state.kinetic_energy().unwrap() + state.magnetic_energy().unwrap();
        assert!((e_end - e0).abs() < 1e-12);
    }

    #[test]
    fn oblique_dissipative_hall_alfven_balances_energy_pressure_and_budget() {
        let extents = [4, 6, 4];
        let spacing = [0.5, 0.75, 0.4];
        let guide = [0.6, -0.4, 0.8];
        let limits_grid = HallCtGridLimits { max_sites: 256 };
        let model = CoupledHallSpec::uniform(
            extents,
            spacing,
            guide,
            1.25,
            0.8,
            0.03,
            0.15,
            0.04,
            limits_grid,
        )
        .unwrap()
        .build(limits_grid)
        .unwrap();

        let sites = model.site_count();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(50_000_000);
        let mut velocity: Vec<[f64; 3]> = (0..sites)
            .map(|s| {
                let q = model.induction().coordinates(s).unwrap();
                let px = TAU * (q[0] as f64) / (extents[0] as f64);
                let py = TAU * (q[1] as f64) / (extents[1] as f64);
                let pz = TAU * (q[2] as f64) / (extents[2] as f64);
                [
                    0.08 * (px + py).sin(),
                    -0.06 * (py - pz).cos(),
                    0.05 * (pz + px).sin(),
                ]
            })
            .collect();
        let div_after = ws
            .project_velocity_in_place(&model, &mut velocity, &mut budget)
            .unwrap();
        assert!(div_after < 1e-14);

        let pot: Vec<[f64; 3]> = (0..sites)
            .map(|s| {
                let q = model.induction().coordinates(s).unwrap();
                let py = TAU * (q[1] as f64) / (extents[1] as f64);
                let pz = TAU * (q[2] as f64) / (extents[2] as f64);
                [0.02 * py.sin(), 0.015 * pz.cos(), -0.01 * (py + pz).sin()]
            })
            .collect();
        let flux = model
            .induction()
            .flux_from_potential(&pot, model.guide_flux())
            .unwrap();

        let mut state =
            CoupledHallState::new(Arc::clone(&model), velocity, flux, 0.0, 1e-12, 1e-12).unwrap();
        let mut step_budget = HallCtBudget::new(50_000_000);
        let receipt = state
            .advance(0.05, default_limits(), &mut ws, &mut step_budget)
            .unwrap();
        assert!(receipt.iterations >= 1);
        assert!(receipt.energy.viscous_dissipation > 0.0);
        assert!(receipt.energy.resistive_dissipation > 0.0);
        assert!(receipt.energy.work_pairing_defect < 1e-13);
        assert!(receipt.energy.total_energy_defect < 1e-12);
        let p_max = state
            .pressure()
            .iter()
            .fold(0.0_f64, |a, &v| a.max(v.abs()));
        assert!(p_max > 1e-6);
        let p_mean: f64 = state.pressure().iter().sum::<f64>() / sites as f64;
        assert!(p_mean.abs() < 1e-14);

        // Independently verify logical cell-pass budget for Hall dissipative step:
        // prep(2) + hall_guide(1) + (iters + 1) * (residual_grid(18) + pressure(11 + 4*fft ..= 44 + 11*fft))
        // + iters * (precond(9 + 12*fft) + update(2)) + div(2) + energy(10).
        let sites_u64 = sites as u64;
        let fft_levels: u64 = extents
            .iter()
            .filter(|&&n| n > 1)
            .map(|&n| u64::from((n - 1).ilog2() + 1))
            .sum();
        let min_press_passes = 11 + 4 * fft_levels;
        let max_press_passes = 3 * (44 + 11 * fft_levels);
        let precond_passes = 9 + 12 * fft_levels;
        let evals = u64::from(receipt.iterations) + 1;
        let fixed_passes = 3 + u64::from(receipt.iterations) * (precond_passes + 2) + 2 + 10;
        let min_credits = sites_u64 * (fixed_passes + evals * (18 + min_press_passes));
        let max_credits = sites_u64 * (fixed_passes + evals * (18 + max_press_passes));
        assert!(
            (min_credits..=max_credits).contains(&step_budget.spent()),
            "spent {} outside [{min_credits}, {max_credits}]",
            step_budget.spent()
        );
    }

    #[test]
    fn motional_voltage_cancellation_keeps_exact_magnetic_residual() {
        let guide = [1.0, 2.0_f64.powi(54), 0.0];
        let model = uniform_model([3, 1, 1], [1.0; 3], guide, 1.0, 1.0, 0.0, 0.0, 0.0);
        let u0 = vec![[1.0, 0.0, 0.0], [1.0, 1.0, 0.0], [1.0, 0.0, 0.0]];
        let mut state =
            CoupledHallState::new(Arc::clone(&model), u0, vec![guide; 3], 0.0, 1e-12, 1e-12)
                .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        let err = state
            .advance(1.0, stalled_limits(1e-6, 1e-6), &mut ws, &mut budget)
            .unwrap_err();
        match err {
            CoupledHallError::ConvergenceFailed {
                magnetic_residual, ..
            } => assert!((magnetic_residual - 0.5).abs() < 1e-6),
            other => panic!("expected ConvergenceFailed, got {other:?}"),
        }
    }

    #[test]
    fn underflowing_viscous_numerator_preserves_scaled_momentum_residual() {
        let model = uniform_model(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(-300), 2.0_f64.powi(-300)],
            [0.0; 3],
            1.0,
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let mut state = CoupledHallState::new(
            Arc::clone(&model),
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[0.0; 3]; 2],
            0.0,
            0.0,
            0.0,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        let err = state
            .advance(1.0, stalled_limits(1e-6, 0.0), &mut ws, &mut budget)
            .unwrap_err();
        match err {
            CoupledHallError::ConvergenceFailed {
                velocity_residual, ..
            } => assert!((velocity_residual - 4.0).abs() < 1e-6),
            other => panic!("expected ConvergenceFailed, got {other:?}"),
        }
        let receipt = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(receipt.iterations, 1);
        assert!(receipt.energy.viscous_dissipation > 0.0);
    }

    #[test]
    fn outward_velocity_divergence_rejects_sub_ulp_excess_on_admission() {
        let model = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let u0 = vec![[1.0, 0.0, 0.0], [-2.0_f64.powi(-54), 0.0, 0.0]];
        let err = CoupledHallState::new(model, u0, vec![[0.0; 3]; 2], 0.0, 1.0, 0.0).unwrap_err();
        match err {
            CoupledHallError::DivergenceExceeded {
                velocity,
                velocity_limit,
                ..
            } => {
                assert_eq!(velocity_limit, 1.0);
                assert!(velocity > 1.0);
            }
            other => panic!("expected DivergenceExceeded, got {other:?}"),
        }
    }

    #[test]
    fn physical_energies_preserve_representable_values_with_underflowing_squares() {
        let model = uniform_model(
            [1, 1, 1],
            [1.0; 3],
            [0.0; 3],
            2.0_f64.powi(1000),
            2.0_f64.powi(-1000),
            0.0,
            0.0,
            0.0,
        );
        let v = vec![[2.0_f64.powi(-550), 0.0, 0.0]];
        let state = CoupledHallState::new(model, v.clone(), v, 0.0, 0.0, 0.0).unwrap();
        assert_eq!(state.kinetic_energy().unwrap(), 2.0_f64.powi(-101));
        assert_eq!(state.magnetic_energy().unwrap(), 2.0_f64.powi(-101));
    }

    #[test]
    fn outward_energy_enclosure_rejects_large_scale_rounding_defect() {
        let model = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 1.0, 0.0, 0.0);
        let u0 = vec![[0.0, 2.0_f64.powi(30), 0.0], [0.0, -2.0_f64.powi(30), 0.0]];
        let mut state = CoupledHallState::new(
            Arc::clone(&model),
            u0.clone(),
            vec![[0.0; 3]; 2],
            0.0,
            0.0,
            0.0,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        let strict = CoupledHallLimits {
            velocity_residual: 1e-6,
            velocity_divergence: 1e-6,
            energy_balance: 0.0,
            ..default_limits()
        };
        match state
            .advance(1.0 / 16.0, strict, &mut ws, &mut budget)
            .unwrap_err()
        {
            CoupledHallError::EnergyBalanceExceeded { defect, limit } => {
                assert_eq!(limit, 0.0);
                assert!(defect > 28.0 && defect < 29.0);
            }
            other => panic!("expected EnergyBalanceExceeded, got {other:?}"),
        }
        assert_eq!(state.step(), 0);
        assert_eq!(state.velocity(), u0.as_slice());
    }

    #[test]
    fn stagnant_correction_preserves_energy_refusal_at_exact_budget() {
        let model = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 1.0, 0.0, 0.0);
        let u = vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]];
        let b = vec![[0.0; 3]; 2];
        let mut state =
            CoupledHallState::new(Arc::clone(&model), u.clone(), b.clone(), 0.0, 0.0, 0.0).unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        // Nonzero diffusion passes the loose residual gate. Its damped correction rounds away.
        let limits = CoupledHallLimits {
            energy_balance: 0.0,
            ..stalled_limits(8.0, 1.0)
        };
        let mut budget = HallCtBudget::new(1_000_000);
        assert!(matches!(
            state.advance(0.25, limits, &mut ws, &mut budget),
            Err(CoupledHallError::EnergyBalanceExceeded { .. })
        ));
        // More iterations must not cost a second residual evaluation on a stalled candidate.
        let cost = budget.spent();
        let limits = CoupledHallLimits {
            max_iterations: NonZeroU32::new(32).unwrap(),
            ..limits
        };
        let mut tight = HallCtBudget::new(cost);
        assert!(matches!(
            state.advance(0.25, limits, &mut ws, &mut tight),
            Err(CoupledHallError::EnergyBalanceExceeded { .. })
        ));
        assert_eq!(tight.remaining(), 0);
        let mut short = HallCtBudget::new(cost - 1);
        assert!(matches!(
            state.advance(0.25, limits, &mut ws, &mut short),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!(state.step(), 0);
        assert_eq!(state.time(), 0.0);
        assert_eq!(state.velocity(), u);
        assert_eq!(state.flux(), b);
        assert_eq!(state.pressure(), &[0.0; 2]);
    }

    #[test]
    fn work_pairing_defect_against_huge_flux_cancellation_is_rejected() {
        let model = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [1.0, 0.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let u0 = vec![
            [0.0, 1.0, 0.0],
            [0.0, 2.0_f64.powi(-54), 0.0],
            [0.0, 2.0_f64.powi(-110), 0.0],
            [0.0, 0.0, 0.0],
        ];
        let big = 2.0_f64.powi(150);
        let b0 = vec![
            [0.0, big, 0.0],
            [0.0, big + 2.0_f64.powi(98), 0.0],
            [0.0, big, 0.0],
            [0.0, big, 0.0],
        ];
        let mut state = CoupledHallState::new(
            Arc::clone(&model),
            u0.clone(),
            b0.clone(),
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        let strict = CoupledHallLimits {
            energy_balance: 0.0,
            ..default_limits()
        };
        match state
            .advance(2.0_f64.powi(-140), strict, &mut ws, &mut budget)
            .unwrap_err()
        {
            CoupledHallError::WorkPairingExceeded { defect, limit } => {
                assert_eq!(limit, 0.0);
                assert!(defect > 0.0);
            }
            other => panic!("expected WorkPairingExceeded, got {other:?}"),
        }
        assert_eq!(state.step(), 0);
        assert_eq!(state.velocity(), u0.as_slice());
        assert_eq!(state.flux(), b0.as_slice());
    }

    #[test]
    fn underflowing_intermediate_viscous_scale_preserves_residual_and_dissipation() {
        let model = uniform_model(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(100), 2.0_f64.powi(100)],
            [0.0; 3],
            2.0_f64.powi(-250),
            1.0,
            2.0_f64.powi(-700),
            0.0,
            0.0,
        );
        let mut state = CoupledHallState::new(
            Arc::clone(&model),
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[0.0; 3]; 2],
            0.0,
            0.0,
            0.0,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        match state
            .advance(
                2.0_f64.powi(700),
                stalled_limits(1e-6, 0.0),
                &mut ws,
                &mut budget,
            )
            .unwrap_err()
        {
            CoupledHallError::ConvergenceFailed {
                velocity_residual, ..
            } => assert!((velocity_residual - 4.0).abs() < 1e-6),
            other => panic!("expected ConvergenceFailed, got {other:?}"),
        }
        let receipt = state
            .advance(2.0_f64.powi(700), default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(receipt.iterations, 1);
        assert!(receipt.energy.viscous_dissipation > 0.0);
        assert!(receipt.energy.total_energy_defect < 1e-12);
    }

    #[test]
    fn outward_magnetic_residual_rejects_sub_ulp_excess() {
        let model = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 1.0);
        let b0 = vec![
            [0.0, 2.0_f64.powi(-41), 0.0],
            [0.0, -2.0_f64.powi(-96), 0.0],
        ];
        let mut state =
            CoupledHallState::new(Arc::clone(&model), vec![[0.0; 3]; 2], b0, 0.0, 0.0, 0.0)
                .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        match state
            .advance(
                1.0,
                stalled_limits(0.0, 2.0_f64.powi(-40)),
                &mut ws,
                &mut budget,
            )
            .unwrap_err()
        {
            CoupledHallError::ConvergenceFailed {
                magnetic_residual, ..
            } => assert!(magnetic_residual > 2.0_f64.powi(-40)),
            other => panic!("expected ConvergenceFailed, got {other:?}"),
        }
    }

    #[test]
    fn exact_budget_boundary_and_late_cancellation_leave_state_unchanged() {
        let model = uniform_model(
            [3, 3, 3],
            [0.5; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let velocity = vec![[0.0; 3]; 27];
        let flux = vec![model.guide_flux(); 27];
        let mut state = CoupledHallState::new(
            Arc::clone(&model),
            velocity.clone(),
            flux.clone(),
            1.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();

        let mut zero_budget = HallCtBudget::new(0);
        assert!(matches!(
            state.advance(0.1, default_limits(), &mut ws, &mut zero_budget),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!(zero_budget.spent(), 0);
        assert_eq!(state.step(), 0);

        let mut probe_budget = HallCtBudget::new(u64::MAX);
        state
            .clone()
            .advance(0.1, default_limits(), &mut ws, &mut probe_budget)
            .unwrap();
        // Stationary Hall-free, eta=0: prep(2) + (residual(11) + zero-raw pressure(2)) + div(2) + energy(8).
        let exact_cost = probe_budget.spent();
        assert_eq!(exact_cost, 27 * (2 + 13 + 2 + 8));

        let mut short_budget = HallCtBudget::new(exact_cost - 1);
        assert!(matches!(
            state.advance(0.1, default_limits(), &mut ws, &mut short_budget),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!((state.step(), state.time()), (0, 1.0));
        assert_eq!(state.velocity(), velocity.as_slice());
        assert_eq!(state.flux(), flux.as_slice());

        let late_cancel = CancelToken::new();
        let late_trigger = late_cancel.clone();
        let mut late_budget = HallCtBudget::with_cancellation(exact_cost, late_cancel);
        let prev_pressure = state.pressure().to_vec();
        let prev_divs = (state.velocity_divergence(), state.magnetic_divergence());
        assert!(matches!(
            state.advance_inner(
                0.1,
                default_limits(),
                &mut ws,
                &mut late_budget,
                move || {
                    late_trigger.cancel();
                }
            ),
            Err(CoupledHallError::Induction(HallCtError::Cancelled))
        ));
        assert_eq!(late_budget.spent(), exact_cost);
        assert_eq!((state.step(), state.time()), (0, 1.0));
        assert_eq!(state.velocity(), velocity.as_slice());
        assert_eq!(state.flux(), flux.as_slice());
        assert_eq!(state.pressure(), prev_pressure.as_slice());
        assert_eq!(
            (state.velocity_divergence(), state.magnetic_divergence()),
            prev_divs
        );

        let mut proj_u = vec![[1.0, 0.0, 0.0]; 27];
        let orig_proj_u = proj_u.clone();
        assert!(
            ws.project_velocity_in_place(&model, &mut proj_u, &mut HallCtBudget::new(1))
                .is_err()
        );
        assert_eq!(proj_u, orig_proj_u);

        let mut exact_budget = HallCtBudget::new(exact_cost);
        let receipt = state
            .advance(0.1, default_limits(), &mut ws, &mut exact_budget)
            .unwrap();
        assert_eq!((receipt.step, exact_budget.remaining()), (1, 0));
    }

    #[test]
    fn subnormal_areas_preserve_guide_flux_and_hall_free_stationarity() {
        let model = uniform_model(
            [2, 1, 1],
            [
                2.0_f64.powi(100),
                2.0_f64.powi(-537),
                1.25 * 2.0_f64.powi(-537),
            ],
            [2.0_f64.powi(100), 0.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        assert_eq!(model.guide_flux()[0], 1.25 * 2.0_f64.powi(-974));

        let model2 = uniform_model(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(-512), 2.0_f64.powi(-512)],
            [0.0; 3],
            1.0,
            2.0,
            0.0,
            0.0,
            0.0,
        );
        let mut state = CoupledHallState::new(
            Arc::clone(&model2),
            vec![[0.0; 3]; 2],
            vec![[1.0, 0.0, 0.0]; 2],
            0.0,
            0.0,
            0.0,
        )
        .unwrap();
        let mut ws = CoupledHallWorkspace::for_model(&model2).unwrap();
        let mut budget = HallCtBudget::new(1_000_000);
        let receipt = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(
            (receipt.iterations, receipt.energy.total_energy_defect),
            (0, 0.0)
        );
    }

    #[test]
    fn alfven_velocity_preserves_precision_when_mu_times_rho_is_subnormal() {
        let model = uniform_model(
            [1, 1, 1],
            [1.0; 3],
            [2.0_f64.powi(-537), 0.0, 0.0],
            2.0_f64.powi(-537),
            1.25 * 2.0_f64.powi(-537),
            0.0,
            0.0,
            0.0,
        );
        assert!((model.alfven_velocity()[0] - 1.0 / 1.25_f64.sqrt()).abs() < 1e-15);
    }

    #[test]
    fn alfven_velocity_overflow_boundary_matches_exact_squared_threshold() {
        let make_spec = |rho: f64, gx: f64| CoupledHallSpec {
            induction: HallCtSpec {
                extents: [1, 1, 1],
                spacing: [1.0; 3],
                resistivity: 0.0,
                hall_coefficient: vec![0.0],
            },
            guide: [gx, 0.0, 0.0],
            density: rho,
            permeability: 1.0,
            kinematic_viscosity: 0.0,
        };
        // Exact squared comparison: gx^2 > rho * 2^2048 > rho * T^2, so v_A overflows binary64.
        let gx_overflow = f64::from_bits(0x7fbe_fbde_b14f_4eda);
        for sign in [1.0, -1.0] {
            let err = make_spec(15.0 / 1024.0, sign * gx_overflow)
                .build(HallCtGridLimits { max_sites: 8 })
                .unwrap_err();
            assert!(
                matches!(err, CoupledHallError::InvalidPhysicalScale),
                "overflowing Alfven velocity (sign {sign}) must be refused, got {err:?}"
            );
        }
        // Exact squared comparison: exact |v_A| < f64::MAX < T, so build must accept cleanly.
        let gx_finite = f64::from_bits(0x7fab_b67a_e858_4ca9);
        for sign in [1.0, -1.0] {
            let model = make_spec(3.0 / 1024.0, sign * gx_finite)
                .build(HallCtGridLimits { max_sites: 8 })
                .unwrap();
            let va = model.alfven_velocity()[0];
            assert!(
                va.is_finite() && va.signum() == sign && va.abs() <= f64::MAX,
                "representable Alfven velocity (sign {sign}) got {va:e}"
            );
        }
    }

    #[test]
    fn lorentz_uncompressed_refinement_meters_every_band_scan_and_fails_atomically() {
        let h_cur = 1.0 + 2.0_f64.powi(-30);
        let model = uniform_model(
            [2, 1, 1],
            [1.0, h_cur, h_cur],
            [0.0, h_cur, h_cur],
            2.0_f64.powi(60),
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_cancel = vec![
            [0.0, 2.0_f64.powi(150), -2.0_f64.powi(150)],
            [0.0, 1.0, 0.0],
        ];
        let b_simple = vec![[0.0, 1.0, 0.0], [0.0, 0.0, 0.0]];

        let (mut s_cancel, mut ws, mut b_full) =
            make_runner(Arc::clone(&model), vec![[0.0; 3]; 2], b_cancel.clone());
        let r_ok = s_cancel
            .advance(1.0, default_limits(), &mut ws, &mut b_full)
            .unwrap();
        assert!(r_ok.max_velocity_residual < 1e-12);
        assert!((s_cancel.pressure()[0] - 0.5).abs() < 1e-12);
        let exact_needed = b_full.spent();

        let (mut s_simple, mut ws_s, mut b_simple_budget) =
            make_runner(Arc::clone(&model), vec![[0.0; 3]; 2], b_simple);
        s_simple
            .advance(1.0, default_limits(), &mut ws_s, &mut b_simple_budget)
            .unwrap();
        assert!(
            exact_needed > b_simple_budget.spent(),
            "multi-band Lorentz refinement must bill strictly more credits ({exact_needed} vs {})",
            b_simple_budget.spent()
        );

        // Exact credit boundary succeeds; every smaller budget fails cleanly without mutation.
        let (mut s_exact, mut ws_e, _) =
            make_runner(Arc::clone(&model), vec![[0.0; 3]; 2], b_cancel.clone());
        let mut b_exact = HallCtBudget::new(exact_needed);
        s_exact
            .advance(1.0, default_limits(), &mut ws_e, &mut b_exact)
            .unwrap();
        assert_eq!(b_exact.remaining(), 0);
        assert!((s_exact.pressure()[0] - 0.5).abs() < 1e-12);

        for cap in [exact_needed - 1, exact_needed - 2, exact_needed - 4] {
            let (mut s_fail, mut ws_f, _) =
                make_runner(Arc::clone(&model), vec![[0.0; 3]; 2], b_cancel.clone());
            let mut b_short = HallCtBudget::new(cap);
            let err = s_fail
                .advance(1.0, default_limits(), &mut ws_f, &mut b_short)
                .unwrap_err();
            assert!(
                matches!(
                    err,
                    CoupledHallError::Induction(HallCtError::BudgetExhausted { .. })
                ),
                "cap {cap} (need {exact_needed}) should exhaust budget, got {err:?}"
            );
            assert_eq!((s_fail.step(), s_fail.time()), (0, 0.0));
            assert_eq!(s_fail.flux(), b_cancel.as_slice());
        }
    }

    #[test]
    fn quarter_wave_mixed_scale_projection_does_not_degrade_divergence() {
        // Exact quarter-wave mixed-scale case on [4, 2, 1]: ux = [A, 1, -A, -1] * (-1)^y,
        // uy = [-A/2, -A/2, A/2, A/2] * (-1)^y with A = 2^100 has initial max div = 1 and exact
        // binary64 projection ux = [A, 2/3, -A, -2/3] * (-1)^y, div = 2/3. Using exact forward
        // difference symbols and comparing divergence against the retained potential candidate
        // must never introduce 3.3e13 longitudinal corruption.
        let a = 2.0_f64.powi(100);
        let model = uniform_model([4, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let ux_row = [a, 1.0, -a, -1.0];
        let uy_row = [-0.5 * a, -0.5 * a, 0.5 * a, 0.5 * a];
        let exp_ux_row = [a, 2.0 / 3.0, -a, -2.0 / 3.0];
        let mut u = vec![[0.0; 3]; 8];
        for (s, slot) in u.iter_mut().enumerate() {
            let [x, y, _] = model.induction().coordinates(s).unwrap();
            let sy = if y == 0 { 1.0 } else { -1.0 };
            *slot = [sy * ux_row[x], sy * uy_row[x], 0.0];
        }
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert!(
            div <= 2.0 / 3.0 + 1e-12,
            "quarter-wave mixed-scale div = {div:e} exceeded optimum 2/3"
        );
        for (s, row) in u.iter().enumerate() {
            let [x, y, _] = model.induction().coordinates(s).unwrap();
            let sy = if y == 0 { 1.0 } else { -1.0 };
            let exp_x = sy * exp_ux_row[x];
            let exp_y = sy * uy_row[x];
            assert!(
                (row[0] - exp_x).abs() <= 1e-12 * exp_x.abs().max(1.0),
                "site {s} ux got {} vs {exp_x}",
                row[0]
            );
            assert_eq!(row[1], exp_y, "site {s} uy");
            assert_eq!(row[2], 0.0, "site {s} uz");
        }

        // Irrational-radix [5, 2, 1] mixed-scale field with A = 2^100 and exact initial div = 1:
        // retaining the potential candidate prevents approximate-radix curl fallback from
        // degrading divergence.
        let m5 = uniform_model([5, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws5 = CoupledHallWorkspace::for_model(&m5).unwrap();
        let mut u5 = vec![[0.0; 3]; 10];
        let ux5 = [a, 1.0, 0.0, -a, 0.0];
        let uy5 = [-0.5 * a, 0.0, -0.5 * a, 0.5 * a, 0.5 * a];
        for (s, slot) in u5.iter_mut().enumerate() {
            let [x, y, _] = m5.induction().coordinates(s).unwrap();
            let sy = if y == 0 { 1.0 } else { -1.0 };
            *slot = [sy * ux5[x], sy * uy5[x], 0.0];
        }
        let div5_before = max_velocity_divergence_up(&m5, &u5).unwrap();
        assert_eq!(
            div5_before, 1.0,
            "radix-5 fixture must have exact initial div = 1"
        );
        let div5_after = ws5
            .project_velocity_in_place(&m5, &mut u5, &mut budget)
            .unwrap();
        assert!(
            div5_after <= div5_before + 1e-12,
            "radix-5 mixed-scale projection degraded divergence: {div5_before:e} -> {div5_after:e}"
        );
    }

    #[test]
    fn three_cell_mixed_scale_line_mean_cancellation_preserves_zero_transverse_velocity() {
        // On unit [3, 2, 1] with A = 2^240, C = 2^100, ux rows [A, 0, 0] and [A, 0, 3C], and
        // uy rows [C, 2C, 0] and [-C, -2C, 0], the exact fluctuating curl vanishes and projected
        // uy is identically zero. Recomputing inconclusive line-mean differences directly from
        // exact face sums prevents spurious +-C curl from leaking 1.5e13 m/s into uy.
        let a = 2.0_f64.powi(240);
        let c = 2.0_f64.powi(100);
        let model = uniform_model([3, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![
            [a, c, 0.0],
            [0.0, 2.0 * c, 0.0],
            [0.0, 0.0, 0.0],
            [a, -c, 0.0],
            [0.0, -2.0 * c, 0.0],
            [3.0 * c, 0.0, 0.0],
        ];
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert_eq!(div, 0.0, "three-cell mixed-scale div = {div:e}");
        let expected_ux = a / 3.0;
        for (site, row) in u.iter().enumerate() {
            assert_eq!(row[0], expected_ux, "site {site} ux");
            assert_eq!(row[1], 0.0, "site {site} uy must remain identically zero");
            assert_eq!(row[2], 0.0, "site {site} uz");
        }
    }

    #[test]
    fn quarter_wave_fallback_meters_curl_divergence_pass_and_fails_atomically() {
        // Independently verified credit count on [4, 2, 1] (`N = 8`) when potential subtraction
        // is rejected (`pot_div_max = 2/3 > 2^-40`) and curl reconstruction compares `curl_div_max`
        // against the retained potential candidate:
        // outer_entry(16 + 8 = 24)
        // + Pass1(16) + Pass1b(16) + line_diffs(2 + 4 = 6) + Pass2(8) + slab_long(16) = 62
        // + pot_refine[0..3](3 * (Pass1=8 + Pass2=8 + fwdFFT=48 + Pass2a=40 + use_total=32
        //   + Pass2b=32 + Pass3=8 + Pass4=8 + invFFT=24 + Pass5=8 = 216) = 648)
        // + stage_pot(8) + pot_div(8) = 16
        // + fallback_lines(16) + fallback_line_diffs(6) + fallback_curl(8) = 30
        // + curl_refine0(pack=8 + fwdFFT=24 + pack_w_rem=8 + fwdFFT_w_rem=24 + modal=8 + pack=8
        //   + invFFT=48 + pack_rem=8 + invFFT_rem=48 + write_u_perp=8 = 192)
        // + curl_refine1(dw=8 + pack=8 + fwdFFT=24 + pack_w_rem=8 + fwdFFT_w_rem=24 + modal=8
        //   + pack=8 + invFFT=48 + pack_rem=8 + invFFT_rem=48 + update=8 = 200; breaks on !changed)
        // + fallback_compare(convert_vel_spec=8 + curl_div_max=8 + copy_chosen=8 = 24)
        // + outer_div_check(16) = 1212.
        let a = 2.0_f64.powi(100);
        let model = uniform_model([4, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let ux_row = [a, 1.0, -a, -1.0];
        let uy_row = [-0.5 * a, -0.5 * a, 0.5 * a, 0.5 * a];
        let mut u_orig = vec![[0.0; 3]; 8];
        for (s, slot) in u_orig.iter_mut().enumerate() {
            let [x, y, _] = model.induction().coordinates(s).unwrap();
            let sy = if y == 0 { 1.0 } else { -1.0 };
            *slot = [sy * ux_row[x], sy * uy_row[x], 0.0];
        }
        let expected_cost = 1212u64;
        let mut u_short = u_orig.clone();
        let err = ws
            .project_velocity_in_place(
                &model,
                &mut u_short,
                &mut HallCtBudget::new(expected_cost - 1),
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                CoupledHallError::Induction(HallCtError::BudgetExhausted { .. })
            ),
            "one-credit-short fallback must fail with BudgetExhausted, got {err:?}"
        );
        assert_eq!(
            u_short, u_orig,
            "failed projection must leave velocity untouched"
        );

        let mut u_ok = u_orig;
        let mut b_exact = HallCtBudget::new(expected_cost);
        let div = ws
            .project_velocity_in_place(&model, &mut u_ok, &mut b_exact)
            .unwrap();
        assert_eq!(b_exact.spent(), expected_cost);
        assert_eq!(b_exact.remaining(), 0);
        assert!(div <= 2.0 / 3.0 + 1e-12);
    }

    #[test]
    fn refined_lorentz_divergence_with_zero_compressed_directions_refuses_overflow_and_solves_finite()
     {
        // Unit-spacing [2, 4, 1] with H = 1 + 2^-52: the transverse Lorentz load consumes both
        // 53-bit precision words, hiding the longitudinal load by 174 bits so all compressed
        // directional divergences vanish (`active == [false; 3]`). Uncompressed Lorentz refinement
        // must still feed Pass 2a/2b/3b so the overflowing pressure (2^1026 Pa) is refused
        // atomically and a finite-scale counterpart recovers exact stationary pressure.
        let h_val = 1.0 + 2.0_f64.powi(-52);
        let y_pat = [1.0, 1.0, -1.0, -1.0];

        let m_ovf = uniform_model(
            [2, 4, 1],
            [1.0; 3],
            [0.0, 2.0_f64.powi(900) * h_val, 2.0_f64.powi(1000)],
            2.0_f64.powi(800),
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_ovf: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, _] = m_ovf.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                [
                    2.0_f64.powi(300) * h_val * y_pat[y],
                    0.0,
                    2.0_f64.powi(26) * sx,
                ]
            })
            .collect();
        let (mut s_ovf, mut w_ovf, mut b_ovf_budget) =
            make_runner(m_ovf, vec![[0.0; 3]; 8], b_ovf.clone());
        let err = s_ovf
            .advance(
                2.0_f64.powi(-500),
                default_limits(),
                &mut w_ovf,
                &mut b_ovf_budget,
            )
            .unwrap_err();
        assert!(
            matches!(
                err,
                CoupledHallError::Induction(HallCtError::NonFinite(HallCtStage::Solver))
            ),
            "overflowing refined Lorentz pressure must fail closed, got {err:?}"
        );
        assert_eq!((s_ovf.step(), s_ovf.time()), (0, 0.0));
        assert_eq!(s_ovf.flux(), b_ovf.as_slice());

        // Finite-pressure counterpart preserving the exact same 174-bit hiding ratio:
        // guide_y * bx ~ 2^800 * H^2 hides guide_z * bz = 2^626 * (-1)^x; exact pressure is
        // p(x, y) = -2^626 * (-1)^x on all 8 cells.
        let m_fin = uniform_model(
            [2, 4, 1],
            [1.0; 3],
            [0.0, 2.0_f64.powi(500) * h_val, 2.0_f64.powi(600)],
            2.0_f64.powi(800),
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_fin: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, _] = m_fin.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                [
                    2.0_f64.powi(300) * h_val * y_pat[y],
                    0.0,
                    2.0_f64.powi(26) * sx,
                ]
            })
            .collect();
        let (mut s_fin, mut w_fin, mut b_fin_budget) =
            make_runner(Arc::clone(&m_fin), vec![[0.0; 3]; 8], b_fin);
        let r_fin = s_fin
            .advance(
                2.0_f64.powi(-500),
                default_limits(),
                &mut w_fin,
                &mut b_fin_budget,
            )
            .unwrap();
        assert!(
            r_fin.max_velocity_residual < 1e-12,
            "finite refined Lorentz vel residual = {:e}",
            r_fin.max_velocity_residual
        );
        for (site, &p_got) in s_fin.pressure().iter().enumerate() {
            let [x, _, _] = m_fin.induction().coordinates(site).unwrap();
            let p_exp = if x == 0 {
                -2.0_f64.powi(626)
            } else {
                2.0_f64.powi(626)
            };
            assert!(
                (p_got - p_exp).abs() <= 1e-12 * p_exp.abs(),
                "finite refined Lorentz site {site}: got {p_got:e} vs {p_exp:e}"
            );
        }
    }

    #[test]
    fn equal_non_dyadic_line_means_scale_linearly_in_grid_length() {
        // On [N, 2, 1] with odd N, a unit ux spike at x=0 on y=0 and x=1 on y=1 yields identical
        // non-dyadic means 1/N with nonzero compression error. Precomputing refined line-mean
        // differences once per line pair must keep budget cost near-linear in N (not O(N^2)).
        let run_case = |n: usize| -> u64 {
            let model = uniform_model([n, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
            let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
            let mut u = vec![[0.0; 3]; 2 * n];
            u[0][0] = 1.0;
            u[n + 1][0] = 1.0;
            let mut budget = HallCtBudget::new(500_000);
            let div = ws
                .project_velocity_in_place(&model, &mut u, &mut budget)
                .unwrap();
            assert!(div < 1e-12, "N = {n} div = {div:e}");
            budget.spent()
        };
        let cost_25 = run_case(25);
        let cost_125 = run_case(125);
        assert!(
            cost_125 < 9 * cost_25,
            "expected near-linear scaling from N=25 ({cost_25}) to N=125 ({cost_125}), got {:.2}x",
            (cost_125 as f64) / (cost_25 as f64)
        );
    }

    #[test]
    fn unequal_three_scale_rows_scale_linearly_in_grid_length() {
        // On unit [N, 2, 1] with power-of-two N, A = 2^160, B = 2^80, row 0
        // [A repeated N-3 times, 3A, N*B, 1], row 1 [-B repeated N-1 times, (N-1)*B], and zero
        // transverse velocity, the row-sum difference N*A + N*B + 1 overflows two words and
        // cancels against N*(u_pos - u_neg) at N-3 sites per row. Caching the exact expansion of
        // each line-sum difference once must keep credit cost linear in N rather than O(N^2).
        let a = 2.0_f64.powi(160);
        let b = 2.0_f64.powi(80);
        let run_case = |n: usize| -> u64 {
            let model = uniform_model([n, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
            let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
            let mut u = vec![[0.0; 3]; 2 * n];
            for slot in &mut u[..(n - 3)] {
                slot[0] = a;
            }
            u[n - 3][0] = 3.0 * a;
            u[n - 2][0] = (n as f64) * b;
            u[n - 1][0] = 1.0;
            for slot in &mut u[n..(2 * n - 1)] {
                slot[0] = -b;
            }
            u[2 * n - 1][0] = ((n - 1) as f64) * b;
            let mut budget = HallCtBudget::new(2_000_000);
            let div = ws
                .project_velocity_in_place(&model, &mut u, &mut budget)
                .unwrap();
            assert!(div <= 1e-12 * a, "N = {n} div = {div:e}");
            budget.spent()
        };
        let cost_16 = run_case(16);
        let cost_128 = run_case(128);
        assert!(
            cost_128 < 16 * cost_16,
            "expected near-linear scaling from N=16 ({cost_16}) to N=128 ({cost_128}), got {:.2}x",
            (cost_128 as f64) / (cost_16 as f64)
        );
    }

    #[test]
    fn duplicated_z_plane_anisotropic_projection_excludes_inactive_spacing() {
        // On [3, 2, 2] with spacing [2^-60, 2^-60, 2^60], A = 3 * 2^98, s = (-1)^y, and
        // ux = [s*A, 1, -1], uy = [-s*A/2, 0, s*A/2], uz = 0 duplicated on both z planes,
        // the z axis is inactive (`uz == 0`). Excluding inactive spacing from the divergence
        // velocity scale routes to potential subtraction and removes only [0, 1, -1] from ux
        // instead of taking the curl-only path with 4.7e13 divergence degradation.
        let h_xy = 2.0_f64.powi(-60);
        let h_z = 2.0_f64.powi(60);
        let a = 3.0 * 2.0_f64.powi(98);
        let model = uniform_model(
            [3, 2, 2],
            [h_xy, h_xy, h_z],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![[0.0; 3]; 12];
        let mut u_exp = vec![[0.0; 3]; 12];
        for (site, (slot, exp_slot)) in u.iter_mut().zip(u_exp.iter_mut()).enumerate() {
            let [x, y, _] = model.induction().coordinates(site).unwrap();
            let s = if y == 0 { 1.0 } else { -1.0 };
            let ux_row = [s * a, 1.0, -1.0];
            let uy_row = [-0.5 * s * a, 0.0, 0.5 * s * a];
            let ux_exp = [s * a, 0.0, 0.0];
            *slot = [ux_row[x], uy_row[x], 0.0];
            *exp_slot = [ux_exp[x], uy_row[x], 0.0];
        }
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert!(div < 1e-12, "duplicated z-plane div = {div:e}");
        for (site, (got, exp)) in u.iter().zip(u_exp.iter()).enumerate() {
            for comp in 0..3 {
                assert!(
                    (got[comp] - exp[comp]).abs() <= 1e-12 * exp[comp].abs().max(1.0),
                    "duplicated z-plane site {site} comp {comp}: got {:e} vs {:e}",
                    got[comp],
                    exp[comp]
                );
            }
        }

        // Mixed-axis discrete gradient counterpart on the same anisotropic [3, 2, 2] grid:
        // adding a tiny z-varying gradient `uz = [0, t * 2^-119, 0]` (`t = (-1)^z`) activates the
        // large `h_z = 2^60` spacing and routes to curl reconstruction first. Checking `curl_div_max`
        // against `orig_div_max` and retrying potential subtraction must still remove the exact
        // discrete gradient with near-zero divergence instead of installing 4.69e13 divergence.
        let mut u_mixed = vec![[0.0; 3]; 12];
        for (site, slot) in u_mixed.iter_mut().enumerate() {
            let [x, y, z] = model.induction().coordinates(site).unwrap();
            let s = if y == 0 { 1.0 } else { -1.0 };
            let t = if z == 0 { 1.0 } else { -1.0 };
            let ux_row = [s * a, t, -t];
            let uy_row = [-0.5 * s * a, 0.0, 0.5 * s * a];
            let uz_row = [0.0, t * 2.0_f64.powi(-119), 0.0];
            *slot = [ux_row[x], uy_row[x], uz_row[x]];
        }
        let div_mixed = ws
            .project_velocity_in_place(&model, &mut u_mixed, &mut budget)
            .unwrap();
        assert!(div_mixed < 1e-12, "mixed-axis gradient div = {div_mixed:e}");
        for (site, (got, exp)) in u_mixed.iter().zip(u_exp.iter()).enumerate() {
            for comp in 0..3 {
                assert!(
                    (got[comp] - exp[comp]).abs() <= 1e-12 * exp[comp].abs().max(1.0),
                    "mixed-axis gradient site {site} comp {comp}: got {:e} vs {:e}",
                    got[comp],
                    exp[comp]
                );
            }
        }
    }

    #[test]
    fn three_scale_stationary_equilibrium_refines_combined_divergence_exactly() {
        // On unit [4, 2, 1] with unit density/permeability, guide [0, 0, 1], and three-scale
        // bz = (-1)^y * [2^200, 1, 2^100, -1], the two large scales consume both 53-bit words
        // at odd x sites. Joint uncompressed combined-divergence refinement across Lorentz and
        // pressure terms must recover the exact stationary pressure `p = -bz` in 0 iterations.
        let model = uniform_model(
            [4, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let bz_row = [2.0_f64.powi(200), 1.0, 2.0_f64.powi(100), -1.0];
        let b: Vec<[f64; 3]> = (0..8)
            .map(|site| {
                let [x, y, _] = model.induction().coordinates(site).unwrap();
                let sy = if y == 0 { 1.0 } else { -1.0 };
                [0.0, 0.0, sy * bz_row[x]]
            })
            .collect();
        let p_exp: Vec<f64> = b.iter().map(|row| -row[2]).collect();
        let (mut state, mut ws, mut budget) = make_runner(Arc::clone(&model), vec![[0.0; 3]; 8], b);
        let receipt = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(receipt.iterations, 0);
        assert!(
            receipt.max_velocity_residual < 1e-12,
            "three-scale vel residual = {:e}",
            receipt.max_velocity_residual
        );
        assert_eq!(
            state.pressure(),
            p_exp.as_slice(),
            "three-scale stationary pressure must match -bz bit-exactly"
        );
    }

    #[test]
    fn three_scale_curl_refinement_preserves_exact_zero_component() {
        // On unit [2, 2, 1] with A = 2^180, B = 2^120, C = 2^60 and rows
        // [[A, 4A, 0], [B, -3B, 0], [A, -C, 0], [C, 0, 0]], keeping `u_perp` separate from
        // `line_mean` during curl refinement avoids 3-scale compression loss and preserves exact
        // `ux == 0.0` at site 0 instead of injecting `-C / 16`.
        let a = 2.0_f64.powi(180);
        let b = 2.0_f64.powi(120);
        let c = 2.0_f64.powi(60);
        let model = uniform_model([2, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![
            [a, 4.0 * a, 0.0],
            [b, -3.0 * b, 0.0],
            [a, -c, 0.0],
            [c, 0.0, 0.0],
        ];
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        // Exact binary64-rounded projection has uy rounded to multiples of 0.5*A, leaving the
        // irreducible binary64 rounding floor 0.5*B (= 2^-61 * A) in exact divergence.
        assert_eq!(div, 0.5 * b, "three-scale curl projection div = {div:e}");
        assert_eq!(
            u[0],
            [0.0, 2.5 * a, 0.0],
            "site 0 ux must remain identically zero"
        );
        assert_eq!(u[1], [a, -0.5 * a, 0.0], "site 1");
        assert_eq!(u[2], [a, 1.5 * a, 0.0], "site 2");
        assert_eq!(u[3], [-0.5 * b, 0.5 * a, 0.0], "site 3");

        // Companion four-cell three-scale case where `u_perp` itself spans three scales
        // `-(A + B)/2 + C` while `line_mean` cancels `(A + B)/2` at site 0: retaining multi-layer
        // `u_perp` refinements without compressing into two words before adding `line_mean` must
        // preserve `u[0][0] == C` instead of dropping `C` to `0.0`.
        let mut u2 = vec![
            [a, -8.0 * c, 0.0],
            [b, 0.0, 0.0],
            [5.0 * a, 0.0, 0.0],
            [-3.0 * b, 0.0, 0.0],
        ];
        let div2 = ws
            .project_velocity_in_place(&model, &mut u2, &mut budget)
            .unwrap();
        assert_eq!(div2, c, "three-scale u_perp refinement div = {div2:e}");
        assert_eq!(u2[0], [c, 0.5 * a, 0.0], "site 0 ux must preserve C");
        assert_eq!(u2[1], [a, -0.5 * a, 0.0], "site 1");
        assert_eq!(u2[2], [3.0 * a, -0.5 * a, 0.0], "site 2");
        assert_eq!(u2[3], [2.0 * a, 0.5 * a, 0.0], "site 3");

        // Workspace reuse after populating extra refinement layers must meter every full-grid
        // pass (including resetting `u_perp_extra_head` inside the billed `refine == 0` pass)
        // and fail atomically at one credit short.
        let mut probe_u = vec![
            [a, 4.0 * a, 0.0],
            [b, -3.0 * b, 0.0],
            [a, -c, 0.0],
            [c, 0.0, 0.0],
        ];
        let mut measure_budget = HallCtBudget::new(100_000);
        ws.project_velocity_in_place(&model, &mut probe_u, &mut measure_budget)
            .unwrap();
        let exact_reuse_cost = measure_budget.spent();
        assert!(exact_reuse_cost > 0);

        // Re-populate extra layers on `ws`, then test one-credit-short refusal and exact-budget
        // acceptance on the reused workspace.
        let mut repop = vec![
            [a, -8.0 * c, 0.0],
            [b, 0.0, 0.0],
            [5.0 * a, 0.0, 0.0],
            [-3.0 * b, 0.0, 0.0],
        ];
        ws.project_velocity_in_place(&model, &mut repop, &mut budget)
            .unwrap();

        let original_probe = vec![
            [a, 4.0 * a, 0.0],
            [b, -3.0 * b, 0.0],
            [a, -c, 0.0],
            [c, 0.0, 0.0],
        ];
        let mut short_u = original_probe.clone();
        let mut short_budget = HallCtBudget::new(exact_reuse_cost - 1);
        let err = ws
            .project_velocity_in_place(&model, &mut short_u, &mut short_budget)
            .unwrap_err();
        assert!(
            matches!(
                err,
                CoupledHallError::Induction(HallCtError::BudgetExhausted { .. })
            ),
            "expected BudgetExhausted at one credit short, got {err:?}"
        );
        assert_eq!(
            short_u, original_probe,
            "one-credit-short reuse failure must leave velocity unchanged"
        );

        let mut exact_u = original_probe;
        let mut exact_budget = HallCtBudget::new(exact_reuse_cost);
        let div_reuse = ws
            .project_velocity_in_place(&model, &mut exact_u, &mut exact_budget)
            .unwrap();
        assert_eq!(div_reuse, 0.5 * b);
        assert_eq!(exact_budget.remaining(), 0);
        assert_eq!(exact_u, probe_u);
    }

    #[test]
    fn inconclusive_potential_projection_falls_back_to_curl_reconstruction() {
        // On unit [4, 2, 1] with B = 2^-60, C = 2^-120, ux = [2, 0, 2, 0, C, 2B, 0, 0],
        // uy = [-B, B, 0, 0, 1, -1, 1, -1], and uz = 0, slab subtraction leaves a three-scale
        // x-difference 1 + B - C at site 4 whose compressed center cancels against y, making the
        // first potential solve inconclusive. Returning Ok(None) lets curl reconstruction succeed
        // cleanly on this finite field instead of aborting with NonFinite.
        let b = 2.0_f64.powi(-60);
        let c = 2.0_f64.powi(-120);
        let model = uniform_model([4, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![
            [2.0, -b, 0.0],
            [0.0, b, 0.0],
            [2.0, 0.0, 0.0],
            [0.0, 0.0, 0.0],
            [c, 1.0, 0.0],
            [2.0 * b, -1.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert!(div < 1e-12, "fallback curl projection div = {div:e}");
    }

    #[test]
    fn mixed_scale_two_mode_anisotropic_projection_preserves_small_xz_component() {
        // On [2, 2, 2] with spacing [1, 1, 2^-20], sxy = (-1)^(x+y), sxz = (-1)^(x+z), and
        // u = [2^160 * sxy, -(2^157 + 2^105) * sxy, sxz], the two large xy potential terms occupy
        // both precision words so the remaining xz divergence disappears into `max_total_err`.
        // Refusing to clear `dropped_mode` when `peak_p` is absent with nonzero `max_total_err`
        // falls back to curl reconstruction and recovers exact `uz = sxz / (1 + 2^40)`.
        let hz = 2.0_f64.powi(-20);
        let model = uniform_model([2, 2, 2], [1.0, 1.0, hz], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let a_x = 2.0_f64.powi(160);
        let a_y = 2.0_f64.powi(157) + 2.0_f64.powi(105);
        let mut u = vec![[0.0; 3]; 8];
        for (site, slot) in u.iter_mut().enumerate() {
            let [x, y, z] = model.induction().coordinates(site).unwrap();
            let sxy = if (x + y) % 2 == 0 { 1.0 } else { -1.0 };
            let sxz = if (x + z) % 2 == 0 { 1.0 } else { -1.0 };
            *slot = [a_x * sxy, -a_y * sxy, sxz];
        }
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert!(div < 1e-12 * a_x, "two-mode anisotropic div = {div:e}");
        let expected_uz_amp = 1.0 / (1.0 + 2.0_f64.powi(40));
        for (site, row) in u.iter().enumerate() {
            let [x, _, z] = model.induction().coordinates(site).unwrap();
            let sxz = if (x + z) % 2 == 0 { 1.0 } else { -1.0 };
            let expected_uz = sxz * expected_uz_amp;
            assert!(
                (row[2] - expected_uz).abs() <= 1e-12 * expected_uz_amp,
                "site {site} uz: got {:e} vs {:e}",
                row[2],
                expected_uz
            );
        }
    }

    #[test]
    fn longitudinal_stripping_preserves_exact_mean_through_potential_projection() {
        // On unit [2, 4, 1] with A = 2^54, ux = [2A, 2] repeated across y,
        // uy = (-1)^x * [0, -3A, 0, 3A] indexed by y, and uz = 0, ux is constant across every
        // transverse slab with exact mean A + 1. Keeping the undivided line sum unrounded until
        // combining with the potential correction `-A` at (0, 0) must recover exact `ux = 1.0`
        // instead of rounding `A + 1` to `A` and publishing `0.0`.
        let a = 2.0_f64.powi(54);
        let model = uniform_model([2, 4, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let uy_col = [0.0, -3.0 * a, 0.0, 3.0 * a];
        let mut u = vec![[0.0; 3]; 8];
        for (site, slot) in u.iter_mut().enumerate() {
            let [x, y, _] = model.induction().coordinates(site).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let ux = if x == 0 { 2.0 * a } else { 2.0 };
            *slot = [ux, sx * uy_col[y], 0.0];
        }
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert_eq!(div, 1.0, "stripped longitudinal potential div = {div:e}");
        // Exact mean A + 1 plus grad_x(psi) = (-1)^x * [-A, +A, +A, -A]:
        // sites (0,0), (1,1), (1,2), (0,3) preserve exact 1.0; the other four round to 2A.
        assert_eq!(u[0][0], 1.0, "site (0,0) ux must preserve exact 1.0");
        assert_eq!(u[1][0], 2.0 * a, "site (1,0) ux");
        assert_eq!(u[2][0], 2.0 * a, "site (0,1) ux");
        assert_eq!(u[3][0], 1.0, "site (1,1) ux must preserve exact 1.0");
        assert_eq!(u[4][0], 2.0 * a, "site (0,2) ux");
        assert_eq!(u[5][0], 1.0, "site (1,2) ux must preserve exact 1.0");
        assert_eq!(u[6][0], 1.0, "site (0,3) ux must preserve exact 1.0");
        assert_eq!(u[7][0], 2.0 * a, "site (1,3) ux");
        // Verify projected uy = (-1)^x * [0, -2A, 0, 2A].
        let uy_exp = [0.0, -2.0 * a, 0.0, 2.0 * a];
        for (site, row) in u.iter().enumerate() {
            let [x, y, _] = model.induction().coordinates(site).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            assert_eq!(row[1], sx * uy_exp[y], "site {site} uy");
            assert_eq!(row[2], 0.0, "site {site} uz");
        }
    }

    #[test]
    fn three_scale_global_mean_potential_projection_preserves_exact_zero_component() {
        // On unit [2, 2, 1] with A = 2^160, B = 2^80, and rows
        // [(A, -1.5A, 0), (B, 1.5A, 0), (1, 0, 0), (1, -5B, 0)], the exact x global sum is
        // A + B + 2 (three scales). Retaining the full global-sum expansion through the cleared
        // final combination preserves exact `ux[1] == 0.0` and zero divergence instead of losing
        // the `1/2` term and producing `ux[1] == -0.5` with divergence `0.5`.
        let a = 2.0_f64.powi(160);
        let b = 2.0_f64.powi(80);
        let model = uniform_model([2, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![
            [a, -1.5 * a, 0.0],
            [b, 1.5 * a, 0.0],
            [1.0, 0.0, 0.0],
            [1.0, -5.0 * b, 0.0],
        ];
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert_eq!(div, 0.0, "three-scale global mean div = {div:e}");
        assert_eq!(u[1][0], 0.0, "site 1 ux must be identically zero");
    }

    #[test]
    fn non_dyadic_permeability_mixed_scale_equilibrium_recovers_exact_pressure() {
        // On unit [2, 2, 1] with guide [0, 0, 1], rho = 1, mu = 3, zero viscosity/Hall/resistivity,
        // zero velocity, and bz = [3A, -3A, 3, -3] for A = 2^200, the exact stationary pressure is
        // [-A, A, -1, 1]. Clearing the common denominator `2 * mu * V^3 * dt` before combining
        // Lorentz and pressure divergences prevents `1/3` division error from masking the +-1
        // pressure mode at both dt = 2^-200 and dt = 1.0.
        let a = 2.0_f64.powi(200);
        let model = uniform_model(
            [2, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            1.0,
            3.0,
            0.0,
            0.0,
            0.0,
        );
        let b = vec![
            [0.0, 0.0, 3.0 * a],
            [0.0, 0.0, -3.0 * a],
            [0.0, 0.0, 3.0],
            [0.0, 0.0, -3.0],
        ];
        let expected_p = [-a, a, -1.0, 1.0];
        for dt in [2.0_f64.powi(-200), 1.0] {
            let (mut state, mut ws, mut budget) =
                make_runner(Arc::clone(&model), vec![[0.0; 3]; 4], b.clone());
            let receipt = state
                .advance(dt, default_limits(), &mut ws, &mut budget)
                .unwrap();
            assert_eq!(receipt.iterations, 0, "dt = {dt:e}");
            assert!(
                receipt.max_velocity_residual < 1e-12,
                "dt = {dt:e} vel residual = {:e}",
                receipt.max_velocity_residual
            );
            assert_eq!(
                state.pressure(),
                &expected_p,
                "dt = {dt:e} permeability-3 mixed-scale pressure must match [-A, A, -1, 1]"
            );
        }
    }

    #[test]
    fn radix3_cleared_denominator_curl_preserves_zero_transverse_velocity_and_divergence() {
        // On unit [3, 2, 1] with A = 2^240, ux rows [A, 0, 0] and [2A, A, A], and uy = uz = 0,
        // the exact line means A/3 and 4A/3 differ by A, matching u_pos - u_neg = A at every x so
        // the exact fluctuating curl is identically zero. Clearing the line-length denominator
        // before combining raw faces and line sums must leave exact constant row means, zero
        // transverse velocity uy, and zero divergence.
        let a = 2.0_f64.powi(240);
        let model = uniform_model([3, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u = vec![
            [a, 0.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, 0.0, 0.0],
            [2.0 * a, 0.0, 0.0],
            [a, 0.0, 0.0],
            [a, 0.0, 0.0],
        ];
        let div = ws
            .project_velocity_in_place(&model, &mut u, &mut budget)
            .unwrap();
        assert_eq!(div, 0.0, "radix-3 cleared-denominator div = {div:e}");
        for (site, row) in u.iter().enumerate() {
            let [_, y, _] = model.induction().coordinates(site).unwrap();
            let expected_ux = if y == 0 { a / 3.0 } else { (4.0 * a) / 3.0 };
            assert_eq!(row[0], expected_ux, "site {site} ux");
            assert_eq!(row[1], 0.0, "site {site} uy must stay identically zero");
            assert_eq!(row[2], 0.0, "site {site} uz must stay identically zero");
        }
    }

    #[test]
    fn provisional_viscous_dissipation_overflow_continues_to_representable_midpoint_endpoint() {
        // On [2, 1, 1] with spacing [1, 2^50, 2^50], rho = 2^1022, mu = 1, nu = 0.5, dt = 1,
        // and uy = [2^-50, -2^-50], the initial iterate has velocity residual 2^-49 (< 1e-12)
        // with overflowing provisional dissipation 2^1024, while the exact midpoint endpoint is
        // u1 = 0 with representable dissipation 2^1022 and zero balance defect. Both 1e-12 and
        // 1e-16 residual tolerances must converge cleanly to u1 = 0.
        let model = uniform_model(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(50), 2.0_f64.powi(50)],
            [0.0; 3],
            2.0_f64.powi(1022),
            1.0,
            0.5,
            0.0,
            0.0,
        );
        let u0 = vec![
            [0.0, 2.0_f64.powi(-50), 0.0],
            [0.0, -2.0_f64.powi(-50), 0.0],
        ];
        for vel_tol in [1e-12, 1e-16] {
            let mut limits = default_limits();
            limits.velocity_residual = vel_tol;
            let (mut state, mut ws, mut budget) =
                make_runner(Arc::clone(&model), u0.clone(), vec![[0.0; 3]; 2]);
            let receipt = state.advance(1.0, limits, &mut ws, &mut budget).unwrap();
            assert_eq!(
                state.velocity(),
                &[[0.0; 3]; 2],
                "vel_tol = {vel_tol:e} must reach exact midpoint u1 = 0"
            );
            assert_eq!(
                receipt.energy.viscous_dissipation,
                2.0_f64.powi(1022),
                "vel_tol = {vel_tol:e} exact viscous dissipation"
            );
            assert_eq!(
                receipt.energy.total_energy_defect, 0.0,
                "vel_tol = {vel_tol:e} zero energy defect"
            );
        }
    }

    #[test]
    fn stationary_quarter_wave_equilibrium_recovers_exact_pressure_at_both_timesteps() {
        // On [4, 1, 1] with unit spacing/rho/mu, guide [0, 1, 0], and by = [2^200, -2^200, 0, 0],
        // exact stationary pressure is -by. Exact quarter-wave Laplacian eigenvalue `s2 = 2` must
        // recover p = [-2^200, 2^200, 0, 0] bit-exactly at both dt = 2^-200 and dt = 1.
        let a = 2.0_f64.powi(200);
        let m4 = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b4 = vec![[0.0, a, 0.0], [0.0, -a, 0.0], [0.0; 3], [0.0; 3]];
        let p4_exp = [-a, a, 0.0, 0.0];
        for dt in [2.0_f64.powi(-200), 1.0] {
            let (mut st, mut ws, mut budget) =
                make_runner(Arc::clone(&m4), vec![[0.0; 3]; 4], b4.clone());
            let receipt = st
                .advance(dt, default_limits(), &mut ws, &mut budget)
                .unwrap();
            assert!(
                receipt.max_velocity_residual < 1e-12,
                "radix-4 dt = {dt:e} vel residual = {:e}",
                receipt.max_velocity_residual
            );
            assert_eq!(
                st.pressure(),
                p4_exp.as_slice(),
                "radix-4 dt = {dt:e} pressure"
            );
        }

        // Irrational-radix [5, 1, 1] counterpart: adaptive pressure refinement must also drive
        // the zero cells below 1e-12 instead of stalling at 2^38 Pa after 3 passes.
        let m5 = uniform_model(
            [5, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b5 = vec![[0.0, a, 0.0], [0.0, -a, 0.0], [0.0; 3], [0.0; 3], [0.0; 3]];
        let p5_exp = [-a, a, 0.0, 0.0, 0.0];
        for dt in [2.0_f64.powi(-200), 1.0] {
            let (mut st, mut ws, mut budget) =
                make_runner(Arc::clone(&m5), vec![[0.0; 3]; 5], b5.clone());
            let receipt = st
                .advance(dt, default_limits(), &mut ws, &mut budget)
                .unwrap();
            assert!(
                receipt.max_velocity_residual < 1e-12,
                "radix-5 dt = {dt:e} vel residual = {:e}",
                receipt.max_velocity_residual
            );
            for (site, (&got, &exp)) in st.pressure().iter().zip(p5_exp.iter()).enumerate() {
                assert!(
                    (got - exp).abs() <= 1e-12 * exp.abs().max(1.0),
                    "radix-5 dt = {dt:e} site {site}: got {got:e} vs {exp:e}"
                );
            }
        }
    }

    #[test]
    fn spectral_preconditioner_handles_overflowing_k_squared_with_tiny_viscosity() {
        let sub = 2.0_f64.powi(-512) * 2.0_f64.powi(-512);
        let model = uniform_model(
            [2, 1, 1],
            [2.0_f64.powi(-512), 1.0, 1.0],
            [0.0; 3],
            1.0,
            1.0,
            sub,
            0.0,
            0.0,
        );
        let (mut state, mut ws, mut budget) = make_runner(
            model,
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[0.0; 3]; 2],
        );
        let r = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(r.iterations, 1);
        assert!((state.velocity()[0][1] + 1.0 / 3.0).abs() < 1e-14);
        assert!((state.velocity()[1][1] - 1.0 / 3.0).abs() < 1e-14);
    }

    #[test]
    fn signed_hall_alfven_circular_wave_matches_analytic_branch_rotation() {
        let (nz, hz, guide_z, hall_coeff, dt) = (8usize, 0.5, 1.0, 0.4, 0.05);
        let model = uniform_model(
            [1, 1, nz],
            [1.0, 1.0, hz],
            [0.0, 0.0, guide_z],
            1.0,
            1.0,
            0.0,
            hall_coeff,
            0.0,
        );
        let theta = TAU / (nz as f64);
        let kz = 2.0 * (0.5 * theta).sin() / hz;
        let cz = (0.5 * theta).cos();
        let omega_a = guide_z * cz * kz;
        let omega_w = kz * (hall_coeff * guide_z * cz * kz) * cz;
        let disc = (omega_w * omega_w + 4.0 * omega_a * omega_a).sqrt();
        let (omega_fast, omega_slow) = (0.5 * (omega_w + disc), 0.5 * (disc - omega_w));
        let amp_b = 1e-5;
        for (signed_omega, label) in [(-omega_fast, "whistler"), (omega_slow, "ion-cyclotron")] {
            let amp_u = -amp_b * (omega_a / signed_omega);
            let mut velocity = vec![[0.0; 3]; nz];
            let mut flux = vec![model.guide_flux(); nz];
            for z in 0..nz {
                let ph = theta * (z as f64);
                flux[z][0] += amp_b * hz * ph.cos();
                flux[z][1] += amp_b * hz * ph.sin();
                velocity[z][0] = amp_u * ph.cos();
                velocity[z][1] = amp_u * ph.sin();
            }
            let mut state =
                CoupledHallState::new(Arc::clone(&model), velocity, flux, 0.0, 1e-12, 1e-12)
                    .unwrap();
            let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
            let mut budget = HallCtBudget::new(10_000_000);
            let phi_step = 2.0 * (0.5 * dt * signed_omega).atan();
            for step in 1..=4 {
                let receipt = state
                    .advance(dt, default_limits(), &mut ws, &mut budget)
                    .unwrap();
                assert!(receipt.energy.total_energy_defect < 1e-13);
                let phi_t = (step as f64) * phi_step;
                let (bx0, by0) = (state.flux()[0][0] / hz, state.flux()[0][1] / hz);
                assert!(
                    (bx0 - amp_b * (-phi_t).cos()).abs() < 1e-10
                        && (by0 - amp_b * (-phi_t).sin()).abs() < 1e-10,
                    "{label} step {step}: ({bx0:e}, {by0:e})"
                );
            }
        }
    }

    #[test]
    fn pressure_overflow_returns_nonfinite_without_panicking_or_mutating_state() {
        let model = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0, 2.0_f64.powi(1000), 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let u0 = vec![[0.0; 3]; 2];
        let b0 = vec![[0.0, 2.0_f64.powi(30), 0.0], [0.0, 0.0, 0.0]];
        let (mut state, mut ws, mut budget) = make_runner(model, u0.clone(), b0.clone());
        assert!(matches!(
            state.advance(1.0, default_limits(), &mut ws, &mut budget),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((state.step(), state.time()), (0, 0.0));
        assert_eq!(
            (state.velocity(), state.flux()),
            (u0.as_slice(), b0.as_slice())
        );
    }

    #[test]
    fn subnormal_dt_stationary_pressure_balance_recovers_exact_pressure() {
        let model = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let (mut state, mut ws, mut budget) = make_runner(
            model,
            vec![[0.0; 3]; 2],
            vec![[0.0, 1.125, 0.0], [0.0, 0.875, 0.0]],
        );
        let r = state
            .advance(f64::from_bits(1), zero_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(
            (r.iterations, state.pressure()),
            (0, [-0.125, 0.125].as_slice())
        );
    }

    #[test]
    fn large_dt_schur_complement_does_not_overflow_unexcited_modes() {
        let nyq = vec![
            [0.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let mut relaxed = default_limits();
        relaxed.velocity_residual = 2.0;

        let m1 = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [1.0, 0.0, 0.0],
            1.0,
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let gf1 = vec![m1.guide_flux(); 4];
        let (mut s1, mut w1, mut b1) = make_runner(m1, nyq.clone(), gf1);
        let r1 = s1
            .advance(2.0_f64.powi(600), relaxed, &mut w1, &mut b1)
            .unwrap();
        assert_eq!((r1.iterations, s1.velocity()[0][1]), (1, -1.0));

        let m2 = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [1.0, 0.0, 0.0],
            1.0,
            1.0,
            2.0_f64.powi(-600),
            0.0,
            0.0,
        );
        let gf2 = vec![m2.guide_flux(); 4];
        let (mut s2, mut w2, mut b2) = make_runner(m2, nyq, gf2);
        let r2 = s2
            .advance(2.0_f64.powi(600), default_limits(), &mut w2, &mut b2)
            .unwrap();
        assert_eq!(r2.iterations, 1);
        assert!((s2.velocity()[0][1] + 1.0 / 3.0).abs() < 1e-14);

        let m3 = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [1.0, 0.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let gf3 = vec![m3.guide_flux(); 4];
        let u_alf = vec![
            [0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let (mut s3, mut w3, mut b3) = make_runner(m3, u_alf, gf3);
        let r3 = s3
            .advance(2.0_f64.powi(600), relaxed, &mut w3, &mut b3)
            .unwrap();
        assert_eq!(r3.iterations, 1);
        assert!((s3.velocity()[1][1] + 1.0).abs() < 1e-12);
    }

    #[test]
    fn stationary_pressure_near_f64_max_recovers_finite_pressure_despite_large_fft_mode() {
        let big = 2.0_f64.powi(1023);
        let model = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0, big, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let (mut state, mut ws, mut budget) = make_runner(
            model,
            vec![[0.0; 3]; 2],
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
        );
        let r = state
            .advance(0.25, zero_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(
            (r.iterations, state.pressure()),
            (0, [-big, big].as_slice())
        );
    }

    #[test]
    fn stationary_hall_enabled_state_defers_overflowing_guide_product() {
        let model = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            2.0_f64.powi(1023),
            0.0,
        );
        let (mut state, mut ws, mut budget) =
            make_runner(model, vec![[0.0; 3]; 2], vec![[2.0, 0.0, 0.0]; 2]);
        let r = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!((r.iterations, r.energy.total_energy_defect), (0, 0.0));

        // Nonstationary viscous update on the same overflowing-guide fixture (Nyquist Hall = 0).
        let model_v = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0; 3],
            1.0,
            1.0,
            0.5,
            2.0_f64.powi(1023),
            0.0,
        );
        let (mut sv, mut wv, mut bv) = make_runner(
            model_v,
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[2.0, 0.0, 0.0]; 2],
        );
        let rv = sv.advance(1.0, default_limits(), &mut wv, &mut bv).unwrap();
        assert_eq!(rv.iterations, 1);
        assert!(sv.velocity()[0][1].abs() < 1e-14);
    }

    #[test]
    fn mixed_scale_pressure_and_extreme_energy_normalization_stay_accurate() {
        // Transverse residual 2^-698 must not erase longitudinal residual 2^-1799 during pressure solve.
        let model = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            2.0_f64.powi(1000),
            1.0,
            2.0_f64.powi(700),
            0.0,
            0.0,
        );
        let (mut s, mut w, mut b) = make_runner(
            model,
            vec![
                [0.0, 2.0_f64.powi(-600), 0.0],
                [0.0, -2.0_f64.powi(-600), 0.0],
            ],
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
        );
        s.advance(2.0_f64.powi(-800), default_limits(), &mut w, &mut b)
            .unwrap();
        assert_eq!(s.pressure(), &[-1.0, 1.0]);

        // Underflowing energy normalization factor a_u = 2^-1074 still converges to exact u = 0.
        let m_lo = uniform_model(
            [2, 1, 1],
            [1.0, 2.0_f64.powi(-537), 2.0_f64.powi(-537)],
            [0.0; 3],
            f64::from_bits(1),
            1.0,
            0.5,
            0.0,
            0.0,
        );
        let (mut sl, mut wl, mut bl) = make_runner(
            m_lo,
            vec![[0.0, 0.125, 0.0], [0.0, -0.125, 0.0]],
            vec![[0.0; 3]; 2],
        );
        let rl = sl.advance(1.0, default_limits(), &mut wl, &mut bl).unwrap();
        assert_eq!(rl.iterations, 1);
        assert!(sl.velocity()[0][1].abs() < 1e-14);

        // Overflowing energy-normalization product a_u * res_u (a_u = 2^300, res_u = 2^1002 =>
        // a_u * res_u = 2^1302 > f64::MAX while E_kin = 2^1000 fits in f64) converges in 1 step.
        let m_hi = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0; 3],
            2.0_f64.powi(600),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let u_hi = 2.0_f64.powi(200);
        let (mut sh, mut wh, mut bh) = make_runner(
            m_hi,
            vec![[0.0, u_hi, 0.0], [0.0, -u_hi, 0.0]],
            vec![[0.0; 3]; 2],
        );
        let mut lim_hi = default_limits();
        lim_hi.velocity_residual = 2.0 * u_hi;
        let rh = sh
            .advance(2.0_f64.powi(800), lim_hi, &mut wh, &mut bh)
            .unwrap();
        assert_eq!((rh.iterations, sh.velocity()[0][1]), (1, -u_hi));

        // Independent (res_u, res_b) FFT scaling prevents huge velocity residual (2^652) from
        // erasing magnetic residual (2^-649) so b converges to exact 0.
        let m_mix = uniform_model(
            [2, 1, 1],
            [1.0, 1.0, 2.0_f64.powi(500)],
            [0.0; 3],
            2.0_f64.powi(800),
            2.0_f64.powi(800),
            2.0_f64.powi(200),
            0.0,
            0.5,
        );
        let u_mix = 2.0_f64.powi(-200);
        let (mut sm, mut wm, mut bm) = make_runner(
            m_mix,
            vec![[0.0, u_mix, 0.0], [0.0, -u_mix, 0.0]],
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
        );
        let mut lim_mix = default_limits();
        lim_mix.velocity_residual = 2.0 * u_mix;
        let rm = sm.advance(1.0, lim_mix, &mut wm, &mut bm).unwrap();
        assert_eq!(rm.iterations, 1);
        assert!(sm.flux()[0][1].abs() < 1e-14);
        assert_eq!(sm.velocity()[0][1], -u_mix);

        // Velocity projection preserves uniform subnormal and near-MAX finite fields exactly.
        let m_proj = uniform_model([5, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut wp = CoupledHallWorkspace::for_model(&m_proj).unwrap();
        let mut bp = HallCtBudget::new(1_000_000);
        for val in [f64::from_bits(1), f64::MAX / 2.0] {
            let mut u_uni = vec![[0.0, val, 0.0]; 5];
            let div = wp
                .project_velocity_in_place(&m_proj, &mut u_uni, &mut bp)
                .unwrap();
            assert_eq!(div, 0.0);
            for row in &u_uni {
                assert_eq!((row[0], row[2]), (0.0, 0.0));
                assert!((row[1] - val).abs() <= val * 1e-15);
            }
        }

        // Mixed-exponent velocity projection: alternating +-2^1000 in x must not erase
        // divergence-free uniform 2^-80 in y.
        let m_mx = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut wx = CoupledHallWorkspace::for_model(&m_mx).unwrap();
        let mut u_mx = vec![
            [2.0_f64.powi(1000), 2.0_f64.powi(-80), 0.0],
            [-2.0_f64.powi(1000), 2.0_f64.powi(-80), 0.0],
        ];
        let div_mx = wx
            .project_velocity_in_place(&m_mx, &mut u_mx, &mut bp)
            .unwrap();
        assert_eq!(div_mx, 0.0);
        assert_eq!(
            u_mx,
            vec![[0.0, 2.0_f64.powi(-80), 0.0], [0.0, 2.0_f64.powi(-80), 0.0]]
        );

        // Anisotropic [2,2,1] stationary equilibrium with spacing [2^-20, 2^20, 1]:
        // per-axis divergence transform recovers exact [-2, 0, 0, 2] Pa with zero flow.
        let m_aniso = uniform_model(
            [2, 2, 1],
            [2.0_f64.powi(-20), 2.0_f64.powi(20), 1.0],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let (mut sa, mut wa, mut ba) = make_runner(
            m_aniso,
            vec![[0.0; 3]; 4],
            vec![
                [0.0, 0.0, 3.0],
                [0.0, 0.0, 1.0],
                [0.0, 0.0, 1.0],
                [0.0, 0.0, -1.0],
            ],
        );
        let ra = sa
            .advance(1.0 / 16.0, zero_limits(), &mut wa, &mut ba)
            .unwrap();
        assert_eq!(ra.iterations, 0);
        assert_eq!(sa.pressure(), &[-2.0, 0.0, 0.0, 2.0]);
        assert_eq!(sa.velocity(), &[[0.0; 3]; 4]);

        // Anisotropic [3,2,1] stationary equilibrium (non-power-of-two x axis, spacing [1,2^30,1]):
        // excluding q[a] == 0 directional divergence modes prevents ~5.33 Pa leakage into mode (0,1,0).
        let scale = 2.0_f64.powi(30);
        let m_321 = uniform_model(
            [3, 2, 1],
            [1.0, scale, 1.0],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let bz_vals = [1.0, 0.0, 2.0_f64.powi(-54), 0.0, 0.0, 0.0];
        let b_321: Vec<[f64; 3]> = bz_vals.iter().map(|&v| [0.0, 0.0, scale * v]).collect();
        let (mut s321, mut w321, mut b321) = make_runner(m_321, vec![[0.0; 3]; 6], b_321);
        let r321 = s321
            .advance(2.0_f64.powi(-20), default_limits(), &mut w321, &mut b321)
            .unwrap();
        assert_eq!(r321.iterations, 0);
        let mean_bz: f64 = bz_vals.iter().sum::<f64>() / 6.0;
        for (p, &bz) in s321.pressure().iter().zip(bz_vals.iter()) {
            let expected_p = -(bz - mean_bz);
            assert!(
                (p - expected_p).abs() < 1e-12,
                "pressure {p} vs exact equilibrium {expected_p}"
            );
        }

        // Anisotropic [2,2,1] checkerboard velocity projection preserves 2^-60 diagonal x component
        // and achieves exact zero divergence instead of leaving 2^-29 divergence.
        let m_chk = uniform_model(
            [2, 2, 1],
            [1.0, scale, 1.0],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_chk = CoupledHallWorkspace::for_model(&m_chk).unwrap();
        let mut u_chk = vec![
            [1.0, 0.0, 0.0],
            [-1.0, 0.0, 0.0],
            [-1.0, 0.0, 0.0],
            [1.0, 0.0, 0.0],
        ];
        let div_chk = w_chk
            .project_velocity_in_place(&m_chk, &mut u_chk, &mut bp)
            .unwrap();
        assert!(div_chk < 1e-40, "checkerboard div = {div_chk:e}");
        assert!((u_chk[0][0] - 2.0_f64.powi(-60)).abs() < 1e-30);
        assert!((u_chk[0][1] + 2.0_f64.powi(-30)).abs() < 1e-20);

        // Radix-5 DC cancellation: [2^60, 5, -2^60, -5, 0] has exact mean 0 and exact projection 0.
        let mut u_dc = vec![
            [2.0_f64.powi(60), 0.0, 0.0],
            [5.0, 0.0, 0.0],
            [-2.0_f64.powi(60), 0.0, 0.0],
            [-5.0, 0.0, 0.0],
            [0.0, 0.0, 0.0],
        ];
        let div_dc = wp
            .project_velocity_in_place(&m_proj, &mut u_dc, &mut bp)
            .unwrap();
        assert_eq!(div_dc, 0.0);
        assert_eq!(u_dc, vec![[0.0; 3]; 5]);

        // Two-site subnormal recombination: [[1, s, 0], [-1, 0, 0]] with s = 2^-1074 has mean
        // s/2 and AC +-s/2 which must stay scaled until recombined to recover [[0, s, 0], [0, 0, 0]].
        let s_min = f64::from_bits(1);
        let mut u_sub = vec![[1.0, s_min, 0.0], [-1.0, 0.0, 0.0]];
        let div_sub = wx
            .project_velocity_in_place(&m_mx, &mut u_sub, &mut bp)
            .unwrap();
        assert_eq!(div_sub, 0.0);
        assert_eq!(u_sub, vec![[0.0, s_min, 0.0], [0.0, 0.0, 0.0]]);

        // Mixed-scale divergence-free transverse field on [4,1,1] (both pure and with nonzero
        // x divergence) must preserve y = [2^60, 0, 1, 0] bit-identically with zero divergence.
        let m_411 = uniform_model([4, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_411 = CoupledHallWorkspace::for_model(&m_411).unwrap();
        let mut u_411 = vec![
            [0.0, 2.0_f64.powi(60), 0.0],
            [0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0],
        ];
        let orig_411 = u_411.clone();
        assert_eq!(
            w_411
                .project_velocity_in_place(&m_411, &mut u_411, &mut bp)
                .unwrap(),
            0.0
        );
        assert_eq!(u_411, orig_411);
        let mut u_411_div = vec![
            [1.0, 2.0_f64.powi(60), 0.0],
            [-1.0, 0.0, 0.0],
            [1.0, 1.0, 0.0],
            [-1.0, 0.0, 0.0],
        ];
        assert_eq!(
            w_411
                .project_velocity_in_place(&m_411, &mut u_411_div, &mut bp)
                .unwrap(),
            0.0
        );
        assert_eq!(u_411_div, orig_411);

        // Mixed-scale repeated-row transverse fields on [4,2,1] and prime [4,3,1]: directional
        // line means must isolate constant-along-y uy = [2^60, 0, 1, 0] bit-identically while
        // removing ux = [1, -1, 1, -1] to zero.
        for ny in [2_usize, 3] {
            let m_rep = uniform_model([4, ny, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
            let mut w_rep = CoupledHallWorkspace::for_model(&m_rep).unwrap();
            let mut u_rep = Vec::with_capacity(4 * ny);
            let mut expected = Vec::with_capacity(4 * ny);
            for _ in 0..ny {
                u_rep.extend_from_slice(&[
                    [1.0, 2.0_f64.powi(60), 0.0],
                    [-1.0, 0.0, 0.0],
                    [1.0, 1.0, 0.0],
                    [-1.0, 0.0, 0.0],
                ]);
                expected.extend_from_slice(&[
                    [0.0, 2.0_f64.powi(60), 0.0],
                    [0.0, 0.0, 0.0],
                    [0.0, 1.0, 0.0],
                    [0.0, 0.0, 0.0],
                ]);
            }
            let div_rep = w_rep
                .project_velocity_in_place(&m_rep, &mut u_rep, &mut bp)
                .unwrap();
            assert_eq!(div_rep, 0.0, "repeated-row [4,{ny},1] div = {div_rep:e}");
            assert_eq!(u_rep, expected, "repeated-row [4,{ny},1] corrupted uy");
        }

        // Mixed-scale circulation cancellation on [2,2,1]: exact physical-space curl must cancel
        // A = 2^60 before FFT so the solenoidal circulation (-0.25, 0.25, 0) survives intact.
        let m_221 = uniform_model([2, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_221 = CoupledHallWorkspace::for_model(&m_221).unwrap();
        let big_a = 2.0_f64.powi(60);
        let mut u_221 = vec![
            [big_a, big_a, 0.0],
            [-big_a, 0.0, 0.0],
            [1.0, -big_a, 0.0],
            [-1.0, 0.0, 0.0],
        ];
        let div_221 = w_221
            .project_velocity_in_place(&m_221, &mut u_221, &mut bp)
            .unwrap();
        assert_eq!(div_221, 0.0);
        assert_eq!(
            u_221,
            vec![
                [-0.25, 0.25, 0.0],
                [0.25, -0.25, 0.0],
                [0.25, -0.25, 0.0],
                [-0.25, 0.25, 0.0],
            ]
        );

        // Mixed-scale gradient + circulation on [4,2,1]: joint 4-pair dot_exact in the curl must
        // cancel A = 2^120 and B = 2^60 before compression so site 0 recovers (0.625, -0.125, 0).
        let m_421 = uniform_model([4, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_421 = CoupledHallWorkspace::for_model(&m_421).unwrap();
        let big_a120 = 2.0_f64.powi(120);
        let big_b60 = 2.0_f64.powi(60);
        let mut u_421 = vec![
            [1.0, big_a120, 0.0],
            [-big_a120, -big_b60, 0.0],
            [1.0, -big_b60, 0.0],
            [big_a120, big_a120, 0.0],
            [0.0, -big_a120, 0.0],
            [big_b60, big_b60, 0.0],
            [0.0, big_b60, 0.0],
            [-big_b60, -big_a120, 0.0],
        ];
        let div_421 = w_421
            .project_velocity_in_place(&m_421, &mut u_421, &mut bp)
            .unwrap();
        assert_eq!(div_421, 0.0);
        assert_eq!(u_421[0], [0.625, -0.125, 0.0]);

        // Mixed-scale curl-free field on [4,2,1]: raw-face curl(u) - curl(line_mean) must avoid
        // pre-compression loss so exact zero curl projects to ux = (B + 1)/4 and uy = uz = 0.
        let mut u_cf = vec![
            [big_a120, big_a120, 0.0],
            [-big_a120, 0.0, 0.0],
            [big_b60, 0.0, 0.0],
            [1.0, 0.0, 0.0],
            [0.0, -big_a120, 0.0],
            [0.0, 0.0, 0.0],
            [big_b60, 0.0, 0.0],
            [1.0, 0.0, 0.0],
        ];
        let div_cf = w_421
            .project_velocity_in_place(&m_421, &mut u_cf, &mut bp)
            .unwrap();
        assert_eq!(div_cf, 0.0);
        let expected_ux = (big_b60 + 1.0) / 4.0;
        assert_eq!(u_cf, vec![[expected_ux, 0.0, 0.0]; 8]);

        // Mixed-scale raw-plus-mean cancellation on [2,2,1]: joint 8-pair dot_exact must cancel
        // A = 2^120 and B = 2^60 across raw faces and line means so the exact projection
        // [(A-0.5, B+0.5, 0), (A+0.5, -0.5, 0), (0.5, B-0.5, 0), (-0.5, 0.5, 0)] rounds to
        // binary64 with (-0.5, 0.5, 0) intact at site 3 (and binary64 div = 1.0 from A+-0.5).
        let mut u_8pair = vec![
            [big_a120, big_b60, 0.0],
            [big_a120, -1.0, 0.0],
            [1.0, big_b60, 0.0],
            [-1.0, 1.0, 0.0],
        ];
        let div_8pair = w_221
            .project_velocity_in_place(&m_221, &mut u_8pair, &mut bp)
            .unwrap();
        assert_eq!(div_8pair, 1.0);
        assert_eq!(
            u_8pair,
            vec![
                [big_a120, big_b60, 0.0],
                [big_a120, -0.5, 0.0],
                [0.5, big_b60, 0.0],
                [-0.5, 0.5, 0.0],
            ]
        );

        // Solenoidal viscous checkerboard + weaker single-axis magnetic pressure on [2,2,1]:
        // transverse slab sums must cancel the checkerboard before FFT to recover [-1, 1, -1, 1] Pa.
        let m_slab = uniform_model(
            [2, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            2.0_f64.powi(60),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let u_slab: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_slab.induction().coordinates(s).unwrap();
                let sign = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [sign, -sign, 0.0]
            })
            .collect();
        let b_slab: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, _, _] = m_slab.induction().coordinates(s).unwrap();
                [0.0, 0.0, if x == 0 { 1.0 } else { -1.0 }]
            })
            .collect();
        let (mut s_slab, mut w_slab, mut b_slab_budget) = make_runner(m_slab, u_slab, b_slab);
        let r_slab = s_slab
            .advance(
                2.0_f64.powi(-120),
                default_limits(),
                &mut w_slab,
                &mut b_slab_budget,
            )
            .unwrap();
        assert!(r_slab.max_velocity_residual < 1e-12);
        let expected_p_slab = [-1.0, 1.0, -1.0, 1.0];
        for (got, exp) in s_slab.pressure().iter().zip(expected_p_slab.iter()) {
            assert!((got - exp).abs() < 1e-12, "slab pressure {got} vs {exp}");
        }

        // Mixed 3-axis solenoidal velocity + 2-axis magnetic pressure on [2,2,2]:
        // summing d_0 + d_1 along the zero-wavenumber z axis must cancel the 3D viscous
        // checkerboard before FFT and recover p = -(-1)^(x+y) Pa.
        let m_222_mix = uniform_model(
            [2, 2, 2],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            2.0_f64.powi(60),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let u_222_mix: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_222_mix.induction().coordinates(s).unwrap();
                let sign = if (x + y + z).is_multiple_of(2) {
                    1.0
                } else {
                    -1.0
                };
                [sign, sign, -2.0 * sign]
            })
            .collect();
        let b_222_mix: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, _] = m_222_mix.induction().coordinates(s).unwrap();
                let t = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [0.0, 0.0, t]
            })
            .collect();
        let (mut s_mix, mut w_mix, mut b_mix) = make_runner(m_222_mix, u_222_mix, b_222_mix);
        let r_mix = s_mix
            .advance(2.0_f64.powi(-120), default_limits(), &mut w_mix, &mut b_mix)
            .unwrap();
        assert!(r_mix.max_velocity_residual < 1e-12);
        for (s, &got) in s_mix.pressure().iter().enumerate() {
            let [x, y, _] = s_mix.model().induction().coordinates(s).unwrap();
            let expected = if (x + y).is_multiple_of(2) { -1.0 } else { 1.0 };
            assert!(
                (got - expected).abs() < 1e-12,
                "mixed 2-axis pressure site {s}: {got} vs {expected}"
            );
        }

        // Exact budget boundary with nonzero pressure and zero-valued slabs on [4,2,1]:
        // Bz = [1, 0, 0, 0] repeated in y leaves slabs x = 1, 2 identically zero in d_x,
        // yet their initial slab-peak scan must still be billed before touching elements.
        let m_zslab = uniform_model(
            [4, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_zslab: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, _, _] = m_zslab.induction().coordinates(s).unwrap();
                [0.0, 0.0, if x == 0 { 1.0 } else { 0.0 }]
            })
            .collect();
        let (mut s_zslab, mut w_zslab, mut b_probe) =
            make_runner(m_zslab, vec![[0.0; 3]; 8], b_zslab);
        s_zslab
            .clone()
            .advance(1.0, default_limits(), &mut w_zslab, &mut b_probe)
            .unwrap();
        let exact_zslab_cost = b_probe.spent();
        // Base stationary nonzero-pressure cost includes both zero-valued slab peak scans (2 * 2)
        // and non-zero slab scans (2 * 2 * 2) plus all FFT and energy passes.
        assert!(exact_zslab_cost >= 8 * 25);
        assert!(matches!(
            s_zslab.advance(
                1.0,
                default_limits(),
                &mut w_zslab,
                &mut HallCtBudget::new(exact_zslab_cost - 1)
            ),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        let mut b_exact = HallCtBudget::new(exact_zslab_cost);
        s_zslab
            .advance(1.0, default_limits(), &mut w_zslab, &mut b_exact)
            .unwrap();
        assert_eq!(b_exact.remaining(), 0);

        // 3D [2,2,4] pressure regression where only 2 directional divergences (x, y) are active
        // on a 3-axis nonzero mode: pre-cancelled total transform must recover p = -c Pa.
        let m_224 = uniform_model(
            [2, 2, 4],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            2.0_f64.powi(60),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let cz = [1.0, 1.0, -1.0, -1.0];
        let bz_pat = [
            [1.0, 0.0, 0.0],
            [-1.0, 0.0, 2.0],
            [-1.0, 0.0, 0.0],
            [1.0, 0.0, -2.0],
        ];
        let mut u_224 = vec![[0.0; 3]; 16];
        let mut b_224 = vec![[0.0; 3]; 16];
        for s in 0..16 {
            let [x, y, z] = m_224.induction().coordinates(s).unwrap();
            let sign = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
            let c = sign * cz[z];
            u_224[s] = [c, -c, 0.0];
            b_224[s] = [
                sign * bz_pat[z][0],
                sign * bz_pat[z][1],
                sign * bz_pat[z][2],
            ];
        }
        let (mut s_224, mut w_224, mut b_224_budget) = make_runner(m_224, u_224, b_224);
        let r_224 = s_224
            .advance(
                2.0_f64.powi(-120),
                default_limits(),
                &mut w_224,
                &mut b_224_budget,
            )
            .unwrap();
        assert!(r_224.max_velocity_residual < 1e-12);
        for (s, &got) in s_224.pressure().iter().enumerate() {
            let [x, y, z] = s_224.model().induction().coordinates(s).unwrap();
            let sign = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
            let expected = -(sign * cz[z]);
            assert!(
                (got - expected).abs() < 1e-12,
                "[2,2,4] 2-active-axis pressure site {s}: {got} vs {expected}"
            );
        }

        // Mixed-scale solenoidal xy vortex (2^200 vs 2) + longitudinal z mode on [2,2,2]:
        // potential-subtraction path must remove only u_z and preserve both u_x and u_y bit-exactly.
        let m_sol_z = uniform_model([2, 2, 2], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_sol_z = CoupledHallWorkspace::for_model(&m_sol_z).unwrap();
        let big_200 = 2.0_f64.powi(200);
        let mut u_sol_z: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_sol_z.induction().coordinates(s).unwrap();
                let v = if (x + y).is_multiple_of(2) {
                    big_200
                } else {
                    2.0
                };
                [v, -v, if z == 0 { 1.0 } else { -1.0 }]
            })
            .collect();
        let expected_sol_z: Vec<[f64; 3]> = u_sol_z.iter().map(|r| [r[0], r[1], 0.0]).collect();
        let div_sol_z = w_sol_z
            .project_velocity_in_place(&m_sol_z, &mut u_sol_z, &mut bp)
            .unwrap();
        assert_eq!(div_sol_z, 0.0);
        assert_eq!(u_sol_z, expected_sol_z);

        // Single-pass directional mean exact-budget boundary with last-element mismatch on [8,1,1].
        let m_line = uniform_model([8, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_line = CoupledHallWorkspace::for_model(&m_line).unwrap();
        let mut u_line = vec![[1.0, 0.0, 0.0]; 8];
        u_line[7][0] = 2.0;
        let orig_line = u_line.clone();
        let mut probe_line = HallCtBudget::new(100_000);
        w_line
            .project_velocity_in_place(&m_line, &mut u_line.clone(), &mut probe_line)
            .unwrap();
        let exact_line_cost = probe_line.spent();
        // input+div(2) + stage(1) + mean(1) + curl+div(1) + restore(1) + post-div(2) = 8 passes.
        assert_eq!(exact_line_cost, 8 * 8);
        assert!(matches!(
            w_line.project_velocity_in_place(
                &m_line,
                &mut u_line,
                &mut HallCtBudget::new(exact_line_cost - 1)
            ),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!(u_line, orig_line);
        let mut exact_line_budget = HallCtBudget::new(exact_line_cost);
        assert_eq!(
            w_line
                .project_velocity_in_place(&m_line, &mut u_line, &mut exact_line_budget)
                .unwrap(),
            0.0
        );
        assert_eq!(exact_line_budget.remaining(), 0);
        assert_eq!(u_line, vec![[1.125, 0.0, 0.0]; 8]);

        // Anisotropic [2,2,2] with h = [1, 1, 2^60]: Fourier-space directional gradient scaling
        // must keep x and z longitudinal corrections independent so u projects to
        // [(-1)^(x+y), -(-1)^(x+y), 0] with zero divergence.
        let m_aniso_p = uniform_model(
            [2, 2, 2],
            [1.0, 1.0, 2.0_f64.powi(60)],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_aniso_p = CoupledHallWorkspace::for_model(&m_aniso_p).unwrap();
        let mut u_aniso_p: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_aniso_p.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let sz = if z == 0 { 1.0 } else { -1.0 };
                [sx + sxy, -sxy, sz]
            })
            .collect();
        let expected_aniso_p: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, _] = m_aniso_p.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [sxy, -sxy, 0.0]
            })
            .collect();
        let div_aniso_p = w_aniso_p
            .project_velocity_in_place(&m_aniso_p, &mut u_aniso_p, &mut bp)
            .unwrap();
        assert_eq!(div_aniso_p, 0.0);
        assert_eq!(u_aniso_p, expected_aniso_p);

        // Two-axis pressure mode on [2,4,2] with one inactive directional divergence (y) and a
        // cancelling transverse viscous field (x, z): plane sum must run when either axis is
        // active and recover p = (-1)^x * [-1, 0, 1, 0] Pa.
        let m_242 = uniform_model(
            [2, 4, 2],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            2.0_f64.powi(60),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let by_rows = [
            [0.0, 1.0, 0.0],
            [-1.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
            [1.0, -1.0, 0.0],
        ];
        let mut u_242 = vec![[0.0; 3]; 16];
        let mut b_242 = vec![[0.0; 3]; 16];
        for s in 0..16 {
            let [x, y, z] = m_242.induction().coordinates(s).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
            u_242[s] = [sxz, 0.0, -sxz];
            b_242[s] = [sx * by_rows[y][0], sx * by_rows[y][1], sx * by_rows[y][2]];
        }
        let (mut s_242, mut w_242, mut b_242_budget) = make_runner(m_242, u_242, b_242);
        let r_242 = s_242
            .advance(
                2.0_f64.powi(-120),
                default_limits(),
                &mut w_242,
                &mut b_242_budget,
            )
            .unwrap();
        assert!(r_242.max_velocity_residual < 1e-12);
        let py_pat = [-1.0, 0.0, 1.0, 0.0];
        for (s, &got) in s_242.pressure().iter().enumerate() {
            let [x, y, _] = s_242.model().induction().coordinates(s).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let expected = sx * py_pat[y];
            assert!(
                (got - expected).abs() < 1e-12,
                "[2,4,2] 1-active-axis 2D pressure site {s}: {got} vs {expected}"
            );
        }

        // Separable single-axis longitudinal mode on anisotropic [4,2,2] (h = [1, 2^-70, 2^-70]):
        // stripping L_x(x) = S_x(x) - mu_x before spectral subtraction removes ux = [2^60, 0, -2^60, 0]
        // bit-exactly without quarter-wave trigonometric rounding error.
        let m_sep = uniform_model(
            [4, 2, 2],
            [1.0, 2.0_f64.powi(-70), 2.0_f64.powi(-70)],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_sep = CoupledHallWorkspace::for_model(&m_sep).unwrap();
        let ux_pat = [2.0_f64.powi(60), 0.0, -2.0_f64.powi(60), 0.0];
        let mut u_sep: Vec<[f64; 3]> = (0..16)
            .map(|s| {
                let [x, y, z] = m_sep.induction().coordinates(s).unwrap();
                let syz = if (y + z).is_multiple_of(2) { 1.0 } else { -1.0 };
                [ux_pat[x], syz, -syz]
            })
            .collect();
        let expected_sep: Vec<[f64; 3]> = u_sep.iter().map(|r| [0.0, r[1], r[2]]).collect();
        let div_sep = w_sep
            .project_velocity_in_place(&m_sep, &mut u_sep, &mut bp)
            .unwrap();
        assert_eq!(div_sep, 0.0);
        assert_eq!(u_sep, expected_sep);

        // Two-word solenoidal viscous residual hiding a 2^1030 overflowing Lorentz pressure:
        // uncompressed per-term divergence must detect the pressure overflow and refuse atomically.
        let a_fac = 1.0 + 2.0_f64.powi(-30);
        let m_ovf = uniform_model(
            [2, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 2.0_f64.powi(1000)],
            2.0_f64.powi(800),
            1.0,
            2.0_f64.powi(700) * a_fac,
            0.0,
            0.0,
        );
        let u_ovf: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_ovf.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let v = 2.0_f64.powi(-300) * a_fac * sxy;
                [v, -v, 0.0]
            })
            .collect();
        let b_ovf: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, _, _] = m_ovf.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                [0.0, 0.0, 2.0_f64.powi(30) * sx]
            })
            .collect();
        let (mut s_ovf, mut w_ovf, mut b_ovf_budget) =
            make_runner(m_ovf, u_ovf.clone(), b_ovf.clone());
        assert!(matches!(
            s_ovf.advance(
                2.0_f64.powi(-1000),
                default_limits(),
                &mut w_ovf,
                &mut b_ovf_budget
            ),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((s_ovf.step(), s_ovf.time()), (0, 0.0));
        assert_eq!(s_ovf.velocity(), u_ovf.as_slice());
        assert_eq!(s_ovf.flux(), b_ovf.as_slice());

        // Non-power-of-two cell volume [3,1,1] with solenoidal viscous checkerboard
        // u = (-1)^(x+y) * [3, -1, 0]: unscaled force divergence cancels exactly before multiplying
        // by 1/V^2, so pressure must remain identically 0 even at rho = 2^200, dt = 2^-260.
        let m_v3 = uniform_model(
            [2, 2, 1],
            [3.0, 1.0, 1.0],
            [0.0; 3],
            2.0_f64.powi(200),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let u_v3: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_v3.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [3.0 * sxy, -sxy, 0.0]
            })
            .collect();
        let (mut s_v3, mut w_v3, mut b_v3) = make_runner(m_v3, u_v3, vec![[0.0; 3]; 4]);
        let r_v3 = s_v3
            .advance(2.0_f64.powi(-260), default_limits(), &mut w_v3, &mut b_v3)
            .unwrap();
        assert!(r_v3.max_velocity_residual < 1e-12);
        assert_eq!(s_v3.pressure(), vec![0.0; 4].as_slice());

        // Anisotropic [2,2,1] checkerboard with h = [1, 2^60, 1] and u = (-1)^(x+y) * [1, 2, 0]:
        // residual potential pass after x cancellation must recover u = (-1)^(x+y) * [-2^-59, 2, 0]
        // with exact zero divergence instead of leaving x = 0 and div = 4.
        let m_aniso2 = uniform_model(
            [2, 2, 1],
            [1.0, 2.0_f64.powi(60), 1.0],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_aniso2 = CoupledHallWorkspace::for_model(&m_aniso2).unwrap();
        let mut u_aniso2: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_aniso2.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [sxy, 2.0 * sxy, 0.0]
            })
            .collect();
        let expected_aniso2: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_aniso2.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [-2.0_f64.powi(-59) * sxy, 2.0 * sxy, 0.0]
            })
            .collect();
        let div_aniso2 = w_aniso2
            .project_velocity_in_place(&m_aniso2, &mut u_aniso2, &mut bp)
            .unwrap();
        assert_eq!(div_aniso2, 0.0);
        assert_eq!(u_aniso2, expected_aniso2);

        // Pressure near binary64 overflow midpoint (2^1024 * (1 - 961 * 2^-64)) with rho = 5,
        // dt = 2^-1020: analytic cancellation of rho/dt and conservative FFT overflow enclosure
        // must refuse atomically without installing f64::MAX.
        let d_ovf = 31.0 * 2.0_f64.powi(-32);
        let m_pmax = uniform_model(
            [2, 1, 1],
            [1.0; 3],
            [0.0, 2.0_f64.powi(1023) * (1.0 + d_ovf), 0.0],
            5.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_pmax = vec![
            [0.0, 2.0 * (1.0 - d_ovf), 0.0],
            [0.0, -2.0 * (1.0 - d_ovf), 0.0],
        ];
        let (mut s_pmax, mut w_pmax, mut b_pmax_budget) =
            make_runner(m_pmax, vec![[0.0; 3]; 2], b_pmax.clone());
        assert!(matches!(
            s_pmax.advance(
                2.0_f64.powi(-1020),
                default_limits(),
                &mut w_pmax,
                &mut b_pmax_budget
            ),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((s_pmax.step(), s_pmax.time()), (0, 0.0));
        assert_eq!(s_pmax.flux(), b_pmax.as_slice());

        // Non-dyadic spacing h = 1 + 2^-52 on [2,2,1] with solenoidal viscous checkerboard
        // u = (-1)^(x+y) * [h, -1, 0]: commuting viscous pressure source from exact `div(A m_u)`
        // must remain identically 0 Pa instead of manufacturing 2^44 Pa from h^3 + h compression.
        let h_nd = 1.0 + 2.0_f64.powi(-52);
        let m_nd = uniform_model(
            [2, 2, 1],
            [h_nd, 1.0, 1.0],
            [0.0; 3],
            2.0_f64.powi(200),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let u_nd: Vec<[f64; 3]> = (0..4)
            .map(|s| {
                let [x, y, _] = m_nd.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [h_nd * sxy, -sxy, 0.0]
            })
            .collect();
        let (mut s_nd, mut w_nd, mut b_nd) = make_runner(m_nd, u_nd, vec![[0.0; 3]; 4]);
        let r_nd = s_nd
            .advance(2.0_f64.powi(-300), default_limits(), &mut w_nd, &mut b_nd)
            .unwrap();
        assert!(r_nd.max_velocity_residual < 1e-12);
        assert_eq!(s_nd.pressure(), vec![0.0; 4].as_slice());

        // Propagated current/Lorentz error hiding an overflowing pressure (~2^1029/H) on [2,1,1]:
        // outward spectral error bound on `total.err` must refuse atomically rather than installing 0.
        let h_cur = 1.0 + 2.0_f64.powi(-30);
        let m_cerr = uniform_model(
            [2, 1, 1],
            [1.0, h_cur, h_cur],
            [0.0, 2.0_f64.powi(900), 2.0_f64.powi(900)],
            2.0_f64.powi(500),
            2.0_f64.powi(-130),
            0.0,
            0.0,
            0.0,
        );
        let b_cerr = vec![
            [0.0, 2.0_f64.powi(150), -2.0_f64.powi(150)],
            [0.0, 1.0, 0.0],
        ];
        let (mut s_cerr, mut w_cerr, mut b_cerr_budget) =
            make_runner(m_cerr, vec![[0.0; 3]; 2], b_cerr.clone());
        assert!(matches!(
            s_cerr.advance(
                2.0_f64.powi(-800),
                default_limits(),
                &mut w_cerr,
                &mut b_cerr_budget
            ),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((s_cerr.step(), s_cerr.time()), (0, 0.0));
        assert_eq!(s_cerr.flux(), b_cerr.as_slice());

        // Finite-pressure counterpart to `m_cerr`: on [2,1,1] with h = 1 + 2^-30, guide [0,h,h],
        // rho = 2^60, mu = 1, and fluxes [[0, 2^150, -2^150], [0, 1, 0]], uncompressed Lorentz
        // refinement must recover exact stationary pressure [0.5, -0.5] Pa instead of 0 Pa.
        let m_cerr_fin = uniform_model(
            [2, 1, 1],
            [1.0, h_cur, h_cur],
            [0.0, h_cur, h_cur],
            2.0_f64.powi(60),
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let (mut s_cerr_fin, mut w_cerr_fin, mut b_cerr_fin) =
            make_runner(m_cerr_fin, vec![[0.0; 3]; 2], b_cerr.clone());
        let r_cerr_fin = s_cerr_fin
            .advance(1.0, default_limits(), &mut w_cerr_fin, &mut b_cerr_fin)
            .unwrap();
        assert!(r_cerr_fin.max_velocity_residual < 1e-12);
        assert!(
            (s_cerr_fin.pressure()[0] - 0.5).abs() < 1e-12
                && (s_cerr_fin.pressure()[1] + 0.5).abs() < 1e-12,
            "finite current-error pressure = {:?} vs [0.5, -0.5]",
            s_cerr_fin.pressure()
        );

        // 2^114 variant of `m_cerr_fin`: intermediate current compression shifts the load by ~2x
        // while keeping `err < |load|`; relative-error Lorentz refinement (`err >= 2^-56 * |L|`)
        // must still trigger and recover exact [0.5, -0.5] Pa instead of ~[1.0, -1.0] Pa.
        let b_cerr_114 = vec![
            [0.0, 2.0_f64.powi(114), -2.0_f64.powi(114)],
            [0.0, 1.0, 0.0],
        ];
        let (mut s_cerr_114, mut w_cerr_114, mut b_cerr_114_budget) = make_runner(
            Arc::clone(s_cerr_fin.model()),
            vec![[0.0; 3]; 2],
            b_cerr_114,
        );
        let r_cerr_114 = s_cerr_114
            .advance(
                1.0,
                default_limits(),
                &mut w_cerr_114,
                &mut b_cerr_114_budget,
            )
            .unwrap();
        assert!(r_cerr_114.max_velocity_residual < 1e-12);
        assert!(
            (s_cerr_114.pressure()[0] - 0.5).abs() < 1e-12
                && (s_cerr_114.pressure()[1] + 0.5).abs() < 1e-12,
            "2^114 current-error pressure = {:?} vs [0.5, -0.5]",
            s_cerr_114.pressure()
        );

        // Energy-gated continuation on [2,1,1] with uy = [1024, -1024], nu = 1, dt = 2^-52:
        // initial residual 2^-40 already passes 1e-12 while energy defect is 2^-29 > 1e-12;
        // continuing iteration instead of refusing at iteration 0 must converge in 1 update.
        let m_econt = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 1.0, 0.0, 0.0);
        let u_econt = vec![[0.0, 1024.0, 0.0], [0.0, -1024.0, 0.0]];
        let (mut s_econt, mut w_econt, mut b_econt) =
            make_runner(m_econt, u_econt, vec![[0.0; 3]; 2]);
        let r_econt = s_econt
            .advance(
                2.0_f64.powi(-52),
                default_limits(),
                &mut w_econt,
                &mut b_econt,
            )
            .unwrap();
        assert_eq!(r_econt.iterations, 1);
        assert!(r_econt.max_velocity_residual < 1e-12);
        assert!(r_econt.energy.total_energy_defect < 1e-12);

        // Mixed-scale curl-reconstruction projection on [2,2,2]: solenoidal [v, -v, 0] on z = 0
        // (v = 2^60 on even x+y, 1 on odd x+y) plus grad(phi) with phi = 2^60 * (-1)^x on z = 1
        // forces the curl branch; two-pass curl + modal residual reconstruction must recover 1.0
        // at small sites (not 0.5) and exact 0 divergence.
        let m_curl_mix = uniform_model([2, 2, 2], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_curl_mix = CoupledHallWorkspace::for_model(&m_curl_mix).unwrap();
        let a_60 = 2.0_f64.powi(60);
        let phi_of = |x: usize, z: usize| -> f64 {
            if z == 0 {
                0.0
            } else if x == 0 {
                a_60
            } else {
                -a_60
            }
        };
        let mut u_curl_mix = vec![[0.0; 3]; 8];
        let mut expected_curl_mix = [[0.0; 3]; 8];
        for s in 0..8 {
            let [x, y, z] = m_curl_mix.induction().coordinates(s).unwrap();
            let sol = if z == 0 {
                let v = if (x + y).is_multiple_of(2) { a_60 } else { 1.0 };
                [v, -v, 0.0]
            } else {
                [0.0; 3]
            };
            expected_curl_mix[s] = sol;
            let phi_c = phi_of(x, z);
            let gx = phi_c - phi_of(1 - x, z);
            let gy = 0.0;
            let gz = phi_c - phi_of(x, 1 - z);
            u_curl_mix[s] = [sol[0] + gx, sol[1] + gy, sol[2] + gz];
        }
        let div_curl_mix = w_curl_mix
            .project_velocity_in_place(&m_curl_mix, &mut u_curl_mix, &mut bp)
            .unwrap();
        assert!(
            div_curl_mix < 1e-12,
            "mixed-scale curl projection div = {div_curl_mix:e}"
        );
        for (s, (got, exp)) in u_curl_mix.iter().zip(expected_curl_mix.iter()).enumerate() {
            for a in 0..3 {
                assert!(
                    (got[a] - exp[a]).abs() < 1e-12,
                    "mixed-scale curl site {s} comp {a}: got {} vs {}",
                    got[a],
                    exp[a]
                );
            }
        }

        // Anisotropic [2,2,2] with spacing [1, 13, 2^-150]: large discrete gradient
        // (13*A*sx*(sy-1), A*sx*sy, 0) with A = (2^52 + 8)*2^48 plus unit z-perturbation must
        // route by velocity amplitude (m/s) to exact curl reconstruction rather than suffering
        // 53-bit potential-subtraction rounding that leaves ~1.72e14 m/s spurious uy.
        let m_aniso_grad = uniform_model(
            [2, 2, 2],
            [1.0, 13.0, 2.0_f64.powi(-150)],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_aniso_grad = CoupledHallWorkspace::for_model(&m_aniso_grad).unwrap();
        let a_grad = (2.0_f64.powi(52) + 8.0) * 2.0_f64.powi(48);
        let mut u_aniso_grad: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_aniso_grad.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                let sy = if y == 0 { 1.0 } else { -1.0 };
                let sz = if z == 0 { 1.0 } else { -1.0 };
                let pert = if y == 0 { sz } else { 0.0 };
                [
                    sx * (13.0 * a_grad * (sy - 1.0) + pert),
                    a_grad * sx * sy,
                    0.0,
                ]
            })
            .collect();
        let div_aniso_grad = w_aniso_grad
            .project_velocity_in_place(&m_aniso_grad, &mut u_aniso_grad, &mut bp)
            .unwrap();
        assert!(
            div_aniso_grad < 1e-12,
            "anisotropic gradient div = {div_aniso_grad:e}"
        );
        for (s, row) in u_aniso_grad.iter().enumerate() {
            assert!(
                row[1].abs() < 1e-12,
                "anisotropic gradient site {s} spurious uy = {:e}",
                row[1]
            );
            assert!(
                row[0].abs() <= 2.0 && row[2].abs() <= 2.0,
                "anisotropic gradient site {s} out of bounds: {row:?}"
            );
        }

        // Near-MAX [2,2,1] projection where intermediate `base_val` after slab removal is
        // 2.125 * 2^1023 (> f64::MAX) while corrected result is representable (1.9375 * 2^1023):
        // scaled cancellation check must succeed with exact zero divergence.
        let m_big_base = uniform_model([2, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_big_base = CoupledHallWorkspace::for_model(&m_big_base).unwrap();
        let m_1023 = 2.0_f64.powi(1023);
        let mut u_big_base = vec![
            [1.875 * m_1023, -0.625 * m_1023, 0.0],
            [0.375 * m_1023, 0.625 * m_1023, 0.0],
            [-1.25 * m_1023, 0.625 * m_1023, 0.0],
            [1.25 * m_1023, -0.625 * m_1023, 0.0],
        ];
        let div_big_base = w_big_base
            .project_velocity_in_place(&m_big_base, &mut u_big_base, &mut bp)
            .unwrap();
        assert_eq!(div_big_base, 0.0);
        assert_eq!(u_big_base[0][0], 1.9375 * m_1023);

        // Two-plane [2,2,2] spacing [1,1,3] potential-subtraction regression: solenoidal vortex
        // (B*sx*sy, -B*sx*sy, 0) on z = 0 plus backward gradient of phi = (A if z==0 else 1)*sx/2
        // (A = 2^54, B = 2^60, C = 3002399751580330.5). Extended-precision potential refinement
        // must preserve exact zero curl and recover the vortex alone with zero divergence.
        let m_pot2p = uniform_model(
            [2, 2, 2],
            [1.0, 1.0, 3.0],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_pot2p = CoupledHallWorkspace::for_model(&m_pot2p).unwrap();
        let a_54 = 2.0_f64.powi(54);
        let c_pot = 3_002_399_751_580_330.5;
        let mut u_pot2p = vec![[0.0; 3]; 8];
        let mut exp_pot2p = [[0.0; 3]; 8];
        for s in 0..8 {
            let [x, y, z] = m_pot2p.induction().coordinates(s).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let sy = if y == 0 { 1.0 } else { -1.0 };
            if z == 0 {
                exp_pot2p[s] = [a_60 * sx * sy, -a_60 * sx * sy, 0.0];
                u_pot2p[s] = [a_60 * sx * sy + a_54 * sx, -a_60 * sx * sy, c_pot * sx];
            } else {
                exp_pot2p[s] = [0.0; 3];
                u_pot2p[s] = [sx, 0.0, -c_pot * sx];
            }
        }
        let div_pot2p = w_pot2p
            .project_velocity_in_place(&m_pot2p, &mut u_pot2p, &mut bp)
            .unwrap();
        assert_eq!(div_pot2p, 0.0);
        assert_eq!(u_pot2p, exp_pot2p);

        // Stiff viscous [4,1,1] step with dt = 2^120, rho = 2, nu = 1, and zero-mean uy:
        // keeping the preconditioner q = 0 mode at exact mean(next - prev) prevents sqrt(2) *
        // radix-4 FFT DC noise (~185,364 m/s) from stalling convergence to u1 = -u0.
        let m_stiff_dc = uniform_model([4, 1, 1], [1.0; 3], [0.0; 3], 2.0, 1.0, 1.0, 0.0, 0.0);
        let s50 = 2.0_f64.powi(-50);
        let u_stiff_dc = vec![
            [0.0, -3.0 * s50, 0.0],
            [0.0, -s50, 0.0],
            [0.0, 2.0 * s50, 0.0],
            [0.0, 2.0 * s50, 0.0],
        ];
        let exp_stiff_dc: Vec<[f64; 3]> = u_stiff_dc.iter().map(|r| [0.0, -r[1], 0.0]).collect();
        let (mut s_sdc, mut w_sdc, mut b_sdc) =
            make_runner(m_stiff_dc, u_stiff_dc, vec![[0.0; 3]; 4]);
        let r_sdc = s_sdc
            .advance(2.0_f64.powi(120), default_limits(), &mut w_sdc, &mut b_sdc)
            .unwrap();
        assert!(r_sdc.max_velocity_residual < 1e-12);
        assert_eq!(r_sdc.max_velocity_divergence, 0.0);
        assert!(r_sdc.energy.total_energy_defect < 1e-12);
        for (got, exp) in s_sdc.velocity().iter().zip(exp_stiff_dc.iter()) {
            assert!((got[1] - exp[1]).abs() < 1e-12);
        }

        // Highly anisotropic [2,2,1] equilibrium with spacing [2^-300, 2^300, 1] and inactive y
        // divergence: mode-active forward FFT error bound must recover exact p = [-1, 1, -1, 1] Pa
        // rather than amplifying inactive y eigenvalue 2^-598 beyond binary64 range.
        let m_aniso_eq = uniform_model(
            [2, 2, 1],
            [2.0_f64.powi(-300), 2.0_f64.powi(300), 1.0],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_aniso_eq = vec![
            [0.0, 0.0, 1.0],
            [0.0, 0.0, -1.0],
            [0.0, 0.0, 1.0],
            [0.0, 0.0, -1.0],
        ];
        let (mut s_aeq, mut w_aeq, mut b_aeq) =
            make_runner(m_aniso_eq, vec![[0.0; 3]; 4], b_aniso_eq);
        let r_aeq = s_aeq
            .advance(1.0, default_limits(), &mut w_aeq, &mut b_aeq)
            .unwrap();
        assert_eq!(r_aeq.iterations, 0);
        assert_eq!(s_aeq.pressure(), [-1.0, 1.0, -1.0, 1.0]);

        // Anisotropic two-mode [2,2,2] with spacing [2^60, 2^61, 2^-60] and
        // u = [sxy, -1.5*sxy, 2^-123*sxz]: scalar potential modes span 243 bits (2^59/5 vs 2^-184),
        // so falling back to exact curl reconstruction when potential subtraction leaves residual
        // divergence must recover uz ~ 2^-363 * sxz and near-zero divergence.
        let m_2mode = uniform_model(
            [2, 2, 2],
            [2.0_f64.powi(60), 2.0_f64.powi(61), 2.0_f64.powi(-60)],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_2mode = CoupledHallWorkspace::for_model(&m_2mode).unwrap();
        let mut u_2mode: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_2mode.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
                [sxy, -1.5 * sxy, 2.0_f64.powi(-123) * sxz]
            })
            .collect();
        let div_2mode = w_2mode
            .project_velocity_in_place(&m_2mode, &mut u_2mode, &mut bp)
            .unwrap();
        assert!(div_2mode < 1e-12, "anisotropic 2-mode div = {div_2mode:e}");
        for (s, row) in u_2mode.iter().enumerate() {
            let [x, y, z] = m_2mode.induction().coordinates(s).unwrap();
            let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
            let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
            let exp_uz = 2.0_f64.powi(-363) * sxz;
            assert!(
                (row[0] - 0.8 * sxy).abs() < 1e-12,
                "anisotropic 2-mode site {s}: ux = {} vs {}",
                row[0],
                0.8 * sxy
            );
            assert!(
                (row[1] + 1.6 * sxy).abs() < 1e-12,
                "anisotropic 2-mode site {s}: uy = {} vs {}",
                row[1],
                -1.6 * sxy
            );
            assert!(
                (row[2] - exp_uz).abs() <= 1e-12 * exp_uz.abs(),
                "anisotropic 2-mode site {s}: uz = {:e} vs {exp_uz:e}",
                row[2]
            );
        }

        // Anisotropic [2,2,2] spacing [1, 2, 2^-100] with A = 2^200 and
        // u = [A*sxy, -1.5*A*sxy, sxz]: scalar potential drops the xz mode (300 bits below xy),
        // so mode-drop detection must fall back to curl reconstruction and recover uz = h^2/(1+h^2)*sxz.
        let h_m2 = 2.0_f64.powi(-100);
        let m_2mode_b = uniform_model(
            [2, 2, 2],
            [1.0, 2.0, h_m2],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_2mode_b = CoupledHallWorkspace::for_model(&m_2mode_b).unwrap();
        let a_200 = 2.0_f64.powi(200);
        let mut u_2mode_b: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_2mode_b.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
                [a_200 * sxy, -1.5 * a_200 * sxy, sxz]
            })
            .collect();
        let div_2mode_b = w_2mode_b
            .project_velocity_in_place(&m_2mode_b, &mut u_2mode_b, &mut bp)
            .unwrap();
        assert!(
            div_2mode_b < 1e-12 * a_200 * h_m2,
            "anisotropic 300-bit 2-mode div = {div_2mode_b:e}"
        );
        let exp_uz_b = h_m2 * h_m2;
        for (s, row) in u_2mode_b.iter().enumerate() {
            let [x, _, z] = m_2mode_b.induction().coordinates(s).unwrap();
            let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
            assert!(
                (row[2] - exp_uz_b * sxz).abs() <= 1e-12 * exp_uz_b,
                "anisotropic 300-bit 2-mode site {s}: uz = {:e} vs {:e}",
                row[2],
                exp_uz_b * sxz
            );
        }

        // Partial-cancellation [2,2,4] equilibrium with G = 1 + 2^-30, A = 2^200*G,
        // b = [A*sxy*f(z), -A*sxy*f(z), sx], f = [1, 0, -1, 0], dt = 2^-260: uncompressed Lorentz
        // divergence + slab refinement must recover p = -G*sx on BOTH even and odd z planes.
        let g_pc = 1.0 + 2.0_f64.powi(-30);
        let a_pc = 2.0_f64.powi(200) * g_pc;
        let m_pc = uniform_model(
            [2, 2, 4],
            [1.0; 3],
            [0.0, 0.0, g_pc],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let f_pc = [1.0, 0.0, -1.0, 0.0];
        let b_pc: Vec<[f64; 3]> = (0..16)
            .map(|s| {
                let [x, y, z] = m_pc.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [a_pc * sxy * f_pc[z], -a_pc * sxy * f_pc[z], sx]
            })
            .collect();
        let (mut s_pc, mut w_pc, mut b_pc_budget) = make_runner(m_pc, vec![[0.0; 3]; 16], b_pc);
        let r_pc = s_pc
            .advance(
                2.0_f64.powi(-260),
                default_limits(),
                &mut w_pc,
                &mut b_pc_budget,
            )
            .unwrap();
        assert!(r_pc.max_velocity_residual < 1e-12);
        for (s, &p_got) in s_pc.pressure().iter().enumerate() {
            let [x, _, _] = s_pc.model().induction().coordinates(s).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let p_exp = -g_pc * sx;
            assert!(
                (p_got - p_exp).abs() < 1e-12,
                "partial-cancellation site {s}: p = {p_got} vs {p_exp}"
            );
        }

        // Two-plane mixed-scale curl projection on [2,2,2]: v = 2^60 on z = 0 and 1 on z = 1
        // plus backward gradient of phi = 4 * 2^60 * (-1)^x on z = 0; physical-space curl
        // residual refinement must recover [s, -s, 0] on z = 1 (not [s/6, -s/6, 0]) with 0 div.
        let m_2plane = uniform_model([2, 2, 2], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_2plane = CoupledHallWorkspace::for_model(&m_2plane).unwrap();
        let phi_2p = |x: usize, z: usize| -> f64 {
            if z != 0 {
                0.0
            } else if x == 0 {
                4.0 * a_60
            } else {
                -4.0 * a_60
            }
        };
        let mut u_2plane = vec![[0.0; 3]; 8];
        let mut exp_2plane = [[0.0; 3]; 8];
        for s in 0..8 {
            let [x, y, z] = m_2plane.induction().coordinates(s).unwrap();
            let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
            let v = if z == 0 { a_60 } else { 1.0 };
            exp_2plane[s] = [sxy * v, -sxy * v, 0.0];
            let pc = phi_2p(x, z);
            let gx = pc - phi_2p(1 - x, z);
            let gz = pc - phi_2p(x, 1 - z);
            u_2plane[s] = [exp_2plane[s][0] + gx, exp_2plane[s][1], gz];
        }
        let div_2plane = w_2plane
            .project_velocity_in_place(&m_2plane, &mut u_2plane, &mut bp)
            .unwrap();
        assert!(div_2plane < 1e-12, "two-plane curl div = {div_2plane:e}");
        for (s, (got, exp)) in u_2plane.iter().zip(exp_2plane.iter()).enumerate() {
            for a in 0..3 {
                assert!(
                    (got[a] - exp[a]).abs() < 1e-12,
                    "two-plane curl site {s} comp {a}: got {} vs {}",
                    got[a],
                    exp[a]
                );
            }
        }

        // Extended two-plane mixed-scale curl projection with A = 2^400 and v = 0 on z = 1
        // (both unit spacing and non-dyadic 53-bit spacing h_z = 1 + 2^-52): direct division
        // by cleared-denominator `V^2 |k|^2` and adaptive curl refinement must keep the z = 1
        // plane identically zero (instead of leaving 2^75 spurious transverse circulation).
        let a_400 = 2.0_f64.powi(400);
        for spacing in [[1.0, 1.0, 1.0], [1.0, 1.0, 1.0 + 2.0_f64.powi(-52)]] {
            let m_2p400 = uniform_model([2, 2, 2], spacing, [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
            let mut w_2p400 = CoupledHallWorkspace::for_model(&m_2p400).unwrap();
            let phi_400 = |x: usize, z: usize| -> f64 {
                if z != 0 {
                    0.0
                } else if x == 0 {
                    4.0 * a_400 * spacing[2]
                } else {
                    -4.0 * a_400 * spacing[2]
                }
            };
            let mut u_2p400 = vec![[0.0; 3]; 8];
            let mut exp_2p400 = [[0.0; 3]; 8];
            for s in 0..8 {
                let [x, y, z] = m_2p400.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let v = if z == 0 { a_400 } else { 0.0 };
                exp_2p400[s] = [sxy * v, -sxy * v, 0.0];
                let pc = phi_400(x, z);
                let gx = (pc - phi_400(1 - x, z)) / spacing[0];
                let gz = (pc - phi_400(x, 1 - z)) / spacing[2];
                u_2p400[s] = [exp_2p400[s][0] + gx, exp_2p400[s][1], gz];
            }
            let div_2p400 = w_2p400
                .project_velocity_in_place(&m_2p400, &mut u_2p400, &mut bp)
                .unwrap();
            assert!(
                div_2p400 < 1e-12,
                "two-plane 2^400 spacing {spacing:?} div = {div_2p400:e}"
            );
            for (s, (got, exp)) in u_2p400.iter().zip(exp_2p400.iter()).enumerate() {
                for a in 0..3 {
                    if spacing == [1.0, 1.0, 1.0] {
                        assert_eq!(
                            got[a], exp[a],
                            "two-plane 2^400 unit spacing site {s} comp {a}"
                        );
                    } else {
                        assert!(
                            (got[a] - exp[a]).abs() <= 1e-12 * exp[a].abs().max(1.0),
                            "two-plane 2^400 spacing {spacing:?} site {s} comp {a}: got {} vs {}",
                            got[a],
                            exp[a]
                        );
                    }
                }
            }
        }

        // Mixed-scale stationary equilibrium on [2,2,1] with b_z = [2^60, -2^60, 1, -1]:
        // pressure residual refinement must recover exact p = [-2^60, 2^60, -1, 1] and converge
        // in 0 iterations rather than stalling with residual 2 on the y = 1 row.
        let m_eq_mix = uniform_model(
            [2, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_eq_mix = vec![
            [0.0, 0.0, a_60],
            [0.0, 0.0, -a_60],
            [0.0, 0.0, 1.0],
            [0.0, 0.0, -1.0],
        ];
        let (mut s_eq_mix, mut w_eq_mix, mut b_eq_mix_budget) =
            make_runner(m_eq_mix, vec![[0.0; 3]; 4], b_eq_mix);
        let r_eq_mix = s_eq_mix
            .advance(1.0, default_limits(), &mut w_eq_mix, &mut b_eq_mix_budget)
            .unwrap();
        assert_eq!(r_eq_mix.iterations, 0);
        assert!(r_eq_mix.max_velocity_residual < 1e-12);
        assert_eq!(s_eq_mix.pressure(), [-a_60, a_60, -1.0, 1.0]);

        // Signed-zero canonicalization in CoupledHallModel::fingerprint: -0.0 and +0.0 guide or
        // viscosity values must share the same fingerprint and workspace compatibility.
        let m_pos0 = uniform_model([2, 1, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let m_neg0 = uniform_model([2, 1, 1], [1.0; 3], [-0.0; 3], 1.0, 1.0, -0.0, 0.0, 0.0);
        assert_eq!(m_pos0.fingerprint(), m_neg0.fingerprint());

        // Non-power-of-two [5,1,1] radix-5 equilibrium with b_y = 2^45 * [-203, -236, 156, 131, 152]:
        // exact StackExactSum recentering after pressure refinement must remove any constant +1 Pa
        // rounding offset and publish exact zero-mean p = -b_y.
        let m_r5 = uniform_model(
            [5, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let s45 = 2.0_f64.powi(45);
        let by_r5 = [
            -203.0 * s45,
            -236.0 * s45,
            156.0 * s45,
            131.0 * s45,
            152.0 * s45,
        ];
        let b_r5: Vec<[f64; 3]> = by_r5.iter().map(|&v| [0.0, v, 0.0]).collect();
        let (mut s_r5, mut w_r5, mut b_r5_budget) = make_runner(m_r5, vec![[0.0; 3]; 5], b_r5);
        let r_r5 = s_r5
            .advance(1.0, default_limits(), &mut w_r5, &mut b_r5_budget)
            .unwrap();
        assert_eq!(r_r5.iterations, 0);
        assert_eq!(r_r5.max_velocity_residual, 0.0);
        let exp_p_r5 = by_r5.map(|v| -v);
        assert_eq!(s_r5.pressure(), exp_p_r5.as_slice());
        assert_eq!(s_r5.pressure().iter().sum::<f64>(), 0.0);

        // Radix-3 mixed-scale equilibrium on [3,1,1] with b_y = [-2^60, 2^60, 0]: keeping
        // pressure corrections in extended precision through refinement and gauge recentering
        // must recover exact p = [2^60, -2^60, 0] with zero mean at both dt = 1 and dt = 2^-60.
        let m_r3 = uniform_model(
            [3, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_r3 = vec![[0.0, -a_60, 0.0], [0.0, a_60, 0.0], [0.0; 3]];
        for dt_r3 in [1.0, 2.0_f64.powi(-60)] {
            let (mut s_r3, mut w_r3, mut b_r3_budget) =
                make_runner(Arc::clone(&m_r3), vec![[0.0; 3]; 3], b_r3.clone());
            let r_r3 = s_r3
                .advance(dt_r3, default_limits(), &mut w_r3, &mut b_r3_budget)
                .unwrap();
            assert_eq!(r_r3.iterations, 0);
            assert!(
                r_r3.max_velocity_residual < 1e-12,
                "radix-3 dt={dt_r3:e} vel res = {:e}",
                r_r3.max_velocity_residual
            );
            assert_eq!(s_r3.pressure()[0], a_60);
            assert_eq!(s_r3.pressure()[1], -a_60);
            assert!(
                s_r3.pressure()[2].abs() < 1e-12,
                "radix-3 dt={dt_r3:e} p[2] = {:e}",
                s_r3.pressure()[2]
            );
            let mean_r3 = s_r3.pressure().iter().sum::<f64>() / 3.0;
            assert!(
                mean_r3.abs() < 1e-12,
                "radix-3 dt={dt_r3:e} mean = {mean_r3:e}"
            );
        }

        // Single-spike [1024,1,1] overflowing pressure (2 * Gy * 1023/1024 > 2^1024): forward FFT
        // error amplified by `1 / lambda_min` must be included in the overflow enclosure.
        let lim_1024 = HallCtGridLimits { max_sites: 2048 };
        let gy_spike = 1.000_977_517_106_549_6 * 2.0_f64.powi(1023);
        let m_spike = CoupledHallSpec::uniform(
            [1024, 1, 1],
            [1.0; 3],
            [0.0, gy_spike, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
            lim_1024,
        )
        .unwrap()
        .build(lim_1024)
        .unwrap();
        let mut b_spike = vec![[0.0; 3]; 1024];
        b_spike[6][1] = 2.0;
        let (mut s_spike, mut w_spike, mut b_spike_budget) =
            make_runner(m_spike, vec![[0.0; 3]; 1024], b_spike.clone());
        assert!(matches!(
            s_spike.advance(
                2.0_f64.powi(-1020),
                default_limits(),
                &mut w_spike,
                &mut b_spike_budget
            ),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((s_spike.step(), s_spike.time()), (0, 0.0));
        assert_eq!(s_spike.flux(), b_spike.as_slice());

        // Perturbed separable longitudinal mode on [4,2,2] with h = [2^200, 2^-70, 2^-70]:
        // removing L_x(x) = S_x(x) - mu_x in exact ScaledPairErr before FFT must cancel 2^200
        // even when site 1 is perturbed by 1.0, keeping norm <= 1.0 and mean == 0.0625.
        let m_psep = uniform_model(
            [4, 2, 2],
            [2.0_f64.powi(200), 2.0_f64.powi(-70), 2.0_f64.powi(-70)],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_psep = CoupledHallWorkspace::for_model(&m_psep).unwrap();
        let big_200_pat = [2.0_f64.powi(200), 0.0, -2.0_f64.powi(200), 0.0];
        let mut u_psep: Vec<[f64; 3]> = (0..16)
            .map(|s| {
                let [x, _, _] = m_psep.induction().coordinates(s).unwrap();
                [big_200_pat[x], 0.0, 0.0]
            })
            .collect();
        u_psep[1][0] = 1.0;
        let div_psep = w_psep
            .project_velocity_in_place(&m_psep, &mut u_psep, &mut bp)
            .unwrap();
        assert!(div_psep < 1e-55, "perturbed separable div = {div_psep:e}");
        let norm_sq: f64 = u_psep.iter().flat_map(|r| r.iter()).map(|&v| v * v).sum();
        assert!(
            norm_sq <= 1.0 + 1e-12,
            "perturbed separable norm_sq = {norm_sq:e} > 1"
        );
        let mean_ux: f64 = u_psep.iter().map(|r| r[0]).sum::<f64>() / 16.0;
        assert!(
            (mean_ux - 0.0625).abs() < 1e-12,
            "perturbed separable mean_ux = {mean_ux}"
        );

        // Slab-compression pressure overflow on [2,2,4]: inconclusive slab sum must fall back to
        // the joint divergence transform (and preserve slab/FFT uncertainty) to refuse atomically.
        let m_slab_ovf = uniform_model(
            [2, 2, 4],
            [1.0, 1.0, 1.0 + 2.0_f64.powi(-20)],
            [0.0, 0.0, 2.0_f64.powi(900)],
            2.0_f64.powi(500),
            2.0_f64.powi(-130),
            0.0,
            0.0,
            0.0,
        );
        let a_slab = 2.0_f64.powi(200) * (1.0 + 2.0_f64.powi(-40));
        let sz_pat = [1.0, 1.0, -1.0, -1.0];
        let b_slab_ovf: Vec<[f64; 3]> = (0..16)
            .map(|s| {
                let [x, y, z] = m_slab_ovf.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let sv = sxy * sz_pat[z];
                let sx = if x == 0 { 1.0 } else { -1.0 };
                [a_slab * sv, -a_slab * sv, sx]
            })
            .collect();
        let (mut s_slab_ovf, mut w_slab_ovf, mut b_slab_ovf_budget) =
            make_runner(m_slab_ovf, vec![[0.0; 3]; 16], b_slab_ovf.clone());
        assert!(matches!(
            s_slab_ovf.advance(
                2.0_f64.powi(-900),
                default_limits(),
                &mut w_slab_ovf,
                &mut b_slab_ovf_budget
            ),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Solver
            )))
        ));
        assert_eq!((s_slab_ovf.step(), s_slab_ovf.time()), (0, 0.0));
        assert_eq!(s_slab_ovf.flux(), b_slab_ovf.as_slice());

        // Mixed-scale [2,2,2] velocity projection where y-plane reduction is inconclusive:
        // fallback to joint divergence transform must produce uz ~ 0.5*(1+2^-20)*(-1)^(x+z)
        // and reduce divergence to near zero.
        let hz_inc = 2.0_f64.powi(-40) * (1.0 + 2.0_f64.powi(-20));
        let m_pinc = uniform_model(
            [2, 2, 2],
            [1.0, 1.0, hz_inc],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_pinc = CoupledHallWorkspace::for_model(&m_pinc).unwrap();
        let mut u_pinc: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_pinc.induction().coordinates(s).unwrap();
                let sy = if y == 0 { 1.0 } else { -1.0 };
                let sz = if z == 0 { 1.0 } else { -1.0 };
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                let ux = if x == 0 {
                    a_slab * sy
                } else {
                    2.0_f64.powi(40) * sz
                };
                [ux, -(a_slab * 0.5) * sxy, 0.0]
            })
            .collect();
        let div_pinc = w_pinc
            .project_velocity_in_place(&m_pinc, &mut u_pinc, &mut bp)
            .unwrap();
        assert!(div_pinc < 1e-12, "inconclusive-plane div = {div_pinc:e}");
        for (s, row) in u_pinc.iter().enumerate() {
            let [x, _, z] = m_pinc.induction().coordinates(s).unwrap();
            let sxz = if (x + z).is_multiple_of(2) { 1.0 } else { -1.0 };
            let expected_uz = 0.5 * (1.0 + 2.0_f64.powi(-20)) * sxz;
            assert!(
                (row[2] - expected_uz).abs() < 1e-12,
                "inconclusive-plane site {s}: uz = {} vs {expected_uz}",
                row[2]
            );
        }

        // Anisotropic [2,2,2] with h = [1, H*2^-100, H*2^-100] (H = 1 + 2^-52): raw-face
        // transverse slab reduction must cancel H*X*Y before multiplying by area[0] so the exact
        // (1,0,0) mode stays 0 instead of amplifying transverse FFT noise to ~2^42 m/s.
        let h_aniso_slab = 1.0 + 2.0_f64.powi(-52);
        let h_small = h_aniso_slab * 2.0_f64.powi(-100);
        let m_aniso_slab = uniform_model(
            [2, 2, 2],
            [1.0, h_small, h_small],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_aniso_slab = CoupledHallWorkspace::for_model(&m_aniso_slab).unwrap();
        let mut u_aniso_slab: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, z] = m_aniso_slab.induction().coordinates(s).unwrap();
                let sx = if x == 0 { 1.0 } else { -1.0 };
                let sy = if y == 0 { 1.0 } else { -1.0 };
                let sz = if z == 0 { 1.0 } else { -1.0 };
                [
                    h_aniso_slab * sx * sy,
                    sy * sz + sx * sy * (1.0 + sz) / 32.0,
                    -sy * sz + sx * sz / 32.0,
                ]
            })
            .collect();
        let div_aniso_slab = w_aniso_slab
            .project_velocity_in_place(&m_aniso_slab, &mut u_aniso_slab, &mut bp)
            .unwrap();
        assert!(
            div_aniso_slab < 1e-12,
            "anisotropic slab div = {div_aniso_slab:e}"
        );
        for (s, row) in u_aniso_slab.iter().enumerate() {
            let [x, y, _] = m_aniso_slab.induction().coordinates(s).unwrap();
            let sx = if x == 0 { 1.0 } else { -1.0 };
            let sy = if y == 0 { 1.0 } else { -1.0 };
            assert!(
                (row[0] - h_aniso_slab * sx * sy).abs() < 1e-12,
                "anisotropic slab site {s}: ux = {} vs {}",
                row[0],
                h_aniso_slab * sx * sy
            );
            for (a, &v) in row.iter().enumerate() {
                assert!(
                    v.abs() <= 1.2,
                    "anisotropic slab site {s} comp {a} blew up to {v:e}"
                );
            }
        }

        // Independently calculated exact budget boundary for a nonzero-pressure [4,1,1] stationary
        // step: prep(2N) + residual(2+1+3+2+3=11N) + pressure(Pass1+Pass2+fwdFFT(2)+Pass3+Pass4+
        // invFFT(2)+Pass5 = 9N, with singleton y/z axes reusing Pass 1 in O(1), plus Pass 5
        // banded recenter = 1N, 1 zero-exit residual refinement check = 2N, and writeback = 1N)
        // + div(2N) + energy(8N) = 36N = 144 credits.
        let n_1d = 4u64;
        let expected_1d_cost = 36 * n_1d;
        let m_1d = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [0.0, 1.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let b_1d = vec![
            [0.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let (mut s_1d, mut w_1d, _) = make_runner(m_1d, vec![[0.0; 3]; 4], b_1d.clone());
        assert!(matches!(
            s_1d.advance(
                1.0,
                default_limits(),
                &mut w_1d,
                &mut HallCtBudget::new(expected_1d_cost - 1)
            ),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!((s_1d.step(), s_1d.time()), (0, 0.0));
        assert_eq!(s_1d.flux(), b_1d.as_slice());
        let mut b_1d_exact = HallCtBudget::new(expected_1d_cost);
        let r_1d = s_1d
            .advance(1.0, default_limits(), &mut w_1d, &mut b_1d_exact)
            .unwrap();
        assert_eq!(r_1d.iterations, 0);
        assert_eq!(b_1d_exact.spent(), expected_1d_cost);
        assert_eq!(b_1d_exact.remaining(), 0);
        assert_eq!(s_1d.pressure(), [-1.0, 1.0, -1.0, 1.0]);

        // Small integer [3,2,1] projection with non-dyadic global mean 2/3: skipping impossible
        // y-plane reductions and keeping slab_mean separate from global_mean must succeed with
        // near-zero divergence rather than returning NonFinite.
        let m_321 = uniform_model([3, 2, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_321 = CoupledHallWorkspace::for_model(&m_321).unwrap();
        let mut u_321 = vec![
            [1.0, 0.0, 0.0],
            [1.0, 3.0, 0.0],
            [8.0, -3.0, 0.0],
            [1.0, 0.0, 0.0],
            [1.0, -3.0, 0.0],
            [-8.0, 3.0, 0.0],
        ];
        let div_321 = w_321
            .project_velocity_in_place(&m_321, &mut u_321, &mut bp)
            .unwrap();
        assert!(div_321 < 1e-12, "[3,2,1] integer div = {div_321:e}");
        for (s, row) in u_321.iter().enumerate() {
            assert_eq!(row[2], 0.0);
            assert!(
                row[0].abs() <= 10.0 && row[1].abs() <= 10.0,
                "[3,2,1] site {s} velocity out of range: {row:?}"
            );
        }

        // Non-dyadic transverse slab count (slab_n = 3) on [3,3,1] where two x-slabs share
        // mean 1/3: inconclusive slab-offset pass must fall back cleanly to raw velocity solve.
        let m_331 = uniform_model([3, 3, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_331 = CoupledHallWorkspace::for_model(&m_331).unwrap();
        let mut u_331 = vec![
            [1.0, 0.0, 0.0],
            [1.0, 2.0, 0.0],
            [7.0, -2.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, -1.0, 0.0],
            [-1.0, 1.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, -1.0, 0.0],
            [-3.0, 1.0, 0.0],
        ];
        let div_331 = w_331
            .project_velocity_in_place(&m_331, &mut u_331, &mut bp)
            .unwrap();
        assert!(div_331 < 1e-12, "[3,3,1] non-dyadic slab div = {div_331:e}");

        // Mixed-scale non-dyadic slab [4,3,2] with spacing [2^70, 1, 1]: ux = [2^60, t, t, -2^60]
        // (t = 1 at y = 0 else 0) has two adjacent slabs with mean 1/3; using zero-error
        // `slab_mean.hi` in the Poisson solve retains exact 2^60 longitudinal stripping so the
        // projected velocity stays bounded (norm <= 1) with mean 1/6 and tiny divergence.
        let m_432 = uniform_model(
            [4, 3, 2],
            [2.0_f64.powi(70), 1.0, 1.0],
            [0.0; 3],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let mut w_432 = CoupledHallWorkspace::for_model(&m_432).unwrap();
        let mut u_432: Vec<[f64; 3]> = (0..24)
            .map(|s| {
                let [x, y, _] = m_432.induction().coordinates(s).unwrap();
                let t = if y == 0 { 1.0 } else { 0.0 };
                let ux = match x {
                    0 => 2.0_f64.powi(60),
                    1 | 2 => t,
                    _ => -2.0_f64.powi(60),
                };
                [ux, 0.0, 0.0]
            })
            .collect();
        let div_432 = w_432
            .project_velocity_in_place(&m_432, &mut u_432, &mut bp)
            .unwrap();
        assert!(
            div_432 < 1e-12,
            "[4,3,2] mixed-scale slab div = {div_432:e}"
        );
        let mean_ux_432: f64 = u_432.iter().map(|r| r[0]).sum::<f64>() / 24.0;
        assert!(
            (mean_ux_432 - 1.0 / 6.0).abs() < 1e-12,
            "[4,3,2] mean_ux = {mean_ux_432} vs 1/6"
        );
        let max_u_432 = u_432
            .iter()
            .flat_map(|r| r.iter())
            .fold(0.0_f64, |acc, &v| acc.max(v.abs()));
        assert!(
            max_u_432 <= 1.0 + 1e-12,
            "[4,3,2] projected velocity blew up: max = {max_u_432:e}"
        );

        // Independently calculated exact budget boundary for thin-grid [2,4,1] Pass 1b
        // longitudinal stripping (N = 8):
        // wrapper_pre(2N+N=24) + Pass1(2N=16) + Pass1b(scan N + fill N = 16)
        // + wrapper_post(2N=16) = 72 credits.
        let m_241 = uniform_model([2, 4, 1], [1.0; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let mut w_241 = CoupledHallWorkspace::for_model(&m_241).unwrap();
        let u_241_init: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, _, _] = m_241.induction().coordinates(s).unwrap();
                [if x == 0 { 1.0 } else { -1.0 }, 0.0, 0.0]
            })
            .collect();
        let expected_241_cost = 72u64;
        let mut u_241_short = u_241_init.clone();
        assert!(matches!(
            w_241.project_velocity_in_place(
                &m_241,
                &mut u_241_short,
                &mut HallCtBudget::new(expected_241_cost - 1)
            ),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!(u_241_short, u_241_init);
        let mut b_241_exact = HallCtBudget::new(expected_241_cost);
        let div_241 = w_241
            .project_velocity_in_place(&m_241, &mut u_241_short, &mut b_241_exact)
            .unwrap();
        assert_eq!(div_241, 0.0);
        assert_eq!(b_241_exact.spent(), expected_241_cost);
        assert_eq!(b_241_exact.remaining(), 0);
        assert_eq!(u_241_short, vec![[0.0; 3]; 8]);

        // Independently calculated exact budget boundary for thin-grid [4,2,1] Pass 3b slab FFT
        // packing (nx = 4) and modal restoration (nx - 1 = 3):
        // prep(16) + res_grid(16+8+24+16+24=88) + pressure(Pass1=8 + Pass2=8 + fwdFFT=48
        // + Pass2b_x=24 + Pass2b_y=24 + Pass3=8 + Pass3b(fill 8 + pack 4 + fft 24 + restore 3 = 39)
        // + Pass4=8 + invFFT=24 + Pass5=8 + recenter=8 + refine_zero_exit(16) + writeback=8 = 231)
        // + div(16) + energy(64) = 415.
        let m_slab_b = uniform_model(
            [4, 2, 1],
            [1.0; 3],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let x_pat = [1.0, 0.0, -1.0, 0.0];
        let b_slab_b: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let [x, y, _] = m_slab_b.induction().coordinates(s).unwrap();
                let sxy = if (x + y).is_multiple_of(2) { 1.0 } else { -1.0 };
                [0.0, 0.0, 2.0_f64.powi(20) * sxy + x_pat[x]]
            })
            .collect();
        let (mut s_sb, mut w_sb, _) = make_runner(m_slab_b, vec![[0.0; 3]; 8], b_slab_b.clone());
        let expected_sb_cost = 415u64;
        assert!(matches!(
            s_sb.advance(
                1.0,
                default_limits(),
                &mut w_sb,
                &mut HallCtBudget::new(expected_sb_cost - 1)
            ),
            Err(CoupledHallError::Induction(
                HallCtError::BudgetExhausted { .. }
            ))
        ));
        assert_eq!((s_sb.step(), s_sb.time()), (0, 0.0));
        assert_eq!(s_sb.flux(), b_slab_b.as_slice());
        let mut b_sb_exact = HallCtBudget::new(expected_sb_cost);
        let r_sb = s_sb
            .advance(1.0, default_limits(), &mut w_sb, &mut b_sb_exact)
            .unwrap();
        assert_eq!(r_sb.iterations, 0);
        assert_eq!(b_sb_exact.spent(), expected_sb_cost);
        assert_eq!(b_sb_exact.remaining(), 0);

        // Anisotropic [3,2,2] with h = [1, 2^40, 1] and cancelling solenoidal viscous field:
        // directional zero-mode filtering must prevent x rounding leakage from amplifying via k_y.
        let m_322 = uniform_model(
            [3, 2, 2],
            [1.0, 2.0_f64.powi(40), 1.0],
            [0.0, 0.0, 1.0],
            1.0,
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let bz_plane = [1.0, 0.0, 2.0_f64.powi(-54), 0.0, 0.0, 0.0];
        let f_x = [1.0, 0.0, 0.0];
        let mut u_322 = vec![[0.0; 3]; 12];
        let mut b_322 = vec![[0.0; 3]; 12];
        let az = m_322.spacing()[0] * m_322.spacing()[1];
        for s in 0..12 {
            let [x, y, z] = m_322.induction().coordinates(s).unwrap();
            let sign = if z == 0 { 1.0 } else { -1.0 };
            u_322[s] = [sign * f_x[x], 0.0, sign * (f_x[(x + 1) % 3] - f_x[x]) * 0.5];
            b_322[s] = [0.0, 0.0, az * bz_plane[x + 3 * y]];
        }
        let (mut s_322, mut w_322, mut b_budget_322) = make_runner(m_322, u_322, b_322);
        let r_322 = s_322
            .advance(
                2.0_f64.powi(-110),
                default_limits(),
                &mut w_322,
                &mut b_budget_322,
            )
            .unwrap();
        assert!(r_322.max_velocity_residual < 1e-12);
        let mean_bz_plane: f64 = bz_plane.iter().sum::<f64>() / 6.0;
        for (s, &p) in s_322.pressure().iter().enumerate() {
            let expected_p = -(bz_plane[s % 6] - mean_bz_plane);
            assert!(
                (p - expected_p).abs() < 1e-12,
                "anisotropic [3,2,2] site {s}: pressure {p} vs {expected_p}"
            );
        }

        // Solenoidal 3D viscous checkerboard on [2,2,2] with rho = 2^60, dt = 2^-120: exact
        // combined divergence vanishes across the 3 axes, so pressure must remain identically 0.
        let m_222 = uniform_model(
            [2, 2, 2],
            [1.0; 3],
            [0.0; 3],
            2.0_f64.powi(60),
            1.0,
            1.0,
            0.0,
            0.0,
        );
        let eps = 2.0_f64.powi(-52);
        let u_222: Vec<[f64; 3]> = (0..8)
            .map(|s| {
                let q = m_222.induction().coordinates(s).unwrap();
                let sign = if (q[0] + q[1] + q[2]).is_multiple_of(2) {
                    1.0
                } else {
                    -1.0
                };
                [sign, sign * eps, -sign * (1.0 + eps)]
            })
            .collect();
        let (mut s_222, mut w_222, mut b_222) = make_runner(m_222, u_222, vec![[0.0; 3]; 8]);
        let r_222 = s_222
            .advance(2.0_f64.powi(-120), default_limits(), &mut w_222, &mut b_222)
            .unwrap();
        assert!(r_222.max_velocity_residual < 1e-12);
        assert_eq!(s_222.pressure(), vec![0.0; 8].as_slice());

        // Equal-sized models with different material parameters must fail workspace fingerprint check.
        let m_other = uniform_model([5, 1, 1], [1.0; 3], [0.0; 3], 2.0, 1.0, 0.0, 0.0, 0.0);
        assert!(matches!(
            wp.project_velocity_in_place(&m_other, &mut u_dc, &mut bp),
            Err(CoupledHallError::WorkspaceMismatch)
        ));
    }

    #[test]
    fn spatially_varying_signed_hall_coefficient_converges_and_differs_from_mean() {
        // [4,4,4] grid with non-Nyquist excited mode and zero-mean signed Hall slabs (+0.3/-0.3):
        // the mean-coefficient preconditioner is Hall-free while the physical Hall curl is active.
        let lim = HallCtGridLimits { max_sites: 128 };
        let extents = [4, 4, 4];
        let hall_var: Vec<f64> = (0..64)
            .map(|s| if (s / 16) < 2 { 0.3 } else { -0.3 })
            .collect();
        let make_model = |hall_coefficient: Vec<f64>| {
            CoupledHallSpec {
                induction: HallCtSpec {
                    extents,
                    spacing: [0.5, 0.5, 0.5],
                    hall_coefficient,
                    resistivity: 0.02,
                },
                guide: [0.0, 0.0, 0.8],
                density: 1.0,
                permeability: 1.0,
                kinematic_viscosity: 0.01,
            }
            .build(lim)
            .unwrap()
        };
        let model_var = make_model(hall_var);
        let model_mean = make_model(vec![0.0; 64]);

        let pot: Vec<[f64; 3]> = (0..64)
            .map(|s| {
                let q = model_var.induction().coordinates(s).unwrap();
                let px = TAU * (q[0] as f64) / 4.0;
                let pz = TAU * (q[2] as f64) / 4.0;
                [0.05 * pz.cos(), 0.04 * (px + pz).sin(), 0.0]
            })
            .collect();
        let flux = model_var
            .induction()
            .flux_from_potential(&pot, model_var.guide_flux())
            .unwrap();
        let mut u: Vec<[f64; 3]> = (0..64)
            .map(|s| {
                let q = model_var.induction().coordinates(s).unwrap();
                let pz = TAU * (q[2] as f64) / 4.0;
                [0.04 * pz.sin(), 0.0, 0.0]
            })
            .collect();
        let mut ws_var = CoupledHallWorkspace::for_model(&model_var).unwrap();
        let mut budget = HallCtBudget::new(20_000_000);
        ws_var
            .project_velocity_in_place(&model_var, &mut u, &mut budget)
            .unwrap();

        let mut s_var = CoupledHallState::new(
            Arc::clone(&model_var),
            u.clone(),
            flux.clone(),
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        let mut s_mean =
            CoupledHallState::new(Arc::clone(&model_mean), u, flux, 0.0, 1e-12, 1e-12).unwrap();
        let mut ws_mean = CoupledHallWorkspace::for_model(&model_mean).unwrap();

        let r_var = s_var
            .advance(0.05, default_limits(), &mut ws_var, &mut budget)
            .unwrap();
        let r_mean = s_mean
            .advance(0.05, default_limits(), &mut ws_mean, &mut budget)
            .unwrap();
        assert!(r_var.energy.work_pairing_defect < 1e-13);
        assert!(r_var.energy.total_energy_defect < 1e-12);
        assert!(r_mean.energy.total_energy_defect < 1e-12);
        let diff = s_var
            .flux()
            .iter()
            .zip(s_mean.flux().iter())
            .flat_map(|(a, b)| a.iter().zip(b.iter()).map(|(x, y)| (x - y).abs()))
            .fold(0.0_f64, f64::max);
        assert!(
            diff > 1e-5,
            "variable Hall produced negligible change: {diff:e}"
        );
    }

    #[test]
    fn smallest_subnormal_timestep_retains_scaled_midpoint_half_dt() {
        let model = uniform_model(
            [2, 1, 1],
            [2.0_f64.powi(-512), 1.0, 1.0],
            [0.0; 3],
            1.0,
            1.0,
            2.0_f64.powi(50),
            0.0,
            0.0,
        );
        let (mut state, mut ws, mut budget) = make_runner(
            model,
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[0.0; 3]; 2],
        );
        let r = state
            .advance(f64::from_bits(1), default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(r.iterations, 1);
        assert!((state.velocity()[0][1] + 1.0 / 3.0).abs() < 1e-14);
        assert!((state.velocity()[1][1] - 1.0 / 3.0).abs() < 1e-14);
    }

    #[test]
    fn overflowing_magnetic_normalization_factor_preserves_zero_residual_viscous_step() {
        let model = uniform_model(
            [2, 1, 1],
            [2.0_f64.powi(-500), 2.0_f64.powi(500), 2.0_f64.powi(-500)],
            [0.0; 3],
            1.0,
            2.0_f64.powi(-600),
            2.0_f64.powi(-1000),
            0.0,
            0.0,
        );
        let (mut state, mut ws, mut budget) = make_runner(
            model,
            vec![[0.0, 1.0, 0.0], [0.0, -1.0, 0.0]],
            vec![[0.0; 3]; 2],
        );
        let r = state
            .advance(1.0, default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(r.iterations, 1);
        assert!((state.velocity()[0][1] + 1.0 / 3.0).abs() < 1e-14);
        assert!((state.velocity()[1][1] - 1.0 / 3.0).abs() < 1e-14);
    }

    #[test]
    fn endpoint_energy_overflow_in_err_refuses_getter_and_step_atomically() {
        let model = uniform_model([21, 1, 1], [1.0; 3], [0.0; 3], 2.0, 1.0, 0.0, 0.0, 0.0);
        let mut field = vec![[0.0; 3]; 21];
        field[0][1] = 2.0_f64.powi(512) - 2.0_f64.powi(459);
        field[1][1] = 2.0_f64.powi(485);
        field[2][1] = 2.0_f64.powi(485);
        field[3][1] = 2.0_f64.powi(485) - 2.0_f64.powi(433);
        for slot in &mut field[4..] {
            slot[1] = 2.0_f64.powi(457);
        }

        let (mut state_kin, mut ws, mut budget) =
            make_runner(Arc::clone(&model), field.clone(), vec![[0.0; 3]; 21]);
        assert!(matches!(
            state_kin.kinetic_energy(),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Energy
            )))
        ));
        assert!(matches!(
            state_kin.advance(1.0, default_limits(), &mut ws, &mut budget),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Energy
            )))
        ));
        assert_eq!((state_kin.step(), state_kin.time()), (0, 0.0));
        assert_eq!(state_kin.velocity(), field.as_slice());

        // Symmetric magnetic energy overflow via mu = 0.5 so (1 / (2 mu V)) == 1.0.
        let model_mag = uniform_model([21, 1, 1], [1.0; 3], [0.0; 3], 1.0, 0.5, 0.0, 0.0, 0.0);
        let (mut state_mag, mut ws_mag, mut budget_mag) =
            make_runner(model_mag, vec![[0.0; 3]; 21], field.clone());
        assert!(matches!(
            state_mag.magnetic_energy(),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Energy
            )))
        ));
        assert!(matches!(
            state_mag.advance(1.0, default_limits(), &mut ws_mag, &mut budget_mag),
            Err(CoupledHallError::Induction(HallCtError::NonFinite(
                HallCtStage::Energy
            )))
        ));
        assert_eq!((state_mag.step(), state_mag.time()), (0, 0.0));
        assert_eq!(state_mag.flux(), field.as_slice());
    }

    #[test]
    fn work_pairing_defect_bounds_published_work_sum_under_cancellation() {
        let model = uniform_model(
            [6, 1, 1],
            [1.0; 3],
            [2.0, 0.0, 0.0],
            2.0_f64.powi(160),
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let d = 2.0_f64.powi(-52);
        let s_u = 2.0_f64.powi(-50);
        let s_b = 2.0_f64.powi(50);
        let u = vec![
            [0.0, s_u * (1.0 + d), 0.0],
            [0.0; 3],
            [0.0, s_u * (1.0 + d), 0.0],
            [0.0; 3],
            [0.0; 3],
            [0.0; 3],
        ];
        let b = vec![
            [0.0; 3],
            [0.0, s_b * 2.0_f64.powi(60), 0.0],
            [0.0; 3],
            [0.0, s_b * (1.0 + d), 0.0],
            [0.0; 3],
            [0.0, s_b * (1.5 * d - d * d), 0.0],
        ];
        let (mut state, mut ws, mut budget) = make_runner(model, u.clone(), b.clone());
        let strict = CoupledHallLimits {
            max_iterations: NonZeroU32::new(4).unwrap(),
            velocity_residual: 1e-12,
            magnetic_residual: 1e-12,
            velocity_divergence: 1e-12,
            magnetic_divergence: 1e-12,
            energy_balance: 1e-28,
            relaxation: 1.0,
        };
        assert!(matches!(
            state.advance(1.0, strict, &mut ws, &mut budget),
            Err(CoupledHallError::WorkPairingExceeded { defect, .. }) if defect >= d
        ));
        assert_eq!((state.step(), state.time()), (0, 0.0));
        assert_eq!(state.velocity(), u.as_slice());
        assert_eq!(state.flux(), b.as_slice());

        let loose = CoupledHallLimits {
            energy_balance: 1e-12,
            ..strict
        };
        let receipt = state.advance(1.0, loose, &mut ws, &mut budget).unwrap();
        let published_sum =
            (receipt.energy.lorentz_work + receipt.energy.ideal_magnetic_work).abs();
        assert!(
            published_sum <= receipt.energy.work_pairing_defect,
            "published sum {published_sum:e} exceeded reported defect {:e}",
            receipt.energy.work_pairing_defect
        );
    }

    #[test]
    fn magnetic_only_large_timestep_wave_converges_without_back_substitution_cancellation() {
        let model = uniform_model(
            [4, 1, 1],
            [1.0; 3],
            [1.0, 0.0, 0.0],
            1.0,
            1.0,
            0.0,
            0.0,
            0.0,
        );
        let u = vec![[0.0; 3]; 4];
        let b = vec![
            [0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0],
            [0.0, -1.0, 0.0],
        ];
        let (mut state, mut ws, mut budget) = make_runner(model, u, b);
        let r = state
            .advance(2.0_f64.powi(600), default_limits(), &mut ws, &mut budget)
            .unwrap();
        assert_eq!(r.iterations, 1);
        assert!(r.max_velocity_residual < 1e-12);
        assert!(r.max_magnetic_residual < 1e-12);
        assert!(r.energy.total_energy_defect < 1e-12);
        let max_u = state
            .velocity()
            .iter()
            .map(|v| v[1].abs())
            .fold(0.0_f64, f64::max);
        assert!(
            max_u > 0.0 && max_u < 2.0_f64.powi(-596),
            "unexpected velocity amplitude {max_u:e}"
        );
    }

    #[test]
    fn mixed_scale_solenoidal_checkerboard_admits_and_projects_identically() {
        let h = 1.0 + 2.0_f64.powi(-52);
        let model = uniform_model([2, 2, 1], [h; 3], [0.0; 3], 1.0, 1.0, 0.0, 0.0, 0.0);
        let big = 2.0_f64.powi(200);
        let u = vec![
            [big, -big, 0.0],
            [1.0, -1.0, 0.0],
            [1.0, -1.0, 0.0],
            [big, -big, 0.0],
        ];
        let orig = u.clone();
        let state = CoupledHallState::new(
            Arc::clone(&model),
            u.clone(),
            vec![[0.0; 3]; 4],
            0.0,
            1e-12,
            1e-12,
        )
        .unwrap();
        assert_eq!(state.velocity_divergence(), 0.0);

        let mut ws = CoupledHallWorkspace::for_model(&model).unwrap();
        let mut budget = HallCtBudget::new(100_000);
        let mut u_proj = u;
        let div = ws
            .project_velocity_in_place(&model, &mut u_proj, &mut budget)
            .unwrap();
        assert_eq!(div, 0.0);
        assert_eq!(u_proj, orig);
    }
}

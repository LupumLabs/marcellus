//! Immutable physical data: ring, materials, rate laws, stepping and regime.
//!
//! Formulas for radius, slip, Reynolds number and film transfer come from
//! [`crate::stokes`]. This module adds only the validated records and the
//! rate law `R(s, c)` of each [`Kinetics`] variant.

use std::f64::consts::PI;

use super::{Grain, GrainId, SuspensionError};
use crate::{
    NumericalError,
    periodic::PeriodicTransport,
    positive,
    scaled::{ExactDyadic, Scaled},
    stokes,
};

/// Boltzmann constant k_B (J/K), exact SI value.
const BOLTZMANN: f64 = 1.380_649e-23;

fn nonnegative(value: f64, name: &'static str) -> Result<(), NumericalError> {
    if value.is_finite() && value >= 0.0 {
        Ok(())
    } else {
        Err(NumericalError::Parameter(name))
    }
}

fn finite(value: f64) -> Result<f64, NumericalError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(NumericalError::Nonfinite)
    }
}

/// Solid material of every grain: a compact, nonporous sphere.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Solid {
    molar_mass: f64,
    density: f64,
}

impl Solid {
    /// Units: molar mass `M` (kg/mol), solid density `ρ_s` (kg/m³).
    pub fn new(molar_mass: f64, density: f64) -> Result<Self, NumericalError> {
        positive(molar_mass, "molar mass")?;
        positive(density, "solid density")?;
        positive(density / molar_mass, "solid molar density")?;
        Ok(Self {
            molar_mass,
            density,
        })
    }

    /// Solid molar density `C_s = ρ_s / M` (mol/m³).
    pub fn molar_density(&self) -> f64 {
        self.density / self.molar_mass
    }

    /// Radius `a = (3 s M / (4π ρ_s))^{1/3}` (m) of a grain with stock `s` (mol).
    pub fn radius(&self, stock: f64) -> Result<f64, NumericalError> {
        stokes::grain_radius(stock, self.molar_mass, self.density)
    }
}

/// Carrier fluid. The ring is one periodic cell of an inclined straight channel.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Fluid {
    viscosity: f64,
    density: f64,
    gravity_along_ring: f64,
    temperature: f64,
}

impl Fluid {
    /// Units: viscosity `η` (Pa·s), density `ρ_f` (kg/m³), signed axial
    /// acceleration `g_∥` (m/s²), temperature `T` (K).
    pub fn new(
        viscosity: f64,
        density: f64,
        gravity_along_ring: f64,
        temperature: f64,
    ) -> Result<Self, NumericalError> {
        positive(viscosity, "viscosity")?;
        positive(density, "fluid density")?;
        if !gravity_along_ring.is_finite() {
            return Err(NumericalError::Parameter("gravity along the ring"));
        }
        positive(temperature, "temperature")?;
        Ok(Self {
            viscosity,
            density,
            gravity_along_ring,
            temperature,
        })
    }

    /// Derived `Δρ = ρ_s − ρ_f` (kg/m³). No second stored value exists.
    pub fn density_difference(&self, solid: &Solid) -> f64 {
        solid.density - self.density
    }

    /// Signed Stokes slip `U(a) = 2 Δρ g_∥ a² / (9 η)` (m/s).
    pub fn slip_velocity(&self, solid: &Solid, radius: f64) -> Result<f64, NumericalError> {
        stokes::settling_velocity(
            radius,
            self.density_difference(solid),
            self.gravity_along_ring,
            self.viscosity,
        )
    }

    /// Particle Reynolds number `Re_p = 2 a |U| ρ_f / η`.
    pub fn particle_reynolds(&self, radius: f64, slip: f64) -> Result<f64, NumericalError> {
        stokes::particle_reynolds(radius, slip, self.density, self.viscosity)
    }

    /// Schmidt number `Sc = η / (ρ_f D_m)` for molecular diffusivity `D_m`.
    /// Refuses a result that overflows or rounds to zero.
    pub fn schmidt(&self, diffusivity: f64) -> Result<f64, NumericalError> {
        positive(diffusivity, "molecular diffusivity")?;
        Scaled::new(self.viscosity)
            .div(Scaled::new(self.density))
            .div(Scaled::new(diffusivity))
            .round()
    }

    /// Gravitational Péclet number `Pe_B = (4π/3) |Δρ g_∥| a⁴ / (k_B T)`.
    /// Exact zero factors give zero; a nonzero result outside the range refuses.
    pub fn brownian_peclet(&self, solid: &Solid, radius: f64) -> Result<f64, NumericalError> {
        nonnegative(radius, "sphere radius")?;
        let difference = self.density_difference(solid).abs();
        let gravity = self.gravity_along_ring.abs();
        if difference == 0.0 || gravity == 0.0 || radius == 0.0 {
            return Ok(0.0);
        }
        let square = Scaled::new(radius).mul(Scaled::new(radius));
        Scaled::new(4.0)
            .mul(Scaled::new(PI))
            .div(Scaled::new(3.0))
            .mul(Scaled::new(difference))
            .mul(Scaled::new(gravity))
            .mul(square)
            .mul(square)
            .div(Scaled::new(BOLTZMANN))
            .div(Scaled::new(self.temperature))
            .round()
    }
}

/// Sherwood correlation `Sh(Pe_p)` for the film coefficient `k_m = Sh D_m / (2a)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sherwood {
    /// `Sh = 2`: pure diffusion into fluid at rest.
    Stagnant,
    /// `Sh = 1 + (1 + Pe_p)^{1/3}`: rigid sphere in Stokes flow (Clift et al.).
    CreepingFlow,
    /// `Sh = 2 + 0.6 Re_p^{1/2} Sc^{1/3}`: evaporating drops; not consistent with Stokes drag.
    RanzMarshall,
}

/// Dissolution law `R(s, c) >= 0` (mol/s) of one grain.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Kinetics {
    /// `R = λ s`. Rate `λ` (1/s).
    FirstOrder {
        /// First-order rate `λ` (1/s), nonnegative.
        rate: f64,
    },
    /// `R = 4π a² k`. Zero-order surface flux `k` (mol/(m²·s)).
    SurfaceSink {
        /// Surface flux `k` (mol/(m²·s)), nonnegative.
        flux: f64,
    },
    /// `R = 4π a D_m c_sat`: Sh = 2 into a sink at zero concentration.
    DiffusionSink {
        /// Molecular diffusivity `D_m` (m²/s), positive.
        diffusivity: f64,
        /// Saturation concentration `c_sat` (mol/m³), nonnegative.
        saturation: f64,
    },
    /// `R = 4π a² k_eff (c_sat − c)_+` with `1/k_eff = 1/k_s + 2a/(Sh D_m)`.
    MassTransfer {
        /// Molecular diffusivity `D_m` (m²/s), positive.
        diffusivity: f64,
        /// Saturation concentration `c_sat` (mol/m³), nonnegative.
        saturation: f64,
        /// Linear surface rate constant `k_s` (m/s); `None` is diffusion-limited.
        surface_rate: Option<f64>,
        /// Film correlation.
        sherwood: Sherwood,
    },
}

impl Kinetics {
    fn validate(&self) -> Result<(), NumericalError> {
        match *self {
            Self::FirstOrder { rate } => nonnegative(rate, "first-order rate"),
            Self::SurfaceSink { flux } => nonnegative(flux, "surface flux"),
            Self::DiffusionSink {
                diffusivity,
                saturation,
            } => {
                positive(diffusivity, "molecular diffusivity")?;
                nonnegative(saturation, "saturation concentration")
            }
            Self::MassTransfer {
                diffusivity,
                saturation,
                surface_rate,
                ..
            } => {
                positive(diffusivity, "molecular diffusivity")?;
                nonnegative(saturation, "saturation concentration")?;
                match surface_rate {
                    Some(rate) => positive(rate, "surface rate constant"),
                    None => Ok(()),
                }
            }
        }
    }

    /// True if the grain flow has a closed form (the three sink laws).
    pub fn is_closed_form(&self) -> bool {
        !matches!(self, Self::MassTransfer { .. })
    }
}

/// Sub-step control and event localization. All fields are validated by [`Model::new`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Stepping {
    /// Upper bound on one sub-step (s).
    pub max_substep: f64,
    /// Upper bound on `(|v| + |U|) τ / h`; an accuracy rule for the deposit point.
    pub max_cell_fraction: f64,
    /// Localization stops when `hi − lo` is at most this width (s).
    pub event_time_tolerance: f64,
    /// Maximum localization trials per delay.
    pub max_event_iterations: u32,
}

/// Admitted regime, checked once at construction. Each group decreases with stock.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Regime {
    /// Upper bound on `Re_p(a0)` for Stokes drag.
    pub max_particle_reynolds: f64,
    /// Upper bound on `a0 / R_c`, with `R_c = (A_c / π)^{1/2}`.
    pub max_radius_ratio: f64,
    /// Lower bound on `Pe_B(a_min)`, with `a_min = a(residual)`.
    pub min_brownian_peclet: f64,
}

impl Regime {
    pub(super) fn check(&self, model: &Model, grains: &[Grain]) -> Result<(), SuspensionError> {
        for value in [
            self.max_particle_reynolds,
            self.max_radius_ratio,
            self.min_brownian_peclet,
        ] {
            nonnegative(value, "regime bound")?;
        }
        let refuse = |what, value: f64, outside: bool| match outside {
            true => Err(SuspensionError::Regime { what, value }),
            false => Ok(()),
        };
        let channel = Scaled::new(model.cross_section.sqrt()).div(Scaled::new(PI.sqrt()));
        for grain in grains {
            let radius = model.solid.radius(grain.stock)?;
            let slip = model.fluid.slip_velocity(&model.solid, radius)?;
            let reynolds = model.fluid.particle_reynolds(radius, slip)?;
            let what = "particle Reynolds number";
            refuse(what, reynolds, reynolds > self.max_particle_reynolds)?;
            let ratio = Scaled::new(radius).div(channel).round()?;
            refuse(
                "radius to channel ratio",
                ratio,
                ratio > self.max_radius_ratio,
            )?;
        }
        let smallest = model.solid.radius(model.residual)?;
        let peclet = model.fluid.brownian_peclet(&model.solid, smallest)?;
        let what = "Brownian Péclet number at the residual radius";
        refuse(what, peclet, peclet < self.min_brownian_peclet)?;
        Ok(())
    }
}

/// Immutable model: ring transport, channel section, materials, residual and stepping.
pub struct Model {
    transport: PeriodicTransport,
    cross_section: f64,
    solid: Solid,
    fluid: Fluid,
    residual: f64,
    stepping: Stepping,
}

impl Model {
    /// Units: cross-section `A_c` (m²), residual threshold `s_min` (mol), positive.
    pub fn new(
        transport: PeriodicTransport,
        cross_section: f64,
        solid: Solid,
        fluid: Fluid,
        residual: f64,
        stepping: Stepping,
    ) -> Result<Self, SuspensionError> {
        positive(cross_section, "cross-section")?;
        positive(residual, "residual stock")?;
        positive(stepping.max_substep, "maximum sub-step")?;
        positive(stepping.max_cell_fraction, "maximum cell fraction")?;
        nonnegative(stepping.event_time_tolerance, "event time tolerance")?;
        let model = Self {
            transport,
            cross_section,
            solid,
            fluid,
            residual,
            stepping,
        };
        positive(model.cell_volume(), "cell volume")?;
        positive(model.spacing(), "cell spacing")?;
        Ok(model)
    }

    /// The exact field flow `exp(τA)`.
    pub fn transport(&self) -> &PeriodicTransport {
        &self.transport
    }

    /// Solid material.
    pub fn solid(&self) -> Solid {
        self.solid
    }

    /// Carrier fluid.
    pub fn fluid(&self) -> Fluid {
        self.fluid
    }

    /// Extinction threshold `s_min` (mol).
    pub fn residual(&self) -> f64 {
        self.residual
    }

    /// Sub-step control.
    pub fn stepping(&self) -> Stepping {
        self.stepping
    }

    /// Cell volume `V_c = A_c h` (m³).
    pub(super) fn cell_volume(&self) -> f64 {
        self.cross_section * self.spacing()
    }

    pub(super) fn spacing(&self) -> f64 {
        self.transport.length() / self.transport.cells() as f64
    }

    pub(super) fn validate(&self, kinetics: &Kinetics) -> Result<(), SuspensionError> {
        kinetics.validate()?;
        if !kinetics.is_closed_form() && self.transport.diffusivity() == 0.0 {
            return Err(SuspensionError::Regime {
                what: "axial diffusivity for field-coupled dissolution",
                value: 0.0,
            });
        }
        Ok(())
    }

    /// Left cell, right cell and fraction `f` of the barycentric weights at `x`.
    pub(super) fn stencil(&self, position: f64) -> (usize, usize, f64) {
        let cells = self.transport.cells();
        let coordinate = position / self.transport.length() * cells as f64;
        let floor = coordinate.floor();
        let left = (floor as usize) % cells;
        (left, (left + 1) % cells, coordinate - floor)
    }

    /// `c = w(x)ᵀ n / V_c` (mol/m³).
    ///
    /// Carry the weighted sum through division before rounding; refuse nonzero range loss.
    pub(super) fn concentration(
        &self,
        field: &[f64],
        position: f64,
    ) -> Result<f64, NumericalError> {
        let (left, right, fraction) = self.stencil(position);
        let weighted = |amount, weight| {
            Scaled::word(amount)
                .zip(Scaled::word(weight))
                .map(|(amount, weight)| amount.mul(weight))
        };
        let left = finite(field[left])?;
        let right = finite(field[right])?;
        let volume = self.cell_volume();
        if left == right {
            let concentration = finite(left / volume)?;
            return if concentration == 0.0 && left != 0.0 {
                Err(NumericalError::Nonfinite)
            } else {
                Ok(concentration)
            };
        }
        let sampled = Scaled::total([weighted(left, 1.0 - fraction), weighted(right, fraction)])
            .map(|amount| amount.div(Scaled::new(volume)));
        if let Some(sampled) = sampled
            && (-1021..=1022).contains(&sampled.exponent())
        {
            return sampled.round();
        }

        // Exact complement preserves constants and subnormal tie decisions.
        let left = ExactDyadic::word(left);
        let increment = ExactDyadic::word(right).sub(left.clone());
        left.add(ExactDyadic::word(fraction).mul(increment))
            .div_round(ExactDyadic::word(volume))
    }

    /// Wrap onto `[0, L)`; `rem_euclid` can round to `L`, which maps to zero.
    pub(super) fn wrap(&self, position: f64) -> Result<f64, NumericalError> {
        let position = finite(position)?;
        let wrapped = position.rem_euclid(self.transport.length());
        Ok(if wrapped == self.transport.length() {
            0.0
        } else {
            wrapped
        })
    }

    /// Signed slip `U(a(s))` (m/s).
    pub(super) fn slip(&self, stock: f64) -> Result<f64, NumericalError> {
        let radius = self.solid.radius(stock)?;
        self.fluid.slip_velocity(&self.solid, radius)
    }

    /// Rate `R(s, c)` (mol/s) of one law at stock `s` and sampled concentration `c`.
    pub(super) fn rate(
        &self,
        kinetics: Kinetics,
        stock: f64,
        concentration: f64,
    ) -> Result<f64, NumericalError> {
        let radius = self.solid.radius(stock)?;
        match kinetics {
            Kinetics::FirstOrder { rate } => {
                if rate == 0.0 || stock == 0.0 {
                    return Ok(0.0);
                }
                Scaled::new(rate).mul(Scaled::new(stock)).round()
            }
            Kinetics::SurfaceSink { flux } => {
                if flux == 0.0 || radius == 0.0 {
                    return Ok(0.0);
                }
                Scaled::new(4.0)
                    .mul(Scaled::new(PI))
                    .mul(Scaled::new(radius))
                    .mul(Scaled::new(radius))
                    .mul(Scaled::new(flux))
                    .round()
            }
            Kinetics::DiffusionSink {
                diffusivity,
                saturation,
            } => stokes::sherwood_dissolution_rate(diffusivity, radius, 2.0, None, saturation, 0.0),
            Kinetics::MassTransfer {
                diffusivity,
                saturation,
                surface_rate,
                sherwood,
            } => {
                let slip = self.fluid.slip_velocity(&self.solid, radius)?;
                let number = match sherwood {
                    Sherwood::Stagnant => 2.0,
                    Sherwood::CreepingFlow => {
                        let peclet = if slip == 0.0 || radius == 0.0 {
                            0.0
                        } else {
                            Scaled::new(2.0)
                                .mul(Scaled::new(radius))
                                .mul(Scaled::new(slip.abs()))
                                .div(Scaled::new(diffusivity))
                                .round()?
                        };
                        stokes::creeping_flow_sherwood(peclet)?
                    }
                    Sherwood::RanzMarshall => stokes::ranz_marshall(
                        self.fluid.particle_reynolds(radius, slip)?,
                        self.fluid.schmidt(diffusivity)?,
                    )?,
                };
                stokes::sherwood_dissolution_rate(
                    diffusivity,
                    radius,
                    number,
                    surface_rate,
                    saturation,
                    concentration,
                )
            }
        }
    }
}

/// Immutable rate-law table, indexed by grain id.
#[derive(Debug, Clone, Copy)]
pub(super) struct Laws([Option<Kinetics>; GrainId::LIMIT as usize]);

impl Default for Laws {
    fn default() -> Self {
        Self([None; GrainId::LIMIT as usize])
    }
}

impl Laws {
    pub(super) fn insert(&mut self, grain: GrainId, kinetics: Kinetics) {
        self.0[usize::from(grain.get())] = Some(kinetics);
    }

    pub(super) fn get(&self, grain: GrainId) -> Result<Kinetics, SuspensionError> {
        match self.0[usize::from(grain.get())] {
            Some(kinetics) => Ok(kinetics),
            None => Err(SuspensionError::UnknownGrain { grain }),
        }
    }
}

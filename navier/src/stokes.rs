//! Steady periodic Stokes modes and single-sphere closures in SI units.
//!
//! Available with the `simulation` feature. [`solve_mode`] solves one
//! steady periodic Fourier mode for complex velocity and pressure coefficients.
//! Supply conjugate-symmetric force coefficients at opposite wave vectors to
//! represent a real field. See [`crate::cartesian`] for transient staggered-grid
//! solvers on periodic boxes and no-slip channels.
//!
//! ## Sphere closures
//!
//! Use [`sphere_radius`] or [`grain_radius`] for geometry,
//! [`stokes_drag_coefficient`], [`stokes_mobility`] and [`settling_velocity`] for
//! drag and slip, and [`sherwood_mass_transfer`] and [`dissolution_rate`] for
//! film transfer and dissolution. [`series_mass_transfer`] combines film and
//! surface rate coefficients.
//!
//! The Stokes closures assume creeping flow past a rigid no-slip sphere in an
//! unbounded Newtonian fluid with a quiescent or uniform far field. Slip is the
//! grain velocity relative to the undisturbed fluid. Use [`particle_reynolds`]
//! and [`creeping_flow`] to check that the diameter-based particle Reynolds
//! number `Re_p = 2 a |v_slip| ρ_f/η` is within your limit for creeping flow.
//! In a periodic cell of length `L`, image spheres add a drag correction of
//! order `a/L` beyond the unbounded-fluid model (Hasimoto 1959, J. Fluid Mech.
//! 5:317).
//!
//! ## Floating-point range
//!
//! The radius, drag, mobility, settling, Reynolds, mass-transfer and dissolution
//! formulas above use a separate exponent where needed to avoid intermediate
//! overflow and underflow. Numerical regressions compare with the exact
//! formula over the input words, using binary64 [`PI`] for π. They check
//! accuracy to four ulps on the bit-stable radius paths documented on
//! [`sphere_radius`] and [`grain_radius`] and to one ulp on the other paths.
//! An exact zero returns zero. A nonzero scaled result that overflows or
//! rounds to zero returns [`NumericalError::Nonfinite`]. Close to either
//! threshold, the scaled approximation can change the range classification.
//! See [`ranz_marshall`] and
//! [`creeping_flow_sherwood`] for the range of each Sherwood correlation.

use std::f64::consts::PI;

use crate::{Complex64, NumericalError, positive, scaled::Scaled};

/// Velocity and pressure coefficients of one steady periodic Fourier mode.
#[derive(Debug, Clone, Copy)]
pub struct StokesMode {
    /// The three Cartesian velocity coefficients, in m/s.
    pub velocity: [Complex64; 3],
    /// The pressure coefficient, in Pa, with zero pressure at zero wave number.
    pub pressure: Complex64,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum StokesError {
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    #[error("steady periodic Stokes requires zero mean force; provide a separate balance")]
    MeanForce,
}

/// Solve `0 = -i k p - η |k|² u + f` and `k·u = 0` for one steady periodic mode.
///
/// Use the continuum wave vector `k` in rad/m, dynamic viscosity in Pa·s,
/// and the Fourier coefficient of the body force per unit volume in N/m³.
/// The result contains velocity in m/s and pressure in Pa.
///
/// At `k = 0`, the solver requires exactly zero force, fixes pressure to zero
/// and takes velocity from `mean_velocity`. The mean velocity must be finite
/// for every call and supplies the velocity of the zero mode only.
///
/// # Errors
///
/// Returns [`StokesError::MeanForce`] for a nonzero force at `k = 0`. The
/// viscosity must be positive and all input and output components finite.
/// For a nonzero `k`, both `|k|²` and `η |k|²` must round to positive finite
/// binary64 values.
pub fn solve_mode(
    k: [f64; 3],
    force: [Complex64; 3],
    viscosity: f64,
    mean_velocity: [f64; 3],
) -> Result<StokesMode, StokesError> {
    let mode =
        ::stokes::solve_mode(k, force, viscosity, mean_velocity).map_err(|error| match error {
            ::stokes::StokesError::Parameter(name) => NumericalError::Parameter(name).into(),
            ::stokes::StokesError::Nonfinite => NumericalError::Nonfinite.into(),
            ::stokes::StokesError::MeanForce => StokesError::MeanForce,
        })?;
    Ok(StokesMode {
        velocity: mode.velocity,
        pressure: mode.pressure,
    })
}

fn nonnegative(x: f64, name: &'static str) -> Result<(), NumericalError> {
    if x.is_finite() && x >= 0.0 {
        Ok(())
    } else {
        Err(NumericalError::Parameter(name))
    }
}

fn finite(x: f64, name: &'static str) -> Result<(), NumericalError> {
    if x.is_finite() {
        Ok(())
    } else {
        Err(NumericalError::Parameter(name))
    }
}

fn finite_result(x: f64) -> Result<f64, NumericalError> {
    if x.is_finite() {
        Ok(x)
    } else {
        Err(NumericalError::Nonfinite)
    }
}

/// Product of finite nonzero words, without range loss.
fn product(words: &[f64]) -> Scaled {
    words
        .iter()
        .fold(Scaled::ONE, |acc, &word| acc.mul(Scaled::new(word)))
}

/// a = (3V/(4π))^{1/3} of a positive volume V.
fn radius_of(volume: Scaled) -> Result<f64, NumericalError> {
    volume
        .mul(Scaled::new(3.0))
        .div(product(&[4.0, PI]))
        .cbrt()
        .round()
}

/// Radius of a sphere with volume V: a = (3V/(4π))^{1/3}.
///
/// Units: V (m³) → a (m). Zero volume gives zero radius. Refuses a
/// negative or nonfinite volume. Valid only for a spherical grain. Every
/// positive volume, subnormal included, has a positive normal radius.
///
/// A normal V uses the binary64 formula ∛V · ∛(3/(4π)), within 4 ulps.
/// The suspension lane depends on these words, so they stay bit-stable. A
/// subnormal V uses the range-safe path of the module contract.
pub fn sphere_radius(volume: f64) -> Result<f64, NumericalError> {
    nonnegative(volume, "volume")?;
    if volume == 0.0 {
        return Ok(0.0);
    }
    if volume.is_normal() {
        // ∛V ≥ 2.8e-103 and ∛(3/(4π)) < 1: no overflow or underflow.
        return Ok(volume.cbrt() * (0.75 / PI).cbrt());
    }
    radius_of(Scaled::new(volume))
}

/// Radius of a compact spherical grain from its solid stock.
///
/// V = s M/ρ_s and a = (3V/(4π))^{1/3}. Units: s (mol), M (kg/mol),
/// ρ_s (kg/m³) → a (m). Zero stock gives zero radius. Refuses negative
/// stock and a nonpositive molar mass or density. Assumes a nonporous
/// sphere; a faceted crystal has a different surface area. A positive stock
/// never gives zero; a radius that overflows is refused.
///
/// If s M and V are normal binary64 words, a is [`sphere_radius`] of the
/// word V (bit-stable, within 4 ulps). Otherwise V may leave the binary64
/// range while a stays in it; a then follows the module range contract.
pub fn grain_radius(
    stock_moles: f64,
    molar_mass: f64,
    solid_density: f64,
) -> Result<f64, NumericalError> {
    nonnegative(stock_moles, "stock")?;
    positive(molar_mass, "molar mass")?;
    positive(solid_density, "solid density")?;
    if stock_moles == 0.0 {
        return Ok(0.0);
    }
    let mass = stock_moles * molar_mass;
    let volume = mass / solid_density;
    if mass.is_normal() && volume.is_normal() {
        return sphere_radius(volume);
    }
    radius_of(product(&[stock_moles, molar_mass]).div(Scaled::new(solid_density)))
}

/// Stokes drag coefficient of a sphere: ζ = 6 π η a.
///
/// The drag force is F = −ζ v_slip. Units: a (m), η (Pa·s) → ζ (N·s/m).
/// Zero radius gives zero drag. Valid for creeping flow (Re_p ≪ 1) past a
/// rigid no-slip sphere in unbounded fluid. The first inertial correction
/// is the Oseen factor 1 + 3 Re_p/16. Range: see the module docs.
pub fn stokes_drag_coefficient(radius: f64, viscosity: f64) -> Result<f64, NumericalError> {
    nonnegative(radius, "sphere radius")?;
    positive(viscosity, "viscosity")?;
    if radius == 0.0 {
        return Ok(0.0);
    }
    product(&[6.0, PI, viscosity, radius]).round()
}

/// Stokes mobility of a sphere is μ = 1/(6 π η a).
///
/// A steady force F gives the slip velocity v_slip = μ F. Radius a is in
/// metres, viscosity η in Pa·s, and mobility μ in m/(N·s). The sphere must
/// have positive radius and follows the regime of [`stokes_drag_coefficient`].
/// The reciprocal is taken before rounding, so mobility can be representable
/// when drag overflows. The module's range rules apply to mobility itself.
pub fn stokes_mobility(radius: f64, viscosity: f64) -> Result<f64, NumericalError> {
    nonnegative(radius, "sphere radius")?;
    if radius == 0.0 {
        return Err(NumericalError::Parameter("zero radius (infinite mobility)"));
    }
    positive(viscosity, "viscosity")?;
    Scaled::ONE
        .div(product(&[6.0, PI, viscosity, radius]))
        .round()
}

/// Terminal Stokes settling velocity: v = 2 Δρ g a²/(9 η).
///
/// Δρ = ρ_s − ρ_f (kg/m³) and g (m/s²) are signed components along one
/// axis. The result is the slip velocity along that axis (m/s); the sign of
/// Δρ g carries. Zero radius, Δρ or g gives zero. At this velocity the
/// Stokes drag balances the buoyant weight: 6 π η a v = (4/3) π a³ Δρ g.
/// Valid only for Re_p ≪ 1; check the result with [`particle_reynolds`].
/// The grain reaches it after a few relaxation times 2 ρ_s a²/(9 η).
/// Added mass and history forces are absent. a² can leave the binary64
/// range while v stays in it; see the module range contract.
pub fn settling_velocity(
    radius: f64,
    density_difference: f64,
    gravity: f64,
    viscosity: f64,
) -> Result<f64, NumericalError> {
    nonnegative(radius, "sphere radius")?;
    finite(density_difference, "density difference")?;
    finite(gravity, "gravity")?;
    positive(viscosity, "viscosity")?;
    if radius == 0.0 || density_difference == 0.0 || gravity == 0.0 {
        return Ok(0.0);
    }
    product(&[2.0, density_difference, gravity, radius, radius])
        .div(product(&[9.0, viscosity]))
        .round()
}

/// Particle Reynolds number: Re_p = 2 a |v| ρ_f/η.
///
/// Uses the diameter 2a and the slip speed |v|. Units: a (m), v (m/s),
/// ρ_f (kg/m³), η (Pa·s) → dimensionless. Use it with [`creeping_flow`] to
/// check the regime of the sphere closures in this module. Zero radius or
/// speed gives zero. A nonzero Re_p that rounds to zero is refused, so a
/// refused regime check never passes as creeping flow. Range: see the
/// module docs.
pub fn particle_reynolds(
    radius: f64,
    speed: f64,
    fluid_density: f64,
    viscosity: f64,
) -> Result<f64, NumericalError> {
    nonnegative(radius, "sphere radius")?;
    finite(speed, "speed")?;
    positive(fluid_density, "fluid density")?;
    positive(viscosity, "viscosity")?;
    if radius == 0.0 || speed == 0.0 {
        return Ok(0.0);
    }
    product(&[2.0, radius, speed.abs(), fluid_density])
        .div(Scaled::new(viscosity))
        .round()
}

/// True if `reynolds` is finite and not more than `limit`.
///
/// The Stokes closures need Re_p ≪ 1. The caller selects the limit. For
/// example, a limit of 0.1 keeps the Oseen drag correction 3 Re_p/16 below
/// 2 %. NaN and infinities give false.
pub fn creeping_flow(reynolds: f64, limit: f64) -> bool {
    reynolds.is_finite() && reynolds <= limit
}

/// Mass-transfer coefficient of a sphere: k_m = Sh D/(2a).
///
/// The Sherwood number Sh uses the diameter 2a. Units: D (m²/s), a (m) →
/// k_m (m/s). Sh = 2 is steady pure diffusion from a sphere into quiescent
/// unbounded fluid. It equals the Nernst–Brunner film model with film
/// thickness a, so k_m = D/a. [`ranz_marshall`] gives the standard
/// forced-convection value. Refuses zero radius and a nonpositive D or Sh.
/// 2a can overflow while k_m stays in range; see the module range contract.
pub fn sherwood_mass_transfer(
    diffusivity: f64,
    radius: f64,
    sherwood: f64,
) -> Result<f64, NumericalError> {
    positive(diffusivity, "diffusivity")?;
    positive(radius, "sphere radius")?;
    positive(sherwood, "Sherwood number")?;
    product(&[sherwood, diffusivity])
        .div(product(&[2.0, radius]))
        .round()
}

/// Ranz–Marshall Sherwood number: Sh = 2 + 0.6 Re^{1/2} Sc^{1/3}.
///
/// Re is the diameter-based particle Reynolds number and Sc = η/(ρ_f D) is
/// the Schmidt number. Re = 0 gives the pure-diffusion value Sh = 2. The
/// correlation is empirical; it comes from drops that evaporate in air. For
/// Re_p ≪ 1 and a large Péclet number Pe = Re Sc, the Levich
/// convective-diffusion asymptote is Sh ∝ Pe^{1/3} (Levich 1962,
/// Physicochemical Hydrodynamics). Ranz–Marshall has a different Re
/// exponent there. Refuses negative or nonfinite inputs. Every finite input
/// gives Sh in [2, 4.6e256]: the product term cannot overflow, and a product
/// that underflows is below the rounding of the leading 2.
///
/// Ranz, W. E. and Marshall, W. R. (1952), Evaporation from drops,
/// Chem. Eng. Prog. 48:141.
pub fn ranz_marshall(reynolds: f64, schmidt: f64) -> Result<f64, NumericalError> {
    nonnegative(reynolds, "Reynolds number")?;
    nonnegative(schmidt, "Schmidt number")?;
    finite_result(2.0 + 0.6 * reynolds.sqrt() * schmidt.cbrt())
}

/// Transport-controlled dissolution rate of a sphere (mol/s).
///
/// Noyes–Whitney/Nernst–Brunner law: ṅ = k_m 4π a² max(c_sat − c_loc, 0).
/// Units: k_m (m/s), a (m), c_sat and c_loc (mol/m³) → ṅ (mol/s). The
/// result is not negative. Saturated or supersaturated fluid gives zero;
/// this law does not model growth. Zero k_m or radius gives zero. Assumes a
/// fast surface reaction, a quasi-steady boundary layer (a changes slowly
/// relative to a²/D) and a dilute interface flux (no Stefan flow). Refuses
/// negative or nonfinite inputs. The deficit c_sat − c_loc is exact; range:
/// see the module docs.
///
/// Noyes, A. A. and Whitney, W. R. (1897), J. Am. Chem. Soc. 19:930.
/// Nernst, W. (1904) and Brunner, E. (1904), Z. Phys. Chem. 47.
pub fn dissolution_rate(
    mass_transfer: f64,
    radius: f64,
    saturation: f64,
    local: f64,
) -> Result<f64, NumericalError> {
    nonnegative(mass_transfer, "mass-transfer coefficient")?;
    nonnegative(radius, "sphere radius")?;
    nonnegative(saturation, "saturation concentration")?;
    nonnegative(local, "local concentration")?;
    if saturation <= local || mass_transfer == 0.0 || radius == 0.0 {
        return Ok(0.0);
    }
    let Some(deficit) = Scaled::sum(saturation, -local) else {
        return Ok(0.0);
    };
    product(&[4.0, PI, mass_transfer, radius, radius])
        .mul(deficit)
        .round()
}

/// Compose film and optional surface conductances before rounding the rate.
pub(crate) fn sherwood_dissolution_rate(
    diffusivity: f64,
    radius: f64,
    sherwood: f64,
    surface_rate: Option<f64>,
    saturation: f64,
    local: f64,
) -> Result<f64, NumericalError> {
    positive(diffusivity, "diffusivity")?;
    nonnegative(radius, "sphere radius")?;
    positive(sherwood, "Sherwood number")?;
    if let Some(surface) = surface_rate {
        positive(surface, "surface rate constant")?;
    }
    nonnegative(saturation, "saturation concentration")?;
    nonnegative(local, "local concentration")?;
    if saturation <= local || radius == 0.0 {
        return Ok(0.0);
    }
    let film = product(&[2.0, PI, radius, sherwood, diffusivity]);
    let conductance = match surface_rate {
        Some(surface) => {
            let surface = product(&[4.0, PI, radius, radius, surface]);
            let Some(total) = Scaled::total([Some(surface), Some(film)]) else {
                return Err(NumericalError::Nonfinite);
            };
            surface.mul(film).div(total)
        }
        None => film,
    };
    let Some(deficit) = Scaled::sum(saturation, -local) else {
        return Ok(0.0);
    };
    conductance.mul(deficit).round()
}

/// Creeping-flow Sherwood number: Sh = 1 + (1 + Pe)^{1/3}.
///
/// Pe = 2 a |v_slip|/D is the diameter-based particle Péclet number. This is
/// the correlation for a rigid sphere in Stokes flow (Clift, Grace and Weber
/// 1978, Bubbles, Drops, and Particles, ch. 3). Pe = 0 gives Sh = 2. Large Pe
/// gives Pe^{1/3} growth, as in the Acrivos–Taylor and Levich asymptotes.
/// Refuses negative or nonfinite Pe. Every finite Pe gives Sh in
/// [2, 5.7e102].
pub fn creeping_flow_sherwood(peclet: f64) -> Result<f64, NumericalError> {
    nonnegative(peclet, "Péclet number")?;
    finite_result(1.0 + (1.0 + peclet).cbrt())
}

/// Series surface and film resistance: 1/k_eff = 1/k_s + 1/k_m.
///
/// k_s (m/s) is a linear surface rate constant and k_m (m/s) is the film
/// coefficient, for example from [`sherwood_mass_transfer`]. The result is
/// not above the smaller input. Refuses a nonpositive or nonfinite input.
/// Evaluated as k_s k_m/(k_s + k_m) under the module range contract; the
/// one input that rounds to zero is k_s = k_m = 2^-1074.
pub fn series_mass_transfer(surface_rate: f64, film: f64) -> Result<f64, NumericalError> {
    positive(surface_rate, "surface rate constant")?;
    positive(film, "mass-transfer coefficient")?;
    let (lo, hi) = (surface_rate.min(film), surface_rate.max(film));
    let Some(total) = Scaled::sum(lo, hi) else {
        return Err(NumericalError::Nonfinite);
    };
    product(&[lo, hi]).div(total).round()
}

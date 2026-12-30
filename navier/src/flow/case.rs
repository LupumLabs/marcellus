//! Reproducible two-dimensional setups with a unit reference height.

use std::f64::consts::{PI, TAU};

use super::{Domain, Flow, FlowError, Side, Viscosity, Wall, WallSpeed};

/// A physical setup independent of the grid. All three start at rest.
///
/// Reuse the same case when refining the grid. Each build returns an
/// independent [`Flow`] with the usual settings, diagnostics and controls.
///
/// ```
/// use navier::flow::{Case, TimeStep};
///
/// let channel = Case::PlanePoiseuille { reynolds: 100.0, aspect: 2.0 };
/// for height in [8, 16] {
///     let mut flow = channel.build([2 * height, height])?;
///     assert_eq!(flow.force(), [0.08, 0.0]);
///     flow.advance_to(1.0, TimeStep::Cfl(0.7))?;
///     println!("{height} cells across the gap, energy {}", flow.kinetic_energy());
/// }
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Debug, Clone, Copy, PartialEq)]
#[non_exhaustive]
pub enum Case {
    /// Unit square with a lid moving right at unit speed. The remaining
    /// walls are stationary. `Re = 1 / ν` uses the lid speed and height.
    LidDrivenCavity { reynolds: f64 },
    /// Periodic along x with still no-slip walls one unit apart. The
    /// uniform acceleration `8ν` gives a steady continuum centreline
    /// speed of one. `Re = 1 / ν` uses this speed and the full gap.
    /// The discrete steady profile has the offset in [`super::initial::poiseuille`].
    PlanePoiseuille {
        reynolds: f64,
        /// Width divided by the full gap.
        aspect: f64,
    },
    /// Free-fall units. No-slip plates at y = 0 and 1 hold +0.5 and
    /// −0.5. Buoyant acceleration is the temperature along positive y.
    /// The initial temperature is
    /// `0.5 - y + perturbation * cos(2π x / aspect) * sin(π y)`.
    RayleighBenard {
        /// `Ra = 1 / (ν κ)` for unit height, temperature drop and buoyancy.
        rayleigh: f64,
        /// `Pr = ν / κ`, the ratio of viscosity to thermal diffusivity.
        prandtl: f64,
        /// Periodic width divided by height.
        aspect: f64,
        /// Signed amplitude of the initial temperature ripple. Zero gives conduction.
        perturbation: f64,
    },
}

/// Physical inputs and derived coefficients are checked before grid allocation.
#[derive(Debug, Clone, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum CaseError {
    #[error("the Reynolds number must be finite and positive, got {0}")]
    Reynolds(f64),
    #[error("the Rayleigh number must be finite and positive, got {0}")]
    Rayleigh(f64),
    #[error("the Prandtl number must be finite and positive, got {0}")]
    Prandtl(f64),
    #[error("the aspect ratio must be finite and positive, got {0}")]
    Aspect(f64),
    #[error("the temperature perturbation must be finite, got {0}")]
    Perturbation(f64),
    #[error("Re = {0} gives an unrepresentable viscosity or driving acceleration")]
    Drive(f64),
    #[error("Ra = {rayleigh} and Pr = {prandtl} give an unrepresentable viscosity or diffusivity")]
    Thermal { rayleigh: f64, prandtl: f64 },
    #[error(transparent)]
    Flow(#[from] FlowError),
}

impl Case {
    /// Build on `[horizontal, vertical]` cells. The aspect ratio is
    /// independent of the cell counts. All dimensionless numbers and
    /// aspect ratios must be finite and positive.
    pub fn build(self, cells: [usize; 2]) -> Result<Flow<2>, CaseError> {
        match self {
            Self::LidDrivenCavity { reynolds } => {
                let nu = viscosity(reynolds)?;
                let square = Domain::cavity([1.0; 2], WallSpeed::new(1.0)?)?;
                Ok(Flow::at_rest(square, cells, nu)?)
            }
            Self::PlanePoiseuille { reynolds, aspect } => {
                let nu = viscosity(reynolds)?;
                let drive = 8.0 * nu.get();
                if !drive.is_finite() {
                    return Err(CaseError::Drive(reynolds));
                }
                Ok(Flow::at_rest(channel(aspect)?, cells, nu)?.with_force([drive, 0.0])?)
            }
            Self::RayleighBenard {
                rayleigh,
                prandtl,
                aspect,
                perturbation,
            } => {
                let (nu, kappa) = coefficients(rayleigh, prandtl)?;
                let domain = channel(aspect)?;
                if !perturbation.is_finite() {
                    return Err(CaseError::Perturbation(perturbation));
                }
                let plates = |_, wall| match wall {
                    Wall::Lower => Side::Held(0.5),
                    Wall::Upper => Side::Held(-0.5),
                };
                let temperature = |[x, y]: [f64; 2]| {
                    0.5 - y + perturbation * (TAU * (x / aspect)).cos() * (PI * y).sin()
                };
                Ok(Flow::at_rest(domain, cells, nu)?
                    .with_scalar(kappa, plates, temperature)?
                    .with_buoyancy([0.0, 1.0])?)
            }
        }
    }
}

fn positive(value: f64) -> bool {
    value > 0.0 && value.is_finite()
}

fn channel(aspect: f64) -> Result<Domain<2>, CaseError> {
    if !positive(aspect) {
        return Err(CaseError::Aspect(aspect));
    }
    Ok(Domain::channel([aspect, 1.0])?)
}

fn viscosity(reynolds: f64) -> Result<Viscosity, CaseError> {
    if !positive(reynolds) {
        return Err(CaseError::Reynolds(reynolds));
    }
    Viscosity::new(reynolds.recip()).map_err(|_| CaseError::Drive(reynolds))
}

fn coefficients(rayleigh: f64, prandtl: f64) -> Result<(Viscosity, f64), CaseError> {
    if !positive(rayleigh) {
        return Err(CaseError::Rayleigh(rayleigh));
    }
    if !positive(prandtl) {
        return Err(CaseError::Prandtl(prandtl));
    }
    let ratio = prandtl / rayleigh;
    let (nu, kappa) = if ratio.is_normal() {
        let nu = ratio.sqrt();
        (nu, nu / prandtl)
    } else {
        // Pr / Ra can overflow or lose digits while both coefficients fit.
        let (p, r) = (prandtl.sqrt(), rayleigh.sqrt());
        (p / r, (p * r).recip())
    };
    if !positive(nu) || !positive(kappa) {
        return Err(CaseError::Thermal { rayleigh, prandtl });
    }
    Ok((Viscosity::new(nu)?, kappa))
}

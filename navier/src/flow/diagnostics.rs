//! What a velocity shows: vorticity, dissipation, the friction at walls, and the
//! energy at each scale. And how a signal swings, such as the lift on a body.
//!
//! Density is one. In two dimensions every integral is per unit depth, so that
//! an energy is in m⁴/s² instead of m⁵/s², and a wall has a length for an area.
//! [`enstrophy`] is in m³/s², or m²/s² in two dimensions; vorticity is in 1/s and
//! [`q_criterion`] in 1/s².
//!
//! Vorticity and Q at a cell centre are of second order in the spacing. The shear
//! at a wall is of first order, and with it the vorticity of the cells beside it.
//! Against the discrete formulas given here, rounding is the only error as long as
//! no product or partial sum over- or underflows.
//!
//! Integrals and the friction at walls allocate nothing. Fields and the spectrum
//! do, and return an error if they do not fit.
//!
//! ```
//! use std::f64::consts::TAU;
//! use navier::flow::{Domain, Flow, Viscosity, diagnostics, initial};
//!
//! let (nu, domain) = (Viscosity::new(0.1)?, Domain::periodic([TAU; 2])?);
//! let start = initial::taylor_green([0.0; 2], nu, 0.0);
//! let flow = Flow::new(domain, [32, 32], nu, start)?;
//!
//! // Without walls, friction takes `2 nu` times the enstrophy.
//! let enstrophy = diagnostics::enstrophy(flow.velocity());
//! assert!((flow.dissipation() / (0.2 * enstrophy) - 1.0).abs() < 1e-13);
//! // The vortices have the wave number `sqrt(2)`, which belongs to shell 1.
//! let spectrum = diagnostics::spectrum(flow.velocity())?;
//! assert!((spectrum.energy[1] / flow.kinetic_energy() - 1.0).abs() < 1e-13);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::{array::from_fn, collections::TryReserveError, f64::consts::TAU};

use navier_core::staggered::{ExactSum, energy_rates, scaled_wall_shear_rate, wall_shear_rate};
pub use navier_core::staggered::{enstrophy, q_criterion, vorticity, vorticity3};

mod oscillation;
mod trace;

pub use oscillation::Oscillation;
pub use trace::{Trace, TraceError};

use super::{Cells, Ends, Flow, FlowError, Layout, Velocity, Wall, poisson::Poisson};

/// The kinetic energy of a periodic flow, by wave number.
#[derive(Debug, Clone, PartialEq)]
#[non_exhaustive]
pub struct Spectrum {
    /// The width of a shell in rad/m: `2 pi` over the longest side of the box.
    pub spacing: f64,
    /// The kinetic energy of each shell. Shell `k` holds the waves whose wave
    /// number over `spacing` rounds to `k`, so the mean flow is in shell 0.
    ///
    /// The shells add up to [`Flow::kinetic_energy`], and each is off by rounding
    /// in that sum. Over `spacing` and the volume of the box they give the spectral
    /// density `E(k)`, whose integral is the mean of `u² / 2`.
    ///
    /// There are about `L sqrt(sum 1 / h²) / 2`, with `L` the longest side. On an
    /// elongated grid most are empty, and even one of few cells can have up to
    /// 1.1e8, or 0.9 GB.
    pub energy: Vec<f64>,
}

/// Why a velocity has no [`Spectrum`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[non_exhaustive]
pub enum SpectrumError {
    #[error("axis {axis} has walls; a spectrum needs a box that is periodic along every axis")]
    Walls { axis: usize },
    #[error("the grid is too fine, coarse or elongated for the transform")]
    Spacing,
    /// The plan of the transform is not covered, as in [`FlowError::Memory`].
    #[error("not enough memory for the spectrum")]
    Memory(#[from] TryReserveError),
}

/// How many shells the [`spectrum`] of a velocity on this grid has: about
/// `L sqrt(sum 1 / h_a²) / 2`, with `L` the longest side, however few the cells.
pub fn shells<const D: usize>(layout: &Layout<D>) -> usize {
    Waves::of(layout).shells()
}

/// The waves of a periodic grid.
struct Waves<const D: usize> {
    counts: [usize; D],
    /// The longest side, and how many times each other fits into it.
    longest: f64,
    ratios: [f64; D],
}

impl<const D: usize> Waves<D> {
    fn of(layout: &Layout<D>) -> Self {
        let counts = layout.cells();
        let lengths: [f64; D] = from_fn(|b| counts[b] as f64 * layout.spacing()[b]);
        let longest = lengths.into_iter().fold(0.0, f64::max);
        Self {
            counts,
            longest,
            ratios: lengths.map(|length| longest / length),
        }
    }

    /// The square of the wave number of coefficient `k` along axis `b`, in shells.
    fn square(&self, b: usize, k: usize) -> f64 {
        // Waves `k` and `n - k` are one, seen from either end.
        let periods = k.min(self.counts[b] - k) as f64;
        (periods * self.ratios[b]).powi(2)
    }

    fn shells(&self) -> usize {
        let highest = (0..D).map(|b| self.square(b, self.counts[b] / 2)).sum();
        shell(highest).saturating_add(1)
    }
}

/// That of a wave with this `square` of its number.
fn shell(square: f64) -> usize {
    square.sqrt().round() as usize
}

/// Sorts the kinetic energy of a periodic flow into shells of equal width. [`shells`] says
/// how many there will be.
///
/// A wave of `m_b` periods along each side `L_b` has the wave number
/// `2 pi sqrt(sum (m_b / L_b)²)`. If the sides differ, one may lie half way
/// between two shells; rounding then picks either.
///
/// Every [`Flow`] in a periodic box has a grid that the transform admits.
pub fn spectrum<const D: usize>(velocity: &Velocity<D>) -> Result<Spectrum, SpectrumError> {
    let layout = velocity.layout();
    let walls = |ends: &Ends<D>| *ends != Ends::Periodic;
    if let Some(axis) = layout.ends().iter().position(walls) {
        return Err(SpectrumError::Walls { axis });
    }
    // Reserved before the plan, whose transforms would abort without memory.
    let mut cells = Cells::zeros(layout)?;
    let waves = Waves::of(layout);
    let plan = Poisson::new(layout).map_err(|error| match error {
        FlowError::Memory(error) => SpectrumError::Memory(error),
        _ => SpectrumError::Spacing,
    })?;
    let mut scratch = plan.scratch(1)?;

    // Below 1.1e8: the plan refuses a box so long that the squares of the lowest
    // and the highest wave number are further apart than rounding.
    let (counts, shells) = (waves.counts, waves.shells());
    let mut energy = Vec::new();
    energy.try_reserve_exact(shells)?;
    energy.resize(shells, 0.0);

    let scale = 1.0 / (cells.values().len() as f64).sqrt();
    let mut rows = velocity.faces().rows();
    for _ in 0..D {
        let row = cells.values_mut().chunks_exact_mut(counts[D - 1]);
        for (row, (_, u)) in row.zip(&mut rows) {
            row.copy_from_slice(u);
        }
        plan.analyse(&mut cells, &mut scratch);
        // The transform mixes only waves that differ in the sign of some `m_b`, so
        // the square of a coefficient belongs to one shell as a whole.
        for (mut row, line) in cells.values().chunks_exact(counts[D - 1]).enumerate() {
            let mut across = 0.0;
            for b in (0..D - 1).rev() {
                across += waves.square(b, row % counts[b]);
                row /= counts[b];
            }
            for (k, coefficient) in line.iter().enumerate() {
                let amplitude = scale * coefficient;
                energy[shell(across + waves.square(D - 1, k))] += amplitude * amplitude;
            }
        }
    }
    for energy in &mut energy {
        *energy = 0.5 * *energy * layout.cell_volume();
    }
    Ok(Spectrum {
        spacing: TAU / waves.longest,
        energy,
    })
}

impl<const D: usize> Flow<D> {
    /// The kinetic energy that viscosity takes per second:
    /// `nu` times the integral of the squared velocity gradient. For a flow
    /// without divergence that is `2 nu` times its [`enstrophy`], up to rounding.
    pub fn dissipation(&self) -> f64 {
        energy_rates(&self.velocity, self.viscosity().get()).dissipation
    }

    /// The work of the moving walls on the fluid per second; negative if they
    /// brake it.
    pub fn wall_power(&self) -> f64 {
        energy_rates(&self.velocity, self.viscosity().get()).wall_power
    }

    /// The mean force per area, in m²/s², of a wall across `axis` on the fluid,
    /// along each axis. `None` if there is no wall there.
    ///
    /// It is the tangential viscous stress `nu (w - u) / (h / 2)`, with `w` the
    /// velocity of the wall and `u` that of the faces half a cell away. So it points
    /// the way the wall drags the fluid: against the flow where the wall brakes it.
    /// The entry of `axis` itself is zero. The dot product with `w`, times the area
    /// and summed over the walls, is [`Flow::wall_power`]. In a corner with another
    /// wall the half cell counts as free of stress, as it does there.
    pub fn wall_shear(&self, axis: usize, wall: Wall) -> Option<[f64; D]> {
        scaled_wall_shear_rate(&self.velocity, axis, wall, self.viscosity().get())
    }

    /// The friction Reynolds number `sqrt(|tau|) d / nu` of a wall across `axis`,
    /// with `tau` its [mean shear stress](Flow::wall_shear) and `d` half the
    /// distance to the wall opposite. `None` if there is no wall there, or without
    /// viscosity.
    pub fn friction_reynolds(&self, axis: usize, wall: Wall) -> Option<f64> {
        let nu = self.viscosity().get();
        if nu == 0.0 {
            return None;
        }
        let mut rate = wall_shear_rate(&self.velocity, axis, wall)?;
        let peak = rate.into_iter().map(f64::abs).fold(0.0, f64::max);
        // The layout bounds 1/h by a normal square. Shift by an even
        // power so the norm, its square root and division by sqrt(nu)
        // stay in range, including a rate that rounded to zero or infinity.
        const LIMIT: f64 = f64::from_bits((1023 + 500) << 52);
        const SHIFT: f64 = f64::from_bits((1023 + 400) << 52);
        let undo = if peak > LIMIT {
            SHIFT
        } else if peak < 1.0 / LIMIT {
            1.0 / SHIFT
        } else {
            1.0
        };
        if undo != 1.0 {
            rate = scaled_wall_shear_rate(&self.velocity, axis, wall, 1.0 / (undo * undo))?;
        }
        let root = rate.into_iter().fold(0.0, f64::hypot).sqrt() / nu.sqrt();
        let mut result = ExactSum::ZERO;
        result.add_scaled_product(0.5 * self.domain.lengths()[axis], root, undo);
        Some(result.total())
    }
}

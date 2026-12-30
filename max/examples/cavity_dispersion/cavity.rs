//! Rectangular, perfectly conducting cavity with a single TM standing wave.

use std::f64::consts::{FRAC_PI_2, PI, TAU};
use std::fmt;

use max::Axis;
use max::field::{
    Domain, FieldError, Initial, Limits, Maxwell, Medium, Setup, StepError, StepReport, TimeStep,
};

#[cfg(test)]
mod tests;

/// A uniform lossless cavity at an electric crest. The two mode numbers
/// count half waves along x and y. The electric field points along z.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cavity {
    /// Side lengths in m.
    pub lengths: [f64; 2],
    /// Positive half-wave counts.
    pub mode: [usize; 2],
    /// Dielectric inside the walls, with zero conductivity.
    pub medium: Medium,
    /// Signed peak electric field in V/m.
    pub peak: f64,
}

/// A freely oscillating cavity and the two corresponding dispersion laws.
#[derive(Debug)]
pub struct Resonance {
    case: Cavity,
    field: Maxwell<2>,
    grid_hz: f64,
    continuum_hz: f64,
}

/// A comparison on one z edge, all fields in V/m at the solver time.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CavityReading {
    /// Edge position in m.
    pub position: [f64; 2],
    /// Electric field in the simulation.
    pub electric: f64,
    /// Standing wave of the discrete scheme without rounding.
    pub grid: f64,
    /// Standing wave of the continuum.
    pub continuum: f64,
}

/// Why a lossless resonance could not be prepared.
#[derive(Clone, Debug, PartialEq)]
pub enum CavityError {
    /// A mode must be positive and below the number of cells on its axis.
    Mode {
        /// Zero for x, one for y.
        axis: usize,
        /// Requested number of half waves.
        waves: usize,
        /// Grid resolution along this axis.
        cells: usize,
    },
    /// The field amplitude was zero or nonfinite.
    Peak,
    /// The medium conducts.
    Loss,
    /// A reference frequency could not be resolved in binary64.
    Frequency,
    /// The Maxwell solver refused the setup.
    Field(FieldError),
}

impl fmt::Display for CavityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mode { axis, waves, cells } => write!(
                f,
                "cannot resolve {waves} half waves with {cells} cells on axis {axis}"
            ),
            Self::Peak => f.write_str("a cavity needs a finite nonzero peak field"),
            Self::Loss => f.write_str("a lossless resonance needs zero conductivity"),
            Self::Frequency => f.write_str("the resonance frequency is outside the resolved range"),
            Self::Field(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for CavityError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Field(error) => Some(error),
            _ => None,
        }
    }
}

impl Cavity {
    /// Start a grid refinement of this mode. The induction bound in T sets
    /// the flux resolution, just as in [`Setup`]. A poor choice can mask a
    /// small wave in rounding or cause a later step to be refused.
    pub fn start(
        self,
        cells: [usize; 2],
        step: TimeStep,
        max_induction: f64,
        limits: Limits,
    ) -> Result<Resonance, CavityError> {
        for (axis, (waves, cells)) in self.mode.into_iter().zip(cells).enumerate() {
            if waves == 0 || waves >= cells {
                return Err(CavityError::Mode { axis, waves, cells });
            }
        }
        if !self.peak.is_finite() || self.peak == 0.0 {
            return Err(CavityError::Peak);
        }
        if self.medium.conductivity() != 0.0 {
            return Err(CavityError::Loss);
        }

        let setup = Setup::new(
            Domain::cavity(self.lengths),
            cells,
            step,
            max_induction,
            limits,
        )
        .map_err(CavityError::Field)?;
        let field = Maxwell::tm(
            &setup,
            |_| self.medium,
            Initial {
                electric: |_, point| self.crest(point),
                potential: |_, _| 0.0,
            },
        )
        .map_err(CavityError::Field)?;

        // Half of the spatial phase per cell. The discrete derivative
        // replaces each half phase by its sine.
        let [x, y] = [0, 1].map(|a| FRAC_PI_2 * (self.mode[a] as f64 / cells[a] as f64));
        let speed = self.medium.speed();
        let distance = speed * field.dt();
        let [u, v] = [0, 1].map(|a| distance / (self.lengths[a] / cells[a] as f64));
        let sine = (u * x.sin()).hypot(v * y.sin());
        let grid_hz = (sine.asin() / PI) / field.dt();
        let [fx, fy] = [0, 1].map(|a| (0.5 * speed / self.lengths[a]) * self.mode[a] as f64);
        let continuum_hz = fx.hypot(fy);
        for hz in [grid_hz, continuum_hz] {
            let cycles = hz * field.dt();
            if !(hz.is_normal() && cycles.is_normal() && cycles > 0.0 && cycles < 0.5) {
                return Err(CavityError::Frequency);
            }
        }
        Ok(Resonance {
            case: self,
            field,
            grid_hz,
            continuum_hz,
        })
    }

    fn crest(&self, point: [f64; 2]) -> f64 {
        let [x, y] = [0, 1].map(|a| PI * self.mode[a] as f64 * (point[a] / self.lengths[a]));
        self.peak * x.sin() * y.sin()
    }
}

impl Resonance {
    /// Observe or save the freely oscillating field.
    pub fn field(&self) -> &Maxwell<2> {
        &self.field
    }

    /// Advance one undriven step.
    pub fn step(&mut self) -> Result<StepReport, StepError> {
        self.field.step()
    }

    /// Resonance of the grid in Hz.
    pub fn grid_hz(&self) -> f64 {
        self.grid_hz
    }

    /// Resonance of the physical rectangle in Hz.
    pub fn continuum_hz(&self) -> f64 {
        self.continuum_hz
    }

    /// Sample the actual state and both reference waves at a grid point.
    /// The index convention is that of [`Maxwell::electric`]. Predictions
    /// are binary64 diagnostics and can lose phase accuracy over long runs.
    pub fn probe(&self, edge: [usize; 2]) -> Option<CavityReading> {
        let electric = self.field.electric(Axis::Z, edge)?;
        let cells = self.field.setup().cells();
        let position = [0, 1].map(|a| self.case.lengths[a] * (edge[a] as f64 / cells[a] as f64));
        let crest = self.case.crest(position);
        let phase = |hz| TAU * (hz * self.field.dt()) * self.field.steps() as f64;
        Some(CavityReading {
            position,
            electric,
            grid: crest * phase(self.grid_hz).cos(),
            continuum: crest * phase(self.continuum_hz).cos(),
        })
    }
}

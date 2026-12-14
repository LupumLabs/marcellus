//! FFT diagonalization of a periodic, conservative spatial ODE.
//!
//! Cell centers are x_j = j h, h=L/N. For nonnegative rates r+ and r-,
//! dn_j/dt = r+ n_(j-1) + r- n_(j+1) - (r+ + r-) n_j.
//! Column sums vanish and off-diagonal entries are nonnegative. Therefore
//! exp(t A) preserves total amount and nonnegativity in exact arithmetic.
//! FFT evaluation still requires checks for floating-point cancellation.

use std::{f64::consts::TAU, sync::Arc};

use rustfft::{Fft, FftPlanner};

use crate::{Complex64, NumericalError, binary64::Finite, positive};

mod audit;
mod endpoint;
pub use audit::{AuditedRhs, AuditedRhsError, RhsAudit};
pub use endpoint::EndpointAssessmentError;

struct TransformPlans {
    forward: Arc<dyn Fft<f64>>,
    inverse: Arc<dyn Fft<f64>>,
}

/// Constant-coefficient advection/diffusion on a uniform periodic grid.
///
/// Diffusion uses centered finite-volume fluxes; advection uses first-order
/// upwind fluxes. The transform is a solver, not a Fourier-Galerkin choice of
/// the physical concentration space. Amounts belong to equal-volume cells.
///
/// # Examples
///
/// ```
/// use navier::periodic::PeriodicTransport;
///
/// fn main() -> Result<(), navier::NumericalError> {
///     let transport = PeriodicTransport::new(8, 1.0, 0.01, 0.2)?;
///     let amounts = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
///     let next = transport.evolve(&amounts, 0.1)?;
///     assert!((next.iter().sum::<f64>() - 1.0).abs() < 1e-12);
///     Ok(())
/// }
/// ```
pub struct PeriodicTransport {
    cells: usize,
    length: f64,
    diffusivity: f64,
    velocity: f64,
    right_rate: f64,
    left_rate: f64,
    plans: TransformPlans,
}

impl PeriodicTransport {
    /// Construct a ring with at least three equal-volume cells and a positive length.
    ///
    /// Length is in metres, diffusivity in square metres per second, and
    /// signed velocity in metres per second. Diffusivity may be zero.
    ///
    /// # Errors
    ///
    /// Returns [`NumericalError`] for invalid parameters or nonfinite transfer rates.
    pub fn new(
        cells: usize,
        length: f64,
        diffusivity: f64,
        velocity: f64,
    ) -> Result<Self, NumericalError> {
        if cells < 3 {
            return Err(NumericalError::Parameter("at least three periodic cells"));
        }
        positive(length, "length")?;
        if !diffusivity.is_finite() || diffusivity < 0.0 || !velocity.is_finite() {
            return Err(NumericalError::Parameter("diffusivity or velocity"));
        }
        let h = length / cells as f64;
        positive(h, "cell spacing")?;
        let diffusion_rate = (diffusivity / h) / h;
        let right_rate = diffusion_rate + velocity.max(0.0) / h;
        let left_rate = diffusion_rate + (-velocity).max(0.0) / h;
        if !(right_rate + left_rate).is_finite() {
            return Err(NumericalError::Nonfinite);
        }
        let mut planner = FftPlanner::new();
        Ok(Self {
            cells,
            length,
            diffusivity,
            velocity,
            right_rate,
            left_rate,
            plans: TransformPlans {
                forward: planner.plan_fft_forward(cells),
                inverse: planner.plan_fft_inverse(cells),
            },
        })
    }

    pub fn cells(&self) -> usize {
        self.cells
    }

    pub fn length(&self) -> f64 {
        self.length
    }

    pub(crate) fn rate_bits(&self) -> [u64; 2] {
        [self.right_rate.to_bits(), self.left_rate.to_bits()]
    }

    pub fn velocity(&self) -> f64 {
        self.velocity
    }

    /// Zero-current, dilute 1:1 binary electrolyte reduction.
    ///
    /// Not applicable to general multispecies currents or concentrated salts.
    pub fn ambipolar(d_plus: f64, d_minus: f64) -> Result<f64, NumericalError> {
        positive(d_plus, "cation diffusivity")?;
        positive(d_minus, "anion diffusivity")?;
        let lo = d_plus.min(d_minus);
        let hi = d_plus.max(d_minus);
        let result = lo * (2.0 / (1.0 + lo / hi));
        positive(result, "ambipolar diffusivity")?;
        Ok(result)
    }

    fn check_field(&self, values: &[f64]) -> Result<(), NumericalError> {
        if values.len() != self.cells {
            return Err(NumericalError::Shape {
                expected: self.cells,
                actual: values.len(),
            });
        }
        for value in values {
            if Finite::from_bits(value.to_bits()).is_none() {
                return Err(NumericalError::Nonfinite);
            }
        }
        Ok(())
    }

    /// The actual finite-dimensional ODE, assembled in physical space.
    pub fn rhs(&self, values: &[f64]) -> Result<Vec<f64>, NumericalError> {
        self.check_field(values)?;
        let result = assemble_rhs(values, self.right_rate, self.left_rate);
        self.check_field(&result)?;
        Ok(result)
    }

    /// Assess captured native endpoints against the exact stored-rate ODE.
    ///
    /// Input shape and source admission precede audit work. The reconstruction
    /// uses integer reference arithmetic; candidate bits are audited unchanged.
    /// Successful work costs two RHS credits and one endpoint credit. No native
    /// evolution, installation, or physical-parameter error bound is implied.
    pub fn assess_endpoint(
        &self,
        source: &[f64],
        candidate: &[f64],
        duration: crate::reference::duration::Duration,
        limit: crate::reference::transport::periodic::audit::EndpointLimit,
        rhs_budget: &mut crate::reference::rhs::AuditBudget,
        endpoint_budget: &mut crate::reference::transport::periodic::audit::EndpointBudget,
    ) -> Result<crate::reference::transport::periodic::audit::EndpointReport, EndpointAssessmentError>
    {
        endpoint::assess(
            self,
            source,
            candidate,
            duration,
            limit,
            rhs_budget,
            endpoint_budget,
        )
    }

    /// Evaluate the generator's exponential at a positive duration in seconds.
    ///
    /// Accepts one finite, possibly signed amount per cell and returns a new
    /// field. The FFT evaluation applies the discrete exponential without a CFL
    /// step limit, clipping, or renormalization. The hybrid simulation separately
    /// enforces physical nonnegativity and an inventory bound.
    ///
    /// # Errors
    ///
    /// Returns [`NumericalError`] for an invalid duration, an incorrectly sized
    /// or nonfinite field, a nonfinite transform result, or an imaginary residual
    /// above tolerance. Small real results may round to zero.
    pub fn evolve(&self, values: &[f64], dt: f64) -> Result<Vec<f64>, NumericalError> {
        self.check_field(values)?;
        positive(dt, "duration")?;
        self.transform_evolve(values, |k| {
            if k == 0 {
                return Complex64::new(1.0, 0.0);
            }
            // Use signed modes so conjugate eigenvalues agree, including
            // exactly zero imaginary part for an even-grid Nyquist mode.
            let mode = if k <= self.cells / 2 {
                k as f64
            } else {
                k as f64 - self.cells as f64
            };
            let theta = TAU * mode / self.cells as f64;
            let real = -2.0 * (self.right_rate + self.left_rate) * (0.5 * theta).sin().powi(2);
            let imaginary = if self.cells.is_multiple_of(2) && k == self.cells / 2 {
                0.0
            } else {
                (self.left_rate - self.right_rate) * theta.sin()
            };
            Complex64::new(real * dt, imaginary * dt).exp()
        })
    }

    /// Diagnostic Fourier-collocation heat evolution, for comparison only.
    ///
    /// Uses -D k² instead of the finite-volume symbol. Nonnegative nodal data
    /// need not interpolate to a nonnegative trigonometric polynomial, and
    /// this operation can return negative nodal concentrations. No advection.
    pub fn spectral_heat_diagnostic(
        &self,
        values: &[f64],
        dt: f64,
    ) -> Result<Vec<f64>, NumericalError> {
        self.check_field(values)?;
        positive(dt, "duration")?;
        self.transform_evolve(values, |k| {
            let mode = k.min(self.cells - k) as f64;
            let wave = TAU * mode / self.length;
            Complex64::new((-self.diffusivity * wave * wave * dt).exp(), 0.0)
        })
    }

    fn transform_evolve(
        &self,
        values: &[f64],
        multiplier: impl Fn(usize) -> Complex64,
    ) -> Result<Vec<f64>, NumericalError> {
        let mut modes: Vec<_> = values.iter().map(|&x| Complex64::new(x, 0.0)).collect();
        self.plans.forward.process(&mut modes);
        for (k, value) in modes.iter_mut().enumerate() {
            *value *= multiplier(k);
        }
        self.plans.inverse.process(&mut modes);
        let normalization = 1.0 / self.cells as f64;
        let scale = values.iter().map(|x| x.abs()).fold(0.0, f64::max);
        let imaginary_tolerance = 256.0 * f64::EPSILON * self.cells as f64 * scale;
        let mut result = Vec::with_capacity(self.cells);
        for value in modes {
            let value = value * normalization;
            if !value.re.is_finite() || !value.im.is_finite() {
                return Err(NumericalError::Nonfinite);
            }
            if value.im.abs() > imaginary_tolerance {
                return Err(NumericalError::ImaginaryResidual(value.im.abs()));
            }
            result.push(value.re);
        }
        Ok(result)
    }
}

fn assemble_rhs(values: &[f64], right_rate: f64, left_rate: f64) -> Vec<f64> {
    let cells = values.len();
    let mut result = vec![0.0; cells];
    // One shared transfer per face, added with opposite signs.
    for j in 0..cells {
        let next = (j + 1) % cells;
        let flux = right_rate * values[j] - left_rate * values[next];
        result[j] -= flux;
        result[next] += flux;
    }
    result
}

impl PeriodicTransport {
    /// Axial diffusivity `D` (m²/s), as received.
    pub fn diffusivity(&self) -> f64 {
        self.diffusivity
    }
}

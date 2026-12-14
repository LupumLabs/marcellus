use std::{f64::consts::TAU, sync::Arc};

use ::stokes::{BackwardEulerError, StaggeredMode, solve_backward_euler_mode_with_admission};
use rustfft::{Fft, FftPlanner};

use super::*;
use crate::Complex64 as C;

pub(super) struct Plans {
    pub(super) forward: [Arc<dyn Fft<f64>>; 3],
    pub(super) inverse: [Arc<dyn Fft<f64>>; 3],
}

pub(super) struct SolvedPair {
    pub(super) velocity: Vec<f64>,
    pub(super) pressure: Vec<f64>,
    pub(super) velocity_imaginary: f64,
    pub(super) pressure_imaginary: f64,
    pub(super) workspace_values: usize,
}

impl From<BackwardEulerError> for Stokes3Error {
    fn from(error: BackwardEulerError) -> Self {
        Self::Arithmetic(match error {
            BackwardEulerError::RightHandSide | BackwardEulerError::Solution => {
                Stokes3Stage::Transform
            }
            BackwardEulerError::Timestep
            | BackwardEulerError::Gradient
            | BackwardEulerError::ViscousRate
            | BackwardEulerError::PressureDenominator
            | BackwardEulerError::VelocityDenominator => Stokes3Stage::Symbol,
        })
    }
}

impl Plans {
    pub(super) fn new(shape: [usize; 3]) -> Self {
        let mut planner = FftPlanner::new();
        Self {
            forward: shape.map(|n| planner.plan_fft_forward(n)),
            inverse: shape.map(|n| planner.plan_fft_inverse(n)),
        }
    }
    pub(super) fn scratch_len(&self) -> usize {
        self.forward
            .iter()
            .chain(&self.inverse)
            .map(|plan| plan.get_inplace_scratch_len())
            .max()
            .unwrap_or(0)
    }
}

pub(super) fn complex_zeros(len: usize) -> Result<Vec<C>, Stokes3Error> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| Stokes3Error::Allocation)?;
    result.resize(len, C::new(0.0, 0.0));
    Ok(result)
}

pub(super) fn checked_complex(value: C) -> Result<C, Stokes3Error> {
    if value.re.is_finite() && value.im.is_finite() {
        Ok(value)
    } else {
        Err(Stokes3Error::Arithmetic(Stokes3Stage::Transform))
    }
}

struct Workspace {
    spectral_values: usize,
    peak: usize,
    limit: usize,
}

impl Workspace {
    fn new(n: usize, line: usize, scratch: usize, limit: usize) -> Result<Self, Stokes3Error> {
        let data_values = n.checked_mul(8).ok_or(Stokes3Error::StorageOverflow)?;
        let spectral_values = line
            .checked_add(scratch)
            .and_then(|c| c.checked_mul(2))
            .and_then(|c| c.checked_add(data_values))
            .ok_or(Stokes3Error::StorageOverflow)?;
        // The baseline includes the endpoint fields and diagnostic arrays.
        let baseline = spectral_values
            .checked_add(data_values)
            .ok_or(Stokes3Error::StorageOverflow)?;
        let mut workspace = Self {
            spectral_values,
            peak: 0,
            limit,
        };
        workspace.admit(baseline)?;
        Ok(workspace)
    }

    fn admit(&mut self, requested: usize) -> Result<(), Stokes3Error> {
        if requested > self.limit {
            return Err(Stokes3Error::Storage {
                requested,
                limit: self.limit,
            });
        }
        self.peak = self.peak.max(requested);
        Ok(())
    }

    fn admit_exact(&mut self, words: usize) -> Result<(), Stokes3Error> {
        // Only the spectral data, FFT line and FFT scratch are live here.
        let live = self
            .spectral_values
            .checked_add(words)
            .ok_or(Stokes3Error::StorageOverflow)?;
        self.admit(live)
    }
}

/// Both p and each face block are transformed by tail-cell index. The positive
/// face gradient is (exp(iθ)-1)/h; divergence is its negative conjugate.
/// No continuum wave number or half-cell phase enters this representation.
pub(super) fn symbol(mode: usize, count: usize, inverse: f64) -> C {
    if mode == 0 {
        return C::new(0.0, 0.0);
    }
    if count.is_multiple_of(2) && mode == count / 2 {
        return C::new(-2.0 * inverse, 0.0);
    }
    let signed = if mode <= count / 2 {
        mode as f64
    } else {
        -((count - mode) as f64)
    };
    let theta = TAU * (signed / count as f64);
    C::new(
        -2.0 * (theta / 2.0).sin().powi(2) * inverse,
        theta.sin() * inverse,
    )
}

pub(super) fn transform(
    data: &mut [C],
    shape: [usize; 3],
    plans: &[Arc<dyn Fft<f64>>; 3],
    line: &mut [C],
    scratch: &mut [C],
    budget: &mut Stokes3Budget,
) -> Result<(), Stokes3Error> {
    let [nx, ny, nz] = shape;
    for axis in 0..3 {
        let length = shape[axis];
        let stride = [1, nx, nx * ny][axis];
        let count = data.len() / length;
        for row in 0..count {
            budget.charge(1)?;
            let start = match axis {
                0 => row * nx,
                1 => row % nx + nx * ny * (row / nx),
                2 => row,
                _ => unreachable!(),
            };
            for j in 0..length {
                line[j] = data[start + j * stride];
            }
            plans[axis].process_with_scratch(&mut line[..length], scratch);
            for j in 0..length {
                data[start + j * stride] = checked_complex(line[j])?;
            }
        }
    }
    debug_assert_eq!(data.len(), nx * ny * nz);
    Ok(())
}

pub(super) fn backward_euler(
    operator: &PeriodicStokes3,
    old: &[f64],
    force: &[f64],
    timestep: f64,
    limits: Stokes3Limits,
    budget: &mut Stokes3Budget,
) -> Result<SolvedPair, Stokes3Error> {
    let shape = operator.grid.shape();
    let n = operator.grid.cells();
    let line_len = *shape.iter().max().expect("three axes");
    Workspace::new(n, line_len, 0, limits.workspace_values)?;
    // Planner storage is separate from the admitted numerical workspace.
    let plans = Plans::new(shape);
    let scratch_len = plans.scratch_len();
    let mut workspace = Workspace::new(n, line_len, scratch_len, limits.workspace_values)?;
    let mut data = complex_zeros(n.checked_mul(4).ok_or(Stokes3Error::StorageOverflow)?)?;
    let mut line = complex_zeros(line_len)?;
    let mut scratch = complex_zeros(scratch_len)?;
    for i in 0..3 * n {
        budget.charge(1)?;
        data[i].re = finite(old[i] + timestep * force[i], Stokes3Stage::Source)?;
    }
    for block in data[..3 * n].chunks_exact_mut(n) {
        transform(
            block,
            shape,
            &plans.forward,
            &mut line,
            &mut scratch,
            budget,
        )?;
    }
    for cell in 0..n {
        budget.charge(1)?;
        let mode = if cell == 0 {
            StaggeredMode::Mean
        } else {
            let coordinate = operator.grid.coordinates(cell).expect("admitted cell");
            let gradient = std::array::from_fn(|a| {
                symbol(coordinate[a], shape[a], operator.inverse_spacing[a])
            });
            let viscous_rate = (0..3)
                .map(|a| {
                    let mode = coordinate[a].min(shape[a] - coordinate[a]);
                    let angle = std::f64::consts::PI * (mode as f64 / shape[a] as f64);
                    4.0 * operator.rates[a] * angle.sin().powi(2)
                })
                .sum();
            StaggeredMode::NonMean {
                gradient,
                viscous_rate,
            }
        };
        let rhs = std::array::from_fn(|a| data[a * n + cell]);
        let solved = solve_backward_euler_mode_with_admission(mode, rhs, timestep, |words| {
            workspace.admit_exact(words)
        })?;
        data[3 * n + cell] = solved.pressure;
        for (a, value) in solved.velocity.into_iter().enumerate() {
            data[a * n + cell] = value;
        }
    }
    for block in data.chunks_exact_mut(n) {
        transform(
            block,
            shape,
            &plans.inverse,
            &mut line,
            &mut scratch,
            budget,
        )?;
    }
    let normalization = 1.0 / n as f64;
    let mut velocity = zeros(3 * n)?;
    let mut pressure = zeros(n)?;
    let mut velocity_imaginary = 0.0_f64;
    let mut pressure_imaginary = 0.0_f64;
    for (i, value) in data.iter().enumerate() {
        budget.charge(1)?;
        let re = finite(value.re * normalization, Stokes3Stage::Transform)?;
        let im = finite(value.im * normalization, Stokes3Stage::Transform)?;
        if i < 3 * n {
            velocity_imaginary = velocity_imaginary.max(im.abs());
            velocity[i] = re;
        } else {
            pressure_imaginary = pressure_imaginary.max(im.abs());
            pressure[i - 3 * n] = re;
        }
    }
    let gauge = pressure[0];
    for value in &mut pressure {
        budget.charge(1)?;
        *value = finite(*value - gauge, Stokes3Stage::Transform)?;
    }
    Ok(SolvedPair {
        velocity,
        pressure,
        velocity_imaginary,
        pressure_imaginary,
        workspace_values: workspace.peak,
    })
}

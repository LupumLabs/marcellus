//! Restarted Anderson mixing for the affine acceleration residual.
//!
//! A trial solves Stokes with load x, then evaluates the circuit at that
//! velocity to obtain T(x). Only the ordinary endpoint checks accept a trial.
//! The affine model r(x) = T(x) - x = b - A x motivates the proposal.

use super::{Error, PeriodicMhd3, StepBudget, filled};

/// Maximum number of independent load differences retained per cycle.
pub const MAX_COUPLING_DEPTH: usize = 32;

/// Workspace admission or an ordinary coupled solve failure.
#[derive(Debug, thiserror::Error)]
pub enum CouplingError {
    /// Number of history columns outside the supported range.
    #[error("coupling depth {0} is outside 1..={MAX_COUPLING_DEPTH}")]
    Depth(usize),
    /// A reusable workspace must match the native face count.
    #[error("expected {expected} velocity faces, workspace holds {actual}")]
    FaceCount {
        /// Native face count.
        expected: usize,
        /// Face count when the workspace was constructed.
        actual: usize,
    },
    /// Failure during allocation, model evaluation or the coupled step.
    #[error(transparent)]
    Solve(#[from] Error),
}

struct Pair {
    load: Vec<f64>,
    residual: Vec<f64>,
}

impl Pair {
    fn new(n: usize) -> Result<Self, Error> {
        Ok(Self {
            load: filled(n, 0.0)?,
            residual: filled(n, 0.0)?,
        })
    }
}

/// Reusable acceleration scratch. A depth d reserves 2d + 4 binary64
/// values per velocity face. No load history survives a new solve.
pub struct CouplingWorkspace {
    previous: Pair,
    projected: Pair,
    directions: Vec<Pair>,
    used: usize,
    relaxation: Option<f64>,
    source_rate: f64,
}

fn max_abs(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |m, x| m.max(x.abs()))
}

fn norm(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |n, &x| n.hypot(x))
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |sum, (x, y)| x.mul_add(*y, sum))
}

fn add_scaled(dst: &mut [f64], scale: f64, src: &[f64]) {
    for (x, &y) in dst.iter_mut().zip(src) {
        *x = scale.mul_add(y, *x);
    }
}

impl CouplingWorkspace {
    /// Allocate history for this face count and depth in 1..=MAX_COUPLING_DEPTH.
    pub fn for_model(model: &PeriodicMhd3, depth: usize) -> Result<Self, CouplingError> {
        if !(1..=MAX_COUPLING_DEPTH).contains(&depth) {
            return Err(CouplingError::Depth(depth));
        }
        let n = model.grid().face_count();
        let mut directions = Vec::new();
        directions
            .try_reserve_exact(depth)
            .map_err(|_| Error::Allocation)?;
        for _ in 0..depth {
            directions.push(Pair::new(n)?);
        }
        Ok(Self {
            previous: Pair::new(n)?,
            projected: Pair::new(n)?,
            directions,
            used: 0,
            relaxation: None,
            source_rate: 0.0,
        })
    }

    pub(super) fn check_size(&self, expected: usize) -> Result<(), CouplingError> {
        let actual = self.previous.load.len();
        if actual != expected {
            return Err(CouplingError::FaceCount { expected, actual });
        }
        Ok(())
    }

    pub(super) fn reset(&mut self, source: &[f64], timestep: f64) {
        self.used = 0;
        self.relaxation = None;
        self.source_rate = max_abs(source) / timestep;
    }

    // For an affine residual, y = r(previous) - r(current) = A s.
    // Mirror both orthogonalization passes on s to preserve this relation.
    fn extend(&mut self, budget: &StepBudget) -> Result<(), Error> {
        if self.used == self.directions.len() {
            self.used = 0;
        }
        let (basis, tail) = self.directions.split_at_mut(self.used);
        let next = &mut tail[0];
        for i in 0..next.load.len() {
            next.load[i] = self.projected.load[i] - self.previous.load[i];
            next.residual[i] = self.previous.residual[i] - self.projected.residual[i];
        }
        let before = norm(&next.residual);
        for _ in 0..2 {
            for column in basis.iter() {
                budget.check_cancellation()?;
                let alpha = dot(&column.residual, &next.residual);
                add_scaled(&mut next.residual, -alpha, &column.residual);
                add_scaled(&mut next.load, -alpha, &column.load);
            }
        }
        let after = norm(&next.residual);
        if !after.is_finite() || after <= 64.0 * f64::EPSILON * before {
            // A dependent secant cannot improve the projection.
            self.used = 0;
            return Ok(());
        }
        for x in next.load.iter_mut().chain(&mut next.residual) {
            *x /= after;
            if !x.is_finite() {
                self.used = 0;
                return Ok(());
            }
        }
        self.used += 1;
        Ok(())
    }

    pub(super) fn propose(
        &mut self,
        trial: &[f64],
        measured: &[f64],
        budget: &StepBudget,
    ) -> Result<Option<Vec<f64>>, Error> {
        budget.check_cancellation()?;
        self.projected.load.copy_from_slice(trial);
        for ((r, &t), &x) in self.projected.residual.iter_mut().zip(measured).zip(trial) {
            *r = t - x;
            if !r.is_finite() {
                // Neither the current secant nor the next difference is usable.
                self.used = 0;
                self.relaxation = None;
                return Ok(None);
            }
        }
        let relaxation = if let Some(omega) = self.relaxation {
            self.extend(budget)?;
            omega
        } else {
            // Scale the initial load correction to the source velocity.
            let peak = max_abs(&self.projected.residual);
            let omega = if self.source_rate > 0.0 && peak > self.source_rate {
                (self.source_rate / peak).max(f64::from_bits(1))
            } else {
                1.0
            };
            self.relaxation = Some(omega);
            omega
        };
        self.previous.load.copy_from_slice(trial);
        self.previous
            .residual
            .copy_from_slice(&self.projected.residual);

        for column in &self.directions[..self.used] {
            budget.check_cancellation()?;
            let alpha = dot(&column.residual, &self.projected.residual);
            add_scaled(&mut self.projected.load, alpha, &column.load);
            add_scaled(&mut self.projected.residual, -alpha, &column.residual);
        }
        let mut next = filled(trial.len(), 0.0)?;
        for (i, out) in next.iter_mut().enumerate() {
            *out = relaxation.mul_add(self.projected.residual[i], self.projected.load[i]);
            if !out.is_finite() {
                self.used = 0;
                return Ok(None);
            }
        }
        budget.check_cancellation()?;
        Ok(Some(next))
    }
}

//! Restarted Anderson mixing for the affine acceleration residual.
//!
//! A trial solves Stokes with load x, then evaluates the circuit at that
//! velocity to obtain T(x). Only the ordinary endpoint checks accept a trial.
//! The affine model r(x) = T(x) - x = b - A x motivates the proposal.

use super::{Error, PeriodicMhd3, StepBudget, filled};
use crate::portable::norm;

/// Maximum number of independent load differences retained per cycle.
const MAX_COUPLING_DEPTH: usize = 32;

/// Workspace admission or an ordinary coupled solve failure.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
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

/// Reusable per-iteration scratch buffers owned by `mhd` during coupled quasi-static steps.
pub(super) struct StepScratch {
    pub(super) reconstructed_velocity: Vec<[f64; 3]>,
    pub(super) induction: Vec<[f64; 3]>,
    pub(super) cell_heat: Vec<f64>,
    cells: usize,
}

impl StepScratch {
    pub(super) fn for_model(model: &PeriodicMhd3) -> Result<Self, Error> {
        let faces = model.grid().face_count();
        let cells = model.grid().cells();
        let reconstructed_velocity = filled(faces, [0.0; 3])?;
        let induction = filled(faces, [0.0; 3])?;
        let mut cell_heat = Vec::new();
        cell_heat
            .try_reserve_exact(cells)
            .map_err(|_| Error::Allocation)?;
        Ok(Self {
            reconstructed_velocity,
            induction,
            cell_heat,
            cells,
        })
    }

    pub(super) fn check_size(&self, expected_faces: usize) -> Result<(), CouplingError> {
        let actual = self.reconstructed_velocity.len();
        if actual != expected_faces {
            return Err(CouplingError::FaceCount {
                expected: expected_faces,
                actual,
            });
        }
        debug_assert_eq!(self.induction.len(), expected_faces);
        debug_assert!(self.cell_heat.capacity() >= self.cells);
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn buffer_ptrs(&self) -> (*const [f64; 3], *const [f64; 3], *const f64, usize) {
        (
            self.reconstructed_velocity.as_ptr(),
            self.induction.as_ptr(),
            self.cell_heat.as_ptr(),
            self.cell_heat.capacity(),
        )
    }
}

pub(super) struct AndersonHistory {
    previous: Pair,
    projected: Pair,
    directions: Vec<Pair>,
    used: usize,
    relaxation: Option<f64>,
    source_rate: f64,
}

/// Reusable acceleration and per-iteration step scratch.
///
/// Reserves Anderson history (`2d + 4` binary64 values per velocity face) alongside
/// per-face velocity/induction and per-cell heat scratch buffers. No load history
/// survives a new solve.
pub struct CouplingWorkspace {
    scratch: StepScratch,
    history: AndersonHistory,
}

/// Reusable scratch workspace for [`crate::PeriodicMhd3`] (`MhdState` and `OwnedMhdState`).
///
/// Reuses `mhd`-owned per-iteration velocity reconstruction, induction override, and
/// cell-heat buffers across steps and trials (and optional restarted Anderson history
/// when constructed via [`Self::with_anderson`]).
pub struct QuasiStaticWorkspace {
    scratch: StepScratch,
    history: Option<AndersonHistory>,
}

fn max_abs(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |m, x| m.max(x.abs()))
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
    /// Largest supported Anderson history depth.
    pub const fn max_depth() -> usize {
        MAX_COUPLING_DEPTH
    }

    /// Allocate scratch for this model and a positive depth up to [`Self::max_depth`].
    pub fn for_model(model: &PeriodicMhd3, depth: usize) -> Result<Self, CouplingError> {
        let history = AndersonHistory::for_model(model, depth)?;
        let scratch = StepScratch::for_model(model)?;
        Ok(Self { scratch, history })
    }

    pub(super) fn check_size(&self, expected: usize) -> Result<(), CouplingError> {
        self.scratch.check_size(expected)
    }

    pub(super) fn split_mut(&mut self) -> (&mut StepScratch, &mut AndersonHistory) {
        (&mut self.scratch, &mut self.history)
    }

    #[cfg(test)]
    pub(super) fn scratch_ptrs(&self) -> (*const [f64; 3], *const [f64; 3], *const f64, usize) {
        self.scratch.buffer_ptrs()
    }

    #[cfg(test)]
    pub(super) fn reset(&mut self, source: &[f64], timestep: f64) {
        self.history.reset(source, timestep);
    }

    #[cfg(test)]
    pub(super) fn propose(
        &mut self,
        trial: &[f64],
        measured: &[f64],
        budget: &StepBudget,
    ) -> Result<Option<Vec<f64>>, Error> {
        self.history.propose(trial, measured, budget)
    }
}

impl QuasiStaticWorkspace {
    /// Allocate reusable Picard step scratch buffers for `model` without Anderson history.
    pub fn for_model(model: &PeriodicMhd3) -> Result<Self, Error> {
        Ok(Self {
            scratch: StepScratch::for_model(model)?,
            history: None,
        })
    }

    /// Allocate reusable step scratch buffers plus restarted Anderson history of `depth`.
    pub fn with_anderson(model: &PeriodicMhd3, depth: usize) -> Result<Self, CouplingError> {
        let history = AndersonHistory::for_model(model, depth)?;
        let scratch = StepScratch::for_model(model)?;
        Ok(Self {
            scratch,
            history: Some(history),
        })
    }

    /// Configured Anderson mixing depth, or `None` when configured for Picard iteration.
    pub const fn anderson_depth(&self) -> Option<usize> {
        match &self.history {
            Some(history) => Some(history.directions.len()),
            None => None,
        }
    }

    pub(super) fn check_size(&self, expected: usize) -> Result<(), CouplingError> {
        self.scratch.check_size(expected)
    }

    pub(super) fn split_mut(&mut self) -> (&mut StepScratch, Option<&mut AndersonHistory>) {
        (&mut self.scratch, self.history.as_mut())
    }

    #[cfg(test)]
    pub(super) fn scratch_ptrs(&self) -> (*const [f64; 3], *const [f64; 3], *const f64, usize) {
        self.scratch.buffer_ptrs()
    }
}

impl AndersonHistory {
    fn for_model(model: &PeriodicMhd3, depth: usize) -> Result<Self, CouplingError> {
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

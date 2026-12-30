//! Compatible incidence operators and a checked, owned projection candidate.

use alloc::vec::Vec;

use crate::{Axis, Grid2};

mod certificate;
mod solve;

pub use certificate::{
    CertifiedGradientDefect, GradientDefectClaim, GradientDefectError, GradientDefectWitness,
    GradientWalkStep,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectionStage {
    PotentialDifference,
    PressureGradient,
    DivergenceFlux,
    DivergenceTail,
    DivergenceHead,
    KrylovInnerProduct,
    RelativeEnergyScale,
    RelativeEnergyChange,
    VelocityCorrection,
    KrylovBreakdown,
    KrylovStep,
    PotentialUpdate,
    ResidualUpdate,
    KrylovDirectionRatio,
    DirectionUpdate,
}

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum ProjectionError {
    #[error("projection field requires {expected} values, received {actual}")]
    Shape { expected: usize, actual: usize },
    #[error("nonfinite projection field value at index {index}")]
    Nonfinite { index: usize },
    #[error("unrepresentable inverse spacing on {axis:?}")]
    Geometry { axis: Axis },
    #[error("pressure potential must be zero at cell zero")]
    Gauge,
    #[error("projection tolerances must be finite and nonnegative")]
    Limits,
    #[error("projection scratch allocation failed")]
    Allocation,
    #[error("projection arithmetic failed during {0:?}")]
    Arithmetic(ProjectionStage),
    #[error("projection work allowance exhausted")]
    Work,
    #[error(
        "projection did not reach the divergence limit after {iterations} iterations: {divergence}"
    )]
    Residual { iterations: u32, divergence: f64 },
    #[error("projection relative squared-speed increase {actual} exceeds {limit}")]
    Energy { actual: f64, limit: f64 },
}

/// Measured acceptance thresholds, not certified floating or continuum bounds.
#[derive(Debug, Clone, Copy)]
pub struct ProjectionLimits {
    divergence: f64,
    relative_energy_growth: f64,
    iterations: u32,
}

impl ProjectionLimits {
    pub fn new(
        divergence: f64,
        relative_energy_growth: f64,
        iterations: u32,
    ) -> Result<Self, ProjectionError> {
        if [divergence, relative_energy_growth]
            .into_iter()
            .any(|x| !x.is_finite() || x < 0.0)
        {
            return Err(ProjectionError::Limits);
        }
        Ok(Self {
            divergence,
            relative_energy_growth,
            iterations,
        })
    }

    pub fn divergence(self) -> f64 {
        self.divergence
    }
    pub fn relative_energy_growth(self) -> f64 {
        self.relative_energy_growth
    }
    pub fn iterations(self) -> u32 {
        self.iterations
    }
}

/// Credits for initialization, one Krylov iteration, or one independent assessment.
/// Each phase is O(cells + faces); this is not a CPU-cycle or allocator bound.
#[derive(Debug)]
pub struct ProjectionBudget {
    remaining: u32,
}

impl ProjectionBudget {
    pub fn new(phases: u32) -> Self {
        Self { remaining: phases }
    }
    pub fn remaining(&self) -> u32 {
        self.remaining
    }
    fn charge(&mut self) -> Result<(), ProjectionError> {
        self.remaining = self.remaining.checked_sub(1).ok_or(ProjectionError::Work)?;
        Ok(())
    }
}

/// Periodic faces or zero exterior normal velocity, without a tangential wall law.
#[derive(Debug)]
pub struct Projection2 {
    grid: Grid2,
    inverse_spacing: [Option<f64>; 2],
}

#[derive(Debug)]
pub struct FaceVelocity<'a> {
    operator: &'a Projection2,
    values: Vec<f64>,
}

/// Projection potential in m²/s, pinned to zero at cell zero.
/// Recovering physical pressure additionally needs a density and timestep law.
#[derive(Debug)]
pub struct PressurePotential<'a> {
    operator: &'a Projection2,
    values: Vec<f64>,
}

#[derive(Debug)]
pub struct FaceGradient<'a> {
    operator: &'a Projection2,
    values: Vec<f64>,
}

#[derive(Debug)]
pub struct CellDivergence<'a> {
    operator: &'a Projection2,
    values: Vec<f64>,
}

#[derive(Debug, Clone, Copy)]
pub struct ProjectionReceipt {
    limits: ProjectionLimits,
    iterations: u32,
    phases: u32,
    initial_divergence: f64,
    final_divergence: f64,
    relative_energy_change: f64,
}

impl ProjectionReceipt {
    pub fn limits(self) -> ProjectionLimits {
        self.limits
    }
    pub fn iterations(self) -> u32 {
        self.iterations
    }
    pub fn phases(self) -> u32 {
        self.phases
    }
    pub fn initial_divergence(self) -> f64 {
        self.initial_divergence
    }
    pub fn final_divergence(self) -> f64 {
        self.final_divergence
    }
    pub fn relative_energy_change(self) -> f64 {
        self.relative_energy_change
    }
}

/// Dropping this capability cancels installation; spent work remains spent.
#[derive(Debug)]
pub struct PreparedProjection<'s, 'a> {
    source: &'s mut FaceVelocity<'a>,
    candidate: Vec<f64>,
    potential: PressurePotential<'a>,
    receipt: ProjectionReceipt,
}

#[derive(Debug)]
pub struct ProjectionOutcome<'a> {
    pub retired: FaceVelocity<'a>,
    pub potential: PressurePotential<'a>,
    pub receipt: ProjectionReceipt,
}

impl Projection2 {
    pub fn new(grid: Grid2) -> Result<Self, ProjectionError> {
        let mut inverse_spacing = [None; 2];
        for axis in [Axis::X, Axis::Y] {
            let i = axis.index();
            if grid.shape()[i] > 1 {
                // One correctly rounded quotient, refused if it overflows. No finite
                // spacing is large enough for it to round to zero.
                let inverse = 1.0 / grid.spacing()[i];
                if !inverse.is_finite() {
                    return Err(ProjectionError::Geometry { axis });
                }
                inverse_spacing[i] = Some(inverse);
            }
        }
        Ok(Self {
            grid,
            inverse_spacing,
        })
    }

    pub fn grid(&self) -> &Grid2 {
        &self.grid
    }
    pub fn inverse_spacing(&self, axis: Axis) -> Option<f64> {
        self.inverse_spacing[axis.index()]
    }

    pub fn velocity(&self, values: Vec<f64>) -> Result<FaceVelocity<'_>, ProjectionError> {
        admit(&values, self.grid.face_count())?;
        Ok(FaceVelocity {
            operator: self,
            values,
        })
    }

    pub fn potential(&self, values: Vec<f64>) -> Result<PressurePotential<'_>, ProjectionError> {
        admit(&values, self.grid.cells())?;
        if values[0] != 0.0 {
            return Err(ProjectionError::Gauge);
        }
        Ok(PressurePotential {
            operator: self,
            values,
        })
    }

    fn gradient(&self, potential: &[f64], output: &mut [f64]) -> Result<(), ProjectionError> {
        for (f, value) in self.grid.faces().zip(output) {
            let k = self.inverse_spacing(f.axis()).expect("face axis is active");
            let difference = finite(
                potential[f.head()] - potential[f.tail()],
                ProjectionStage::PotentialDifference,
            )?;
            *value = finite(k * difference, ProjectionStage::PressureGradient)?;
        }
        Ok(())
    }

    fn divergence(&self, velocity: &[f64], output: &mut [f64]) -> Result<(), ProjectionError> {
        output.fill(0.0);
        for (f, &value) in self.grid.faces().zip(velocity) {
            let k = self.inverse_spacing(f.axis()).expect("face axis is active");
            let flux = finite(k * value, ProjectionStage::DivergenceFlux)?;
            output[f.tail()] = finite(output[f.tail()] + flux, ProjectionStage::DivergenceTail)?;
            output[f.head()] = finite(output[f.head()] - flux, ProjectionStage::DivergenceHead)?;
        }
        Ok(())
    }
}

impl<'a> FaceVelocity<'a> {
    pub fn operator(&self) -> &'a Projection2 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
    pub fn divergence(&self) -> Result<CellDivergence<'a>, ProjectionError> {
        let mut values = zeros(self.operator.grid.cells())?;
        self.operator.divergence(&self.values, &mut values)?;
        Ok(CellDivergence {
            operator: self.operator,
            values,
        })
    }

    pub fn prepare(
        &mut self,
        limits: ProjectionLimits,
        budget: &mut ProjectionBudget,
    ) -> Result<PreparedProjection<'_, 'a>, ProjectionError> {
        let (candidate, potential, receipt) =
            solve::project(self.operator, &self.values, limits, budget)?;
        Ok(PreparedProjection {
            source: self,
            candidate,
            potential,
            receipt,
        })
    }

    /// Prepare a projection while invoking `checkpoint` before and between Krylov iterations.
    ///
    /// Returns `Err(e)` immediately if `checkpoint` fails, leaving `self` unmodified and spent
    /// phases charged on `budget`. Returns `Ok(Err(err))` on solver or budget failure.
    pub fn prepare_with_checkpoint<E>(
        &mut self,
        limits: ProjectionLimits,
        budget: &mut ProjectionBudget,
        checkpoint: impl FnMut() -> Result<(), E>,
    ) -> Result<Result<PreparedProjection<'_, 'a>, ProjectionError>, E> {
        let inner = solve::project_with_checkpoint(
            self.operator,
            &self.values,
            limits,
            budget,
            checkpoint,
        )?;
        Ok(
            inner.map(|(candidate, potential, receipt)| PreparedProjection {
                source: self,
                candidate,
                potential,
                receipt,
            }),
        )
    }
}

impl<'a> PressurePotential<'a> {
    pub fn operator(&self) -> &'a Projection2 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
    pub fn gradient(&self) -> Result<FaceGradient<'a>, ProjectionError> {
        let mut values = zeros(self.operator.grid.face_count())?;
        self.operator.gradient(&self.values, &mut values)?;
        Ok(FaceGradient {
            operator: self.operator,
            values,
        })
    }
}

impl<'a> FaceGradient<'a> {
    pub fn operator(&self) -> &'a Projection2 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}

impl<'a> CellDivergence<'a> {
    pub fn operator(&self) -> &'a Projection2 {
        self.operator
    }
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
    pub fn maximum(&self) -> f64 {
        maximum(&self.values)
    }
}

impl<'a> PreparedProjection<'_, 'a> {
    pub fn candidate(&self) -> &[f64] {
        &self.candidate
    }
    pub fn potential(&self) -> &PressurePotential<'a> {
        &self.potential
    }
    pub fn receipt(&self) -> ProjectionReceipt {
        self.receipt
    }
    pub fn commit(self) -> ProjectionOutcome<'a> {
        let values = core::mem::replace(&mut self.source.values, self.candidate);
        ProjectionOutcome {
            retired: FaceVelocity {
                operator: self.source.operator,
                values,
            },
            potential: self.potential,
            receipt: self.receipt,
        }
    }
}

fn admit(values: &[f64], expected: usize) -> Result<(), ProjectionError> {
    if values.len() != expected {
        return Err(ProjectionError::Shape {
            expected,
            actual: values.len(),
        });
    }
    for (index, &value) in values.iter().enumerate() {
        if !value.is_finite() {
            return Err(ProjectionError::Nonfinite { index });
        }
    }
    Ok(())
}

fn zeros(len: usize) -> Result<Vec<f64>, ProjectionError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| ProjectionError::Allocation)?;
    result.resize(len, 0.0);
    Ok(result)
}

fn finite(value: f64, stage: ProjectionStage) -> Result<f64, ProjectionError> {
    if value.is_finite() {
        Ok(value)
    } else {
        Err(ProjectionError::Arithmetic(stage))
    }
}

fn maximum(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |m, v| m.max(v.abs()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Boundary, GridLimits};
    use alloc::vec;

    #[test]
    fn prepare_with_checkpoint_matches_prepare_and_aborts_on_interrupt() {
        let grid = Grid2::new(
            [1, 16],
            [1.0, 16.0],
            [Boundary::Insulated, Boundary::Insulated],
            GridLimits {
                cells: 16,
                faces: 32,
            },
        )
        .expect("valid insulated strip");
        let proj = Projection2::new(grid).expect("valid projection");
        let mut init = vec![0.0; proj.grid().face_count()];
        init[0] = 1.0;

        let limits = ProjectionLimits::new(1e-12, 1e-9, 100).expect("valid limits");
        let mut v_ref = proj.velocity(init.clone()).expect("valid velocity");
        let mut b_ref = ProjectionBudget::new(250);
        let ref_outcome = v_ref
            .prepare(limits, &mut b_ref)
            .expect("converges")
            .commit();

        let mut v_chk = proj.velocity(init.clone()).expect("valid velocity");
        let mut b_chk = ProjectionBudget::new(250);
        let mut checks = 0usize;
        let chk_outcome = v_chk
            .prepare_with_checkpoint(limits, &mut b_chk, || -> Result<(), &'static str> {
                checks += 1;
                Ok(())
            })
            .expect("not interrupted")
            .expect("converges")
            .commit();
        assert_eq!(v_chk.as_slice(), v_ref.as_slice());
        assert_eq!(
            chk_outcome.receipt.iterations(),
            ref_outcome.receipt.iterations()
        );
        assert_eq!(b_chk.remaining(), b_ref.remaining());
        assert!(checks > 1);

        let mut v_int = proj.velocity(init.clone()).expect("valid velocity");
        let mut b_int = ProjectionBudget::new(250);
        let mut calls = 0usize;
        let err = v_int
            .prepare_with_checkpoint(limits, &mut b_int, || {
                calls += 1;
                if calls >= 3 {
                    Err("interrupted")
                } else {
                    Ok(())
                }
            })
            .err();
        assert_eq!(err, Some("interrupted"));
        assert_eq!(v_int.as_slice(), init.as_slice());
        assert!(b_int.remaining() < 250);
    }
}

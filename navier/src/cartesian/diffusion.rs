use crate::{NumericalError, reference::transport::FaceOverflow, scaled::Scaled};

use super::{Axis, Grid2};

#[derive(Debug, Clone, PartialEq, thiserror::Error)]
pub enum DiffusionError {
    #[error(transparent)]
    Numerical(#[from] NumericalError),
    #[error("unrepresentable Cartesian diffusion rate on {axis:?}")]
    Rate { axis: Axis },
    #[error("Cartesian RHS allocation failed")]
    Allocation,
    #[error("Cartesian face {face} overflowed at {stage:?}")]
    Face { face: usize, stage: FaceOverflow },
}

/// Symmetric amount transfer at stored nonnegative rates `D / h_axis²`.
#[derive(Debug)]
pub struct Diffusion2 {
    grid: Grid2,
    rates: [Option<f64>; 2],
}

/// Nonnegative finite amounts bound to their owning spatial operator.
#[derive(Debug)]
pub struct CellAmounts<'a> {
    operator: &'a Diffusion2,
    values: Vec<f64>,
}

/// Signed finite amount derivatives in the owning grid's cell order.
#[derive(Debug)]
pub struct AmountRates<'a> {
    operator: &'a Diffusion2,
    values: Vec<f64>,
}

impl Diffusion2 {
    /// Diffusivity is in m²/s. Positive rates that round to zero are refused.
    pub fn new(grid: Grid2, diffusivity: f64) -> Result<Self, DiffusionError> {
        if !diffusivity.is_finite() || diffusivity < 0.0 {
            return Err(NumericalError::Parameter("Cartesian diffusivity").into());
        }
        let mut rates = [None; 2];
        for axis in [Axis::X, Axis::Y] {
            let i = axis.index();
            if grid.shape()[i] == 1 {
                continue;
            }
            let h = grid.spacing()[i];
            rates[i] = Some(if diffusivity == 0.0 {
                0.0
            } else {
                Scaled::new(diffusivity)
                    .div(Scaled::new(h))
                    .div(Scaled::new(h))
                    .round()
                    .map_err(|_| DiffusionError::Rate { axis })?
            });
        }
        Ok(Self { grid, rates })
    }

    pub fn grid(&self) -> &Grid2 {
        &self.grid
    }

    /// An insulated singleton axis has no faces and no rate to represent.
    pub fn rate(&self, axis: Axis) -> Option<f64> {
        self.rates[axis.index()]
    }

    pub fn amounts(&self, values: Vec<f64>) -> Result<CellAmounts<'_>, DiffusionError> {
        if values.len() != self.grid.cells() {
            return Err(NumericalError::Shape {
                expected: self.grid.cells(),
                actual: values.len(),
            }
            .into());
        }
        for (cell, &value) in values.iter().enumerate() {
            if !value.is_finite() {
                return Err(NumericalError::Nonfinite.into());
            }
            if value < 0.0 {
                return Err(NumericalError::Negative { cell, value }.into());
            }
        }
        Ok(CellAmounts {
            operator: self,
            values,
        })
    }
}

impl<'a> CellAmounts<'a> {
    pub fn operator(&self) -> &'a Diffusion2 {
        self.operator
    }

    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }

    /// Visits each admitted face once. Products, flux and accumulators round
    /// separately, matching the existing finite face reference. Failure exposes
    /// no partial RHS and leaves these amounts untouched.
    pub fn rhs(&self) -> Result<AmountRates<'a>, DiffusionError> {
        let mut values = Vec::new();
        values
            .try_reserve_exact(self.values.len())
            .map_err(|_| DiffusionError::Allocation)?;
        values.resize(self.values.len(), 0.0);
        for (index, face) in self.operator.grid.faces().enumerate() {
            let finite = |value: f64, stage| {
                if value.is_finite() {
                    Ok(value)
                } else {
                    Err(DiffusionError::Face { face: index, stage })
                }
            };
            let tail = face.tail();
            let head = face.head();
            let rate = self
                .operator
                .rate(face.axis())
                .expect("face axis is active");
            let forward = finite(rate * self.values[tail], FaceOverflow::RightProduct)?;
            let backward = finite(rate * self.values[head], FaceOverflow::LeftProduct)?;
            let flux = finite(forward - backward, FaceOverflow::Flux)?;
            let left = finite(values[tail] - flux, FaceOverflow::LeftAccumulator)?;
            let right = finite(values[head] + flux, FaceOverflow::RightAccumulator)?;
            values[tail] = left;
            values[head] = right;
        }
        Ok(AmountRates {
            operator: self.operator,
            values,
        })
    }
}

impl<'a> AmountRates<'a> {
    pub fn operator(&self) -> &'a Diffusion2 {
        self.operator
    }

    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }
}

//! Complete scalar Haar analysis with retained physical backing.

use super::{Axis, CellAmounts, Grid2};
use crate::scaled::Scaled;

/// Per-operation bounds, in binary64 words, and maximum pyramid depth.
#[derive(Debug, Clone, Copy)]
pub struct HaarLimits {
    pub coefficients: usize,
    pub scratch: usize,
    pub levels: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HaarStage {
    Mean,
    Detail,
    Reconstruction,
}

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum HaarError {
    #[error("Haar cell count {count} on {axis:?} is not a power of two")]
    Dyadic { axis: Axis, count: usize },
    #[error("Haar coefficient count {requested} exceeds limit {limit}")]
    Coefficients { requested: usize, limit: usize },
    #[error("Haar scratch count {requested} exceeds limit {limit}")]
    Scratch { requested: usize, limit: usize },
    #[error("Haar depth {requested} exceeds limit {limit}")]
    Levels { requested: u32, limit: u32 },
    #[error("Haar source belongs to a different grid")]
    Geometry,
    #[error("Haar field or scratch allocation failed")]
    Allocation,
    #[error("Haar arithmetic failed during {stage:?} at level {level}, {axis:?}, cell {cell}")]
    Arithmetic {
        stage: HaarStage,
        level: u32,
        axis: Axis,
        cell: usize,
    },
    #[error("Haar round-trip measurement overflowed at cell {cell}")]
    Assessment { cell: usize },
}

/// Detail direction. The first coordinate in each pair has positive sign.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HaarBand2 {
    X,
    Y,
    XY,
}

/// Dyadic scalar layout borrowing the actual admitted uniform geometry.
#[derive(Debug)]
pub struct HaarLayout2<'g> {
    grid: &'g Grid2,
    axis_levels: [u32; 2],
    levels: u32,
    scratch_len: usize,
}

/// Signed, mean-normalized coefficients retaining all levels and source amounts.
#[derive(Debug)]
pub struct HaarCoefficients2<'a, 'g> {
    layout: &'a HaarLayout2<'g>,
    source: &'a [f64],
    values: Vec<f64>,
}

/// Read-only rectangular band within the packed coefficient field.
#[derive(Debug, Clone, Copy)]
pub struct HaarDetail2<'a> {
    values: &'a [f64],
    stride: usize,
    origin: [usize; 2],
    shape: [usize; 2],
}

/// Finite signed reconstruction, separate from admitted physical amounts.
#[derive(Debug)]
pub struct HaarReconstruction2<'a, 'g> {
    layout: &'a HaarLayout2<'g>,
    source: &'a [f64],
    values: Vec<f64>,
    receipt: HaarRoundTrip,
}

/// Binary64 measurements against the retained source, not error certificates.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct HaarRoundTrip {
    max_absolute_error: f64,
    negative_cells: usize,
    matches_source_bits: bool,
}

impl<'g> HaarLayout2<'g> {
    /// A singleton axis is inactive. This does not alter `Grid2` admission.
    pub fn new(grid: &'g Grid2, limits: HaarLimits) -> Result<Self, HaarError> {
        let shape = grid.shape();
        for axis in [Axis::X, Axis::Y] {
            let count = shape[axis.index()];
            if !count.is_power_of_two() {
                return Err(HaarError::Dyadic { axis, count });
            }
        }
        let axis_levels = shape.map(usize::trailing_zeros);
        let levels = axis_levels[0].max(axis_levels[1]);
        let scratch_len = if levels == 0 {
            0
        } else {
            shape[0].max(shape[1])
        };
        if grid.cells() > limits.coefficients {
            return Err(HaarError::Coefficients {
                requested: grid.cells(),
                limit: limits.coefficients,
            });
        }
        if scratch_len > limits.scratch {
            return Err(HaarError::Scratch {
                requested: scratch_len,
                limit: limits.scratch,
            });
        }
        if levels > limits.levels {
            return Err(HaarError::Levels {
                requested: levels,
                limit: limits.levels,
            });
        }
        Ok(Self {
            grid,
            axis_levels,
            levels,
            scratch_len,
        })
    }

    pub fn grid(&self) -> &'g Grid2 {
        self.grid
    }

    pub fn shape(&self) -> [usize; 2] {
        self.grid.shape()
    }

    pub fn levels(&self) -> u32 {
        self.levels
    }

    pub fn scratch_len(&self) -> usize {
        self.scratch_len
    }

    /// Takes an immutable source borrow; no numerical result can replace it.
    pub fn analyze<'a>(
        &'a self,
        source: &'a CellAmounts<'_>,
    ) -> Result<HaarCoefficients2<'a, 'g>, HaarError> {
        if !std::ptr::eq(self.grid, source.operator().grid()) {
            return Err(HaarError::Geometry);
        }
        let mut values = copy_field(source.as_slice())?;
        let mut scratch = zero_field(self.scratch_len)?;
        for level in 0..self.levels {
            for axis in [Axis::X, Axis::Y] {
                transform_lines(self, &mut values, &mut scratch, level, axis, false)?;
            }
        }
        Ok(HaarCoefficients2 {
            layout: self,
            source: source.as_slice(),
            values,
        })
    }

    fn active_shape(&self, level: u32) -> [usize; 2] {
        std::array::from_fn(|i| self.shape()[i] >> level.min(self.axis_levels[i]))
    }
}

impl<'a, 'g> HaarCoefficients2<'a, 'g> {
    pub fn layout(&self) -> &'a HaarLayout2<'g> {
        self.layout
    }

    pub fn source_amounts(&self) -> &'a [f64] {
        self.source
    }

    /// Packed in the original grid's row-major order, with coarser means at origin.
    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }

    /// Mean fine-cell amount over the whole grid, not an aggregated coarse amount.
    pub fn scaling(&self) -> f64 {
        self.values[0]
    }

    /// Level zero is finest. Inactive axes have no corresponding detail band.
    pub fn details(&self, level: u32, band: HaarBand2) -> Option<HaarDetail2<'_>> {
        if level >= self.layout.levels {
            return None;
        }
        let [width, height] = self.layout.active_shape(level);
        let low = [width.div_ceil(2), height.div_ceil(2)];
        let origin = match band {
            HaarBand2::X if width > 1 => [low[0], 0],
            HaarBand2::Y if height > 1 => [0, low[1]],
            HaarBand2::XY if width > 1 && height > 1 => low,
            _ => return None,
        };
        Some(HaarDetail2 {
            values: &self.values,
            stride: self.layout.shape()[0],
            origin,
            shape: low,
        })
    }

    /// Reverses every level and measures error against the retained source.
    /// Arithmetic refusal exposes no partial reconstruction.
    pub fn reconstruct(&self) -> Result<HaarReconstruction2<'a, 'g>, HaarError> {
        let mut values = copy_field(&self.values)?;
        let mut scratch = zero_field(self.layout.scratch_len)?;
        for level in (0..self.layout.levels).rev() {
            for axis in [Axis::Y, Axis::X] {
                transform_lines(self.layout, &mut values, &mut scratch, level, axis, true)?;
            }
        }
        let mut receipt = HaarRoundTrip {
            max_absolute_error: 0.0,
            negative_cells: 0,
            matches_source_bits: true,
        };
        for (cell, (&value, &source)) in values.iter().zip(self.source).enumerate() {
            let error = (value - source).abs();
            if !error.is_finite() {
                return Err(HaarError::Assessment { cell });
            }
            receipt.max_absolute_error = receipt.max_absolute_error.max(error);
            receipt.negative_cells += usize::from(value < 0.0);
            receipt.matches_source_bits &= value.to_bits() == source.to_bits();
        }
        Ok(HaarReconstruction2 {
            layout: self.layout,
            source: self.source,
            values,
            receipt,
        })
    }
}

impl HaarDetail2<'_> {
    pub fn shape(&self) -> [usize; 2] {
        self.shape
    }

    pub fn get(&self, x: usize, y: usize) -> Option<f64> {
        if x >= self.shape[0] || y >= self.shape[1] {
            return None;
        }
        Some(self.values[(self.origin[1] + y) * self.stride + self.origin[0] + x])
    }

    pub fn iter(&self) -> impl Iterator<Item = f64> + '_ {
        (0..self.shape[1]).flat_map(move |y| {
            let start = (self.origin[1] + y) * self.stride + self.origin[0];
            self.values[start..start + self.shape[0]].iter().copied()
        })
    }
}

impl<'a, 'g> HaarReconstruction2<'a, 'g> {
    pub fn layout(&self) -> &'a HaarLayout2<'g> {
        self.layout
    }

    pub fn source_amounts(&self) -> &'a [f64] {
        self.source
    }

    pub fn as_slice(&self) -> &[f64] {
        &self.values
    }

    pub fn receipt(&self) -> HaarRoundTrip {
        self.receipt
    }
}

impl HaarRoundTrip {
    /// In the source's amount units; subtraction and maximum are native measurements.
    pub fn max_absolute_error(self) -> f64 {
        self.max_absolute_error
    }

    pub fn negative_cells(self) -> usize {
        self.negative_cells
    }

    pub fn matches_source_bits(self) -> bool {
        self.matches_source_bits
    }
}

fn zero_field(len: usize) -> Result<Vec<f64>, HaarError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(len)
        .map_err(|_| HaarError::Allocation)?;
    values.resize(len, 0.0);
    Ok(values)
}

fn copy_field(source: &[f64]) -> Result<Vec<f64>, HaarError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(source.len())
        .map_err(|_| HaarError::Allocation)?;
    values.extend_from_slice(source);
    Ok(values)
}

/// Constant-size scaled chains avoid overflow before division and preserve
/// representable subnormal means. Nonzero outputs rounding to zero are refused.
fn combine(left: f64, right: f64, half: bool) -> Result<f64, ()> {
    match Scaled::sum(left, right) {
        None => Ok(0.0),
        Some(sum) => {
            let value = if half { sum.div(Scaled::new(2.0)) } else { sum };
            value.round().map_err(|_| ())
        }
    }
}

fn transform_lines(
    layout: &HaarLayout2<'_>,
    values: &mut [f64],
    scratch: &mut [f64],
    level: u32,
    axis: Axis,
    inverse: bool,
) -> Result<(), HaarError> {
    let shape = layout.active_shape(level);
    let len = shape[axis.index()];
    if len == 1 {
        return Ok(());
    }
    let (lines, stride) = match axis {
        Axis::X => (shape[1], 1),
        Axis::Y => (shape[0], layout.shape()[0]),
    };
    let half = len / 2;
    for line in 0..lines {
        let base = match axis {
            Axis::X => line * layout.shape()[0],
            Axis::Y => line,
        };
        for pair in 0..half {
            let (left, right, first, second, first_stage, second_stage) = if inverse {
                (
                    values[base + pair * stride],
                    values[base + (half + pair) * stride],
                    2 * pair,
                    2 * pair + 1,
                    HaarStage::Reconstruction,
                    HaarStage::Reconstruction,
                )
            } else {
                (
                    values[base + 2 * pair * stride],
                    values[base + (2 * pair + 1) * stride],
                    pair,
                    half + pair,
                    HaarStage::Mean,
                    HaarStage::Detail,
                )
            };
            for (target, right, stage) in
                [(first, right, first_stage), (second, -right, second_stage)]
            {
                scratch[target] =
                    combine(left, right, !inverse).map_err(|()| HaarError::Arithmetic {
                        stage,
                        level,
                        axis,
                        cell: base + target * stride,
                    })?;
            }
        }
        for (offset, &value) in scratch[..len].iter().enumerate() {
            values[base + offset * stride] = value;
        }
    }
    Ok(())
}

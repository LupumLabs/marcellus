//! Parent-cell flux reconstruction and unit-grid magnetic energies.

use super::{Axis, COCHAIN_SCALE, ClosedFaces, GeometryError, vector::ratio};
use hce::{ExactSum64, WorkMeter, WorkUsage};

/// The lowest-order Raviart-Thomas field of a Cartesian cell.
/// Each physical component is affine along its own axis. Restricting it
/// to a tetrahedron keeps the entire affine field, including planar nulls.
pub struct Rt0 {
    faces: [[f64; 2]; 3],
    spacing: [f64; 3],
}

impl ClosedFaces<'_> {
    /// Sample the six oriented parent fluxes once, before subdivision.
    /// Reserves six reads, one round and three actions.
    ///
    /// # Errors
    ///
    /// Refuses an invalid cell or insufficient work.
    pub fn rt0(&self, cell: [u32; 3], meter: &mut WorkMeter) -> Result<Rt0, GeometryError> {
        let faces = self.sample(cell, meter)?;
        Ok(Rt0 {
            faces,
            spacing: self.field().domain().1,
        })
    }

    /// Integrate perturbation energy over every parent exactly once on a
    /// unit grid with unit permeability. The uniform guide is in tesla.
    /// Charges 6 reads, 1 round and 39 products per cell.
    ///
    /// # Errors
    ///
    /// Refuses nonunit spacing, non-finite guide or insufficient work.
    pub fn unit_energy(
        &self,
        guide: [f32; 3],
        meter: &mut WorkMeter,
    ) -> Result<UnitEnergy, GeometryError> {
        let (grid, spacing) = self.field().domain();
        for axis in [Axis::X, Axis::Y, Axis::Z] {
            if spacing[axis.index()] != 1. {
                return Err(GeometryError::NonUnit(axis));
            }
        }
        if let Some(at) = guide.iter().position(|x| !x.is_finite()) {
            return Err(GeometryError::NonFinite { at });
        }
        let cells = u64::from(grid.cells());
        meter.charge(WorkUsage {
            read_words: 6 * cells,
            rounds: cells,
            actions: 39 * cells,
        })?;
        let mut energy = UnitEnergy {
            means: ExactSum64::ZERO,
            variation: ExactSum64::ZERO,
        };
        let [nx, ny, nz] = grid.extents();
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    for ([lo, hi], g) in self.field().fluxes([x, y, z]).into_iter().zip(guide) {
                        square(&mut energy.means, [lo, hi, -2. * f64::from(g)])?;
                        square(&mut energy.variation, [hi, -lo])?;
                    }
                }
            }
        }
        Ok(energy)
    }
}

impl Rt0 {
    /// Evaluate the physical vector at a point in the closed unit cube.
    ///
    /// # Errors
    ///
    /// Rejects non-finite or exterior coordinates.
    pub fn at(&self, point: [f64; 3]) -> Result<[f64; 3], GeometryError> {
        let reference = self.reference(point)?;
        let mut field = [0.; 3];
        for axis in [Axis::X, Axis::Y, Axis::Z] {
            let [a, b] = axis.tangents().map(Axis::index);
            let area = self.spacing[a] * self.spacing[b];
            field[axis.index()] = ratio(reference[axis.index()], area * COCHAIN_SCALE)?;
        }
        Ok(field)
    }

    pub(super) fn reference(&self, point: [f64; 3]) -> Result<[ExactSum64; 3], GeometryError> {
        let mut v = [ExactSum64::ZERO; 3];
        for (k, &t) in point.iter().enumerate() {
            if !(0.0..=1.0).contains(&t) {
                return Err(GeometryError::Outside);
            }
            v[k] = affine(self.faces[k], 0., t)?;
        }
        Ok(v)
    }

    /// Exact flux on one positive-normal tile of a dyadic subdivision.
    /// Plane i is at i / 2^depth. Every tile on that plane has the same
    /// flux. Through depth 24 all grid planes are representable in binary32.
    /// Returns None for a deeper grid or a plane outside the parent.
    pub fn tile_flux(&self, axis: Axis, depth: u8, plane: u32) -> Option<ExactSum64> {
        if depth > 24 {
            return None;
        }
        let count = 1_u32 << depth;
        if plane > count {
            return None;
        }
        let t = f64::from(plane) / f64::from(count);
        let area = 1. / (f64::from(count) * f64::from(count));
        let [lo, hi] = self.faces[axis.index()];
        let mut flux = ExactSum64::ZERO;
        flux.add_product(lo, (1. - t) * area)
            .expect("bounded dyadic tile");
        flux.add_product(hi, t * area).expect("bounded dyadic tile");
        Some(flux)
    }
}

// Keep the integer shift separate when extrapolating to a neighboring
// cell's endpoint. Adding it to a tiny local coordinate can erase a root.
pub(super) fn affine(faces: [f64; 2], shift: f64, t: f64) -> Result<ExactSum64, GeometryError> {
    let [lo, hi] = faces.map(|f| f * COCHAIN_SCALE);
    let mut sum = ExactSum64::from_f64(lo)?;
    for x in [shift, t] {
        if x != 0. {
            sum.add_product(x, hi)?;
            sum.sub_product(x, lo)?;
        }
    }
    Ok(sum)
}

fn square<const N: usize>(sum: &mut ExactSum64, terms: [f64; N]) -> Result<(), GeometryError> {
    for a in terms {
        for b in terms {
            sum.add_product(a, b)?;
        }
    }
    Ok(())
}

/// Four integrals of the same closed field on a unit grid.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EnergyModel {
    /// Constant vector at each cell center.
    CellMean,
    /// Parent Raviart-Thomas field, also on any exact affine restriction.
    BoxAffine,
    /// Six constant Whitney fields on the ordered Kuhn tetrahedra.
    KuhnWhitney,
    /// Average of squared opposite face samples.
    Staggered,
}

/// Perturbation energy in joules for unit cells and permeability one.
/// These quantities refer only to the supplied face values. A display
/// cochain cannot replace an independently recorded solver ledger.
pub struct UnitEnergy {
    means: ExactSum64,
    variation: ExactSum64,
}

impl UnitEnergy {
    /// Exact numerator of the energy with common denominator 72.
    /// With cell energy C and variation G = sum (hi - lo)^2 / 8,
    /// the four models give C, C + G/3, C + 7G/9 and C + G.
    pub fn numerator(&self, model: EnergyModel) -> ExactSum64 {
        let factor = match model {
            EnergyModel::CellMean => 0,
            EnergyModel::BoxAffine => 3,
            EnergyModel::KuhnWhitney => 7,
            EnergyModel::Staggered => 9,
        };
        let mut sum = ExactSum64::ZERO;
        for _ in 0..9 {
            sum.add_exact(&self.means)
                .expect("bounded grid of binary32 values");
        }
        for _ in 0..factor {
            sum.add_exact(&self.variation)
                .expect("bounded grid of binary32 values");
        }
        sum
    }

    /// Round the energy once, after division by 72.
    pub fn value(&self, model: EnergyModel) -> f64 {
        // All inputs are binary32 and the cell count is bounded. Even
        // the residual at a halfway point fits the exact accumulator.
        ratio(self.numerator(model), 72.).expect("bounded unit-grid energy")
    }
}

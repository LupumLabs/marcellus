use navier::cartesian::{Axis3, Grid3};
use num_bigint::{BigInt, BigUint};

use crate::{
    ArithmeticStage, Error,
    binary64::{nearest, units},
    error::finite,
    filled,
    transfer_kernel::{quadratic_taps, transverse_slots},
};

/// Collocation of transverse velocities and the matching force transpose.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub enum TransverseTransfer {
    /// Symmetric four-point average. Some grid-scale shears have zero drive.
    #[default]
    Midpoint,
    /// Oriented tensor quadratic. Resolves the alternating transverse shear
    /// but breaks reflection symmetry and can overshoot the input range.
    OrientedQuadratic,
}

impl TransverseTransfer {
    fn shift(self) -> usize {
        match self {
            Self::Midpoint => 2,
            Self::OrientedQuadratic => 6,
        }
    }
}

/// Exact density × stored cell volume, in units of 2^-2148 kg.
#[derive(Debug)]
pub(crate) struct FaceMass(BigUint);

impl FaceMass {
    pub(crate) fn new(density: f64, volume: f64) -> Result<Self, Error> {
        // Preserve the model's admitted binary64 mass range. The work and
        // acceleration use the exact product of the two admitted input words.
        let rounded = density * volume;
        if !(density.is_finite() && density > 0.0 && rounded.is_finite() && rounded > 0.0) {
            return Err(Error::Mass);
        }
        let mass = units(density) * units(volume);
        Ok(Self(mass.into_parts().1))
    }

    fn acceleration(&self, numerator: BigInt, transfer: TransverseTransfer) -> f64 {
        // Force units are 2^(-1074-shift) N and mass units are 2^-2148 kg.
        nearest(numerator, &self.0, 1074 - transfer.shift() as i64)
    }
}

enum Row {
    Normal(usize),
    Midpoint([usize; 4]),
    Quadratic([[(usize, i32); 3]; 3]),
}

impl Row {
    fn numerator(
        self,
        transfer: TransverseTransfer,
        load: impl Fn(usize) -> Result<BigInt, Error>,
    ) -> Result<BigInt, Error> {
        let mut result = BigInt::default();
        match self {
            Self::Normal(i) => return Ok(load(i)? << transfer.shift()),
            Self::Midpoint(slots) => {
                for i in slots {
                    result += load(i)?;
                }
            }
            Self::Quadratic(taps) => {
                for (i, weight) in taps.into_iter().flatten() {
                    result += load(i)? * weight;
                }
            }
        }
        Ok(result)
    }
}

fn face_rows(grid: &Grid3, transfer: TransverseTransfer) -> impl Iterator<Item = [Row; 3]> + '_ {
    grid.faces().enumerate().map(move |(index, face)| {
        let normal = face.axis().index();
        let tail = face.tail();
        let head = face.head();
        std::array::from_fn(|component| {
            if component == normal {
                return Row::Normal(index);
            }
            let axis = [Axis3::X, Axis3::Y, Axis3::Z][component];
            let base = component * grid.cells();
            // Grid3 bounds every periodic neighbor and all three face blocks.
            match transfer {
                TransverseTransfer::Midpoint => {
                    let tail_back = grid.neighbor(tail, axis, false).unwrap();
                    let head_back = grid.neighbor(head, axis, false).unwrap();
                    let (a, b, c, d) = transverse_slots(base, tail, tail_back, head, head_back);
                    Row::Midpoint([a, b, c, d])
                }
                TransverseTransfer::OrientedQuadratic => {
                    // Half a step forward along the normal, backward along the component.
                    let back = grid.neighbor(tail, face.axis(), false).unwrap();
                    let (a, b, c) = quadratic_taps(0, back, tail, head);
                    let taps = [a, b, c].map(|(cell, outer)| {
                        let plus = grid.neighbor(cell, axis, true).unwrap();
                        let minus = grid.neighbor(cell, axis, false).unwrap();
                        let (i, j, k) = quadratic_taps(base, plus, cell, minus);
                        [i, j, k].map(|(slot, inner)| (slot, outer * inner))
                    });
                    Row::Quadratic(taps)
                }
            }
        })
    })
}

/// Collocate native face velocities in Grid3 face order.
pub(crate) fn reconstruct(
    grid: &Grid3,
    transfer: TransverseTransfer,
    native: &[f64],
) -> Result<Vec<[f64; 3]>, Error> {
    debug_assert_eq!(native.len(), grid.face_count());
    let mut velocity = filled(grid.face_count(), [0.0; 3])?;
    for &value in native {
        finite(value, ArithmeticStage::VelocityTransfer)?;
    }
    let one = BigUint::from(1_u8);
    for (face_velocity, rows) in velocity.iter_mut().zip(face_rows(grid, transfer)) {
        for (component, row) in face_velocity.iter_mut().zip(rows) {
            *component = match row {
                Row::Normal(slot) => native[slot],
                row => {
                    let sum = row.numerator(transfer, |i| Ok(units(native[i])))?;
                    finite(
                        nearest(sum, &one, -1074 - transfer.shift() as i64),
                        ArithmeticStage::VelocityTransfer,
                    )?
                }
            };
        }
    }
    Ok(velocity)
}

/// Apply the transpose to the stored integrated face forces and divide by the
/// exact product of the admitted density and volume, rounding each acceleration once.
pub(crate) fn scatter_acceleration(
    grid: &Grid3,
    transfer: TransverseTransfer,
    face_mass: &FaceMass,
    load_at: impl Fn(usize) -> [f64; 3],
) -> Result<Vec<f64>, Error> {
    let mut acceleration = filled(grid.face_count(), 0.0)?;
    for (index, (slot, rows)) in acceleration
        .iter_mut()
        .zip(face_rows(grid, transfer))
        .enumerate()
    {
        let component = index / grid.cells();
        let load = |i| finite(load_at(i)[component], ArithmeticStage::ForceTransfer).map(units);
        // Exchanging normal and component negates both offsets and
        // transposes the tensor weights. The same rows enumerate Rᵀ.
        let mut numerator = BigInt::default();
        for row in rows {
            numerator += row.numerator(transfer, load)?;
        }
        *slot = finite(
            face_mass.acceleration(numerator, transfer),
            ArithmeticStage::ForceTransfer,
        )?;
    }
    Ok(acceleration)
}

#[cfg(test)]
mod tests {
    use navier::cartesian::GridLimits;

    use super::*;
    use TransverseTransfer::{Midpoint, OrientedQuadratic};

    // With unit face mass, the acceleration is the transpose force.
    fn scatter(grid: &Grid3, loads: impl Iterator<Item = [f64; 3]>) -> Result<Vec<f64>, Error> {
        let loads: Vec<_> = loads.collect();
        scatter_acceleration(grid, Midpoint, &FaceMass::new(1.0, 1.0).unwrap(), |i| {
            loads[i]
        })
    }

    fn grid() -> Grid3 {
        Grid3::new(
            [3, 4, 5],
            [3.0, 8.0, 20.0],
            GridLimits {
                cells: 60,
                faces: 180,
            },
        )
        .unwrap()
    }

    #[test]
    fn periodic_seams_preserve_normal_and_use_four_tangential_quarters() {
        let grid = grid();
        // Each face crosses its normal seam and has tangential coordinates zero.
        let cases: [(usize, [&[usize]; 3]); 3] = [
            (2, [&[2], &[62, 71, 60, 69], &[122, 170, 120, 168]]),
            (69, [&[9, 11, 0, 2], &[69], &[129, 177, 120, 168]]),
            (168, [&[48, 50, 0, 2], &[108, 117, 60, 69], &[168]]),
        ];
        let native: Vec<_> = (0..grid.face_count()).map(|slot| slot as f64).collect();
        let velocity = reconstruct(&grid, Midpoint, &native).unwrap();
        let load = [4.0, -8.0, 12.0];

        for (face, slots) in cases {
            let expected_velocity = slots
                .map(|row| row.iter().map(|&slot| native[slot]).sum::<f64>() / row.len() as f64);
            assert_eq!(velocity[face], expected_velocity);

            let loads = (0..grid.face_count()).map(|i| if i == face { load } else { [0.0; 3] });
            let force = scatter(&grid, loads).unwrap();
            let mut expected_force = vec![0.0; grid.face_count()];
            for (row, component) in slots.into_iter().zip(load) {
                for &slot in row {
                    expected_force[slot] = component / row.len() as f64;
                }
            }
            assert_eq!(force, expected_force);
        }
    }

    #[test]
    fn dyadic_velocity_and_load_give_equal_work() {
        let grid = grid();
        let indices = 0..grid.face_count();
        let native: Vec<_> = indices
            .clone()
            .map(|i| (i % 17) as f64 * 0.5 - 4.0)
            .collect();
        let loads: Vec<_> = indices
            .map(|i| {
                [
                    (i % 13) as f64 * 0.25 - 1.0,
                    (i % 11) as f64 * 0.5 - 2.0,
                    1.5 - (i % 7) as f64 * 0.125,
                ]
            })
            .collect();

        for transfer in [Midpoint, OrientedQuadratic] {
            let velocity = reconstruct(&grid, transfer, &native).unwrap();
            let mass = FaceMass::new(1.0, 1.0).unwrap();
            let force = scatter_acceleration(&grid, transfer, &mass, |i| loads[i]).unwrap();
            let electromagnetic_work: f64 = velocity
                .into_iter()
                .zip(&loads)
                .flat_map(|(velocity, load)| velocity.into_iter().zip(load).map(|(u, f)| u * f))
                .sum();
            let native_work: f64 = native.iter().zip(force).map(|(u, f)| u * f).sum();
            assert_eq!(electromagnetic_work, native_work);
        }
    }

    #[test]
    fn quadratic_seam_impulses_fix_orientation_in_both_directions() {
        let grid = grid();
        // x-face 2 is at (2.5, 0, 0) in cell coordinates. The y slots
        // straddle both seams, with columns ordered y = 1, 0, -1.
        let slots = [[64, 61, 70], [65, 62, 71], [63, 60, 69]];
        let weights = [[1, -6, -3], [-6, 36, 18], [-3, 18, 9]];
        let rule = OrientedQuadratic;
        let mass = FaceMass::new(1.0, 1.0).unwrap();
        let force = scatter_acceleration(&grid, rule, &mass, |i| {
            if i == 2 { [0.0, 64.0, 0.0] } else { [0.0; 3] }
        })
        .unwrap();
        let mut expected = vec![0.0; grid.face_count()];
        for (row, coefficients) in slots.into_iter().zip(weights) {
            for (slot, coefficient) in row.into_iter().zip(coefficients) {
                let mut impulse = vec![0.0; grid.face_count()];
                impulse[slot] = 64.0;
                expected[slot] = f64::from(coefficient);
                assert_eq!(
                    reconstruct(&grid, rule, &impulse).unwrap()[2][1],
                    expected[slot]
                );
            }
        }
        assert_eq!(force, expected);
    }

    #[test]
    fn quadratic_preserves_constants_and_refuses_overflow_from_signed_weights() {
        let grid = grid();
        let mut native = vec![f64::MAX; grid.face_count()];
        let velocity = reconstruct(&grid, OrientedQuadratic, &native).unwrap();
        assert!(velocity.iter().all(|&face| face == [f64::MAX; 3]));
        // At x-face 0 this y-component tap has weight -6/64.
        native[grid.cells() + 2] = -f64::MAX;
        assert!(matches!(
            reconstruct(&grid, OrientedQuadratic, &native),
            Err(Error::Arithmetic(ArithmeticStage::VelocityTransfer))
        ));
    }

    #[test]
    fn finite_transfer_checks_include_accumulation() {
        let grid = grid();
        let mut native = vec![f64::MAX; grid.face_count()];
        let velocity = reconstruct(&grid, Midpoint, &native).unwrap();
        assert!(velocity.iter().all(|&face| face == [f64::MAX; 3]));

        native[0] = f64::NAN;
        assert!(matches!(
            reconstruct(&grid, Midpoint, &native),
            Err(Error::Arithmetic(ArithmeticStage::VelocityTransfer))
        ));

        let loads = std::iter::repeat_n([f64::MAX, 0.0, 0.0], grid.face_count());
        assert!(matches!(
            scatter(&grid, loads),
            Err(Error::Arithmetic(ArithmeticStage::ForceTransfer))
        ));
    }
    #[test]
    fn gather_rounds_the_complete_four_point_average() {
        let grid = grid();
        let q = f64::from_bits(1);
        for (input, expected) in [
            ([q; 4], q),
            ([2.0 * q, 0.0, 0.0, 0.0], 0.0),
            ([-2.0 * q, 0.0, 0.0, 0.0], -0.0),
            ([6.0 * q, 0.0, 0.0, 0.0], 2.0 * q),
            ([1.0, 1.0, 1.0_f64.next_up(), 1.0_f64.next_up()], 1.0),
            ([f64::MAX, 1.0, -f64::MAX, 1.0], 0.5),
        ] {
            let mut native = vec![0.0; grid.face_count()];
            for (slot, u) in [62, 71, 60, 69].into_iter().zip(input) {
                native[slot] = u;
            }
            assert_eq!(
                reconstruct(&grid, Midpoint, &native).unwrap()[2][1].to_bits(),
                expected.to_bits()
            );
        }
    }

    #[test]
    fn transpose_row_divides_before_underflow_or_overflow_of_force() {
        let grid = grid();
        let q = f64::from_bits(1);
        let mut loads = vec![[0.0; 3]; grid.face_count()];
        loads[62][0] = q;
        let acceleration = scatter_acceleration(
            &grid,
            Midpoint,
            &FaceMass::new(3.0 * q, 1.0).unwrap(),
            |i| loads[i],
        )
        .unwrap();
        assert_eq!(acceleration[2], 1.0 / 12.0);

        // The x normal and four quarter loads total exactly twice MAX.
        // The acceleration at mass four is finite.
        for slot in [2, 62, 71, 60, 69] {
            loads[slot][0] = f64::MAX;
        }
        let acceleration =
            scatter_acceleration(&grid, Midpoint, &FaceMass::new(4.0, 1.0).unwrap(), |i| {
                loads[i]
            })
            .unwrap();
        assert_eq!(acceleration[2], f64::MAX / 2.0);
    }
    #[test]
    fn exact_denominator_preserves_the_positive_finite_mass_admission_domain() {
        let q = f64::from_bits(1);
        assert!(matches!(FaceMass::new(q, 0.5), Err(Error::Mass)));
        assert!(FaceMass::new(q, 0.5_f64.next_up()).is_ok());
        assert!(FaceMass::new(f64::MAX, 1.0).is_ok());
        assert!(matches!(
            FaceMass::new(f64::MAX, 1.0_f64.next_up()),
            Err(Error::Mass)
        ));
    }
}

use navier::cartesian::Grid3;

use crate::{
    ArithmeticStage, Error,
    binary64::{WeightedSum, split},
    error::finite,
    filled,
    kernels::transfer::{quadratic_taps, transverse_slots},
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

    /// Weight of the untransferred normal component over the common denominator.
    fn normal_weight(self) -> i32 {
        1 << self.shift()
    }
}

/// Exact density × stored cell volume, as `odd * 2^(exponent - 2148)` kg.
#[derive(Debug)]
pub(crate) struct FaceMass {
    /// Product of the odd significands of two finite positive binary64 words (`< 2^106`).
    odd: u128,
    exponent: i64,
}

impl FaceMass {
    pub(crate) fn new(density: f64, volume: f64) -> Result<Self, Error> {
        // Preserve the model's admitted binary64 mass range. The work and
        // acceleration use the exact product of the two admitted input words.
        let rounded = density * volume;
        if !(density.is_finite() && density > 0.0 && rounded.is_finite() && rounded > 0.0) {
            return Err(Error::Mass);
        }
        let (dm, de) = split(density);
        let (vm, ve) = split(volume);
        let dm = dm.unsigned_abs();
        let vm = vm.unsigned_abs();
        let dtz = dm.trailing_zeros();
        let vtz = vm.trailing_zeros();
        let odd = u128::from(dm >> dtz) * u128::from(vm >> vtz);
        let exponent = i64::from(de) + i64::from(ve) + i64::from(dtz) + i64::from(vtz);
        Ok(Self { odd, exponent })
    }

    fn acceleration(&self, force: &TransferSum, transfer: TransverseTransfer) -> f64 {
        // Force units are 2^(-1074-shift) N.
        force.divide_u128(self.odd, 1074 - transfer.shift() as i64 - self.exponent)
    }
}

/// Holds one transposed row: a normal term and two transverse tensors.
type TransferSum = WeightedSum<19>;

enum Row {
    Normal(usize),
    Midpoint([usize; 4]),
    Quadratic([[(usize, i32); 3]; 3]),
}

impl Row {
    /// Add the row to `sum` over the common denominator `2^shift`.
    fn add_to(
        self,
        sum: &mut TransferSum,
        transfer: TransverseTransfer,
        load: impl Fn(usize) -> Result<f64, Error>,
    ) -> Result<(), Error> {
        match self {
            Self::Normal(i) => sum.add(load(i)?, transfer.normal_weight()),
            Self::Midpoint(slots) => {
                for i in slots {
                    sum.add(load(i)?, 1);
                }
            }
            Self::Quadratic(taps) => {
                for (i, weight) in taps.into_iter().flatten() {
                    sum.add(load(i)?, weight);
                }
            }
        }
        Ok(())
    }
}

/// Visit every face in `Grid3::faces()` order (`axis` block 0..3, `z`, `y`, `x`)
/// without per-neighbor integer division or nested `FlatMap` state machines.
fn for_each_face_row(
    grid: &Grid3,
    transfer: TransverseTransfer,
    mut visit: impl FnMut(usize, [Row; 3]) -> Result<(), Error>,
) -> Result<(), Error> {
    let [nx, ny, nz] = grid.shape();
    let cells = grid.cells();
    let xy = nx * ny;
    for normal in 0..3usize {
        let mut head_d = [1, 1, 1];
        head_d[normal] = 2;
        let mut back_d = [1, 1, 1];
        back_d[normal] = 0;
        let block = normal * cells;
        for z in 0..nz {
            let zm = if z == 0 { nz - 1 } else { z - 1 } * xy;
            let z0 = z * xy;
            let zp = if z + 1 == nz { 0 } else { z + 1 } * xy;
            let zs = [zm, z0, zp];
            for y in 0..ny {
                let ym = if y == 0 { ny - 1 } else { y - 1 } * nx;
                let y0 = y * nx;
                let yp = if y + 1 == ny { 0 } else { y + 1 } * nx;
                let ys = [ym, y0, yp];
                let yz0 = y0 + z0;
                for x in 0..nx {
                    let xm = if x == 0 { nx - 1 } else { x - 1 };
                    let xp = if x + 1 == nx { 0 } else { x + 1 };
                    let xs = [xm, x, xp];
                    let cell_at = |d: [usize; 3]| xs[d[0]] + ys[d[1]] + zs[d[2]];
                    let tail = x + yz0;
                    let index = block + tail;
                    let head = cell_at(head_d);
                    let back = cell_at(back_d);
                    let rows = std::array::from_fn(|component| {
                        if component == normal {
                            return Row::Normal(index);
                        }
                        let base = component * cells;
                        match transfer {
                            TransverseTransfer::Midpoint => {
                                let mut tb_d = [1, 1, 1];
                                tb_d[component] = 0;
                                let mut hb_d = head_d;
                                hb_d[component] = 0;
                                let (a, b, c, d) = transverse_slots(
                                    base,
                                    tail,
                                    cell_at(tb_d),
                                    head,
                                    cell_at(hb_d),
                                );
                                Row::Midpoint([a, b, c, d])
                            }
                            TransverseTransfer::OrientedQuadratic => {
                                // Half a step forward along the normal, backward along the component.
                                let (a, b, c) = quadratic_taps(0, back, tail, head);
                                let taps =
                                    [(a, 0usize), (b, 1), (c, 2)].map(|((cell, outer), n_off)| {
                                        let mut p_d = [1, 1, 1];
                                        p_d[normal] = n_off;
                                        p_d[component] = 2;
                                        let mut m_d = [1, 1, 1];
                                        m_d[normal] = n_off;
                                        m_d[component] = 0;
                                        let (i, j, k) =
                                            quadratic_taps(base, cell_at(p_d), cell, cell_at(m_d));
                                        [i, j, k].map(|(slot, inner)| (slot, outer * inner))
                                    });
                                Row::Quadratic(taps)
                            }
                        }
                    });
                    visit(index, rows)?;
                }
            }
        }
    }
    Ok(())
}

/// Visit every weight of the collocation as `(face, component, slot, weight)`.
#[cfg(any(test, feature = "rlvr"))]
pub(crate) fn visit_weights(
    grid: &Grid3,
    transfer: TransverseTransfer,
    mut visit: impl FnMut(usize, usize, usize, f64),
) {
    let unit = 1.0 / f64::from(1_u8 << transfer.shift());
    let _ = for_each_face_row(grid, transfer, |face, rows| {
        for (component, row) in rows.into_iter().enumerate() {
            match row {
                Row::Normal(slot) => visit(face, component, slot, 1.0),
                Row::Midpoint(slots) => {
                    for slot in slots {
                        visit(face, component, slot, unit);
                    }
                }
                Row::Quadratic(taps) => {
                    for (slot, weight) in taps.into_iter().flatten() {
                        visit(face, component, slot, f64::from(weight) * unit);
                    }
                }
            }
        }
        Ok(())
    });
}

/// Collocate native face velocities in Grid3 face order into a caller-supplied scratch buffer.
pub(crate) fn reconstruct_into(
    grid: &Grid3,
    transfer: TransverseTransfer,
    native: &[f64],
    velocity: &mut [[f64; 3]],
) -> Result<(), Error> {
    debug_assert_eq!(native.len(), grid.face_count());
    debug_assert_eq!(velocity.len(), grid.face_count());
    for &value in native {
        finite(value, ArithmeticStage::VelocityTransfer)?;
    }
    for_each_face_row(grid, transfer, |index, rows| {
        let face_velocity = &mut velocity[index];
        for (component, row) in face_velocity.iter_mut().zip(rows) {
            *component = match row {
                Row::Normal(slot) => native[slot],
                row => {
                    let mut sum = TransferSum::new();
                    row.add_to(&mut sum, transfer, |i| Ok(native[i]))?;
                    finite(
                        sum.round(-1074 - transfer.shift() as i64),
                        ArithmeticStage::VelocityTransfer,
                    )?
                }
            };
        }
        Ok(())
    })
}

/// Collocate native face velocities in Grid3 face order.
pub(crate) fn reconstruct(
    grid: &Grid3,
    transfer: TransverseTransfer,
    native: &[f64],
) -> Result<Vec<[f64; 3]>, Error> {
    let mut velocity = filled(grid.face_count(), [0.0; 3])?;
    reconstruct_into(grid, transfer, native, &mut velocity)?;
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
    let cells = grid.cells();
    for_each_face_row(grid, transfer, |index, rows| {
        let component = index / cells;
        let load = |i| finite(load_at(i)[component], ArithmeticStage::ForceTransfer);
        // Exchanging normal and component negates both offsets and
        // transposes the tensor weights. The same rows enumerate Rᵀ.
        let mut force = TransferSum::new();
        for row in rows {
            row.add_to(&mut force, transfer, load)?;
        }
        acceleration[index] = finite(
            face_mass.acceleration(&force, transfer),
            ArithmeticStage::ForceTransfer,
        )?;
        Ok(())
    })?;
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
    fn face_mass_decomposition_matches_exact_bigint_product() {
        use crate::binary64::units;
        use num_bigint::BigUint;

        let values = [
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            1e-150,
            0.1,
            1.0,
            1.5,
            std::f64::consts::PI,
            1e150,
            f64::MAX,
        ];
        for &density in &values {
            for &volume in &values {
                let res = FaceMass::new(density, volume);
                let rounded = density * volume;
                if rounded.is_finite() && rounded > 0.0 {
                    let mass = res.expect("admitted positive finite mass");
                    let exact = (units(density) * units(volume)).into_parts().1;
                    let tz = exact.trailing_zeros().unwrap();
                    assert_eq!(BigUint::from(mass.odd), exact >> tz);
                    assert_eq!(mass.exponent, tz as i64);
                } else {
                    assert!(matches!(res, Err(Error::Mass)));
                }
            }
        }
    }

    #[test]
    fn fast_face_rows_match_grid_neighbor_reference_on_non_cubic_grids() {
        use navier::cartesian::Axis3;

        for shape in [[3, 3, 3], [3, 4, 5], [5, 3, 4], [4, 5, 3]] {
            let cells = shape[0] * shape[1] * shape[2];
            let faces = 3 * cells;
            let grid = Grid3::new(
                shape,
                [shape[0] as f64, shape[1] as f64, shape[2] as f64],
                GridLimits { cells, faces },
            )
            .unwrap();
            for transfer in [Midpoint, OrientedQuadratic] {
                let mut got = Vec::new();
                visit_weights(&grid, transfer, |f, c, s, w| got.push((f, c, s, w)));
                let mut expected = Vec::new();
                let unit = 1.0 / f64::from(1_u8 << transfer.shift());
                for (index, face) in grid.faces().enumerate() {
                    let normal = face.axis().index();
                    let tail = face.tail();
                    let head = face.head();
                    for component in 0..3 {
                        if component == normal {
                            expected.push((index, component, index, 1.0));
                            continue;
                        }
                        let axis = [Axis3::X, Axis3::Y, Axis3::Z][component];
                        let base = component * cells;
                        match transfer {
                            Midpoint => {
                                let tb = grid.neighbor(tail, axis, false).unwrap();
                                let hb = grid.neighbor(head, axis, false).unwrap();
                                let (a, b, c, d) = transverse_slots(base, tail, tb, head, hb);
                                for slot in [a, b, c, d] {
                                    expected.push((index, component, slot, unit));
                                }
                            }
                            OrientedQuadratic => {
                                let back = grid.neighbor(tail, face.axis(), false).unwrap();
                                let (a, b, c) = quadratic_taps(0, back, tail, head);
                                for (cell, outer) in [a, b, c] {
                                    let plus = grid.neighbor(cell, axis, true).unwrap();
                                    let minus = grid.neighbor(cell, axis, false).unwrap();
                                    let (i, j, k) = quadratic_taps(base, plus, cell, minus);
                                    for (slot, inner) in [i, j, k] {
                                        expected.push((
                                            index,
                                            component,
                                            slot,
                                            f64::from(outer * inner) * unit,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                }
                assert_eq!(got, expected, "shape={shape:?} transfer={transfer:?}");
            }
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

use std::array::from_fn;

use crate::ellipsoid_curl::Rational;

use super::{Matrix, PlanarPecSquareBankError, kernel::identity_entry, product, q, transpose};

use PlanarPecSquareBankError::{Arithmetic, Reference as InvalidReference};

// Vertices are the row-major grid points (i/2, j/2). Electric edges are the
// increasing-endpoint edges left by PEC, and the triangles are counterclockwise.
pub(super) const ELECTRIC_EDGES: [[usize; 2]; 8] = [
    [0, 4],
    [1, 4],
    [1, 5],
    [3, 4],
    [3, 7],
    [4, 5],
    [4, 7],
    [4, 8],
];
pub(super) const TRIANGLES: [[usize; 3]; 8] = [
    [0, 1, 4],
    [0, 4, 3],
    [1, 2, 5],
    [1, 5, 4],
    [3, 4, 7],
    [3, 7, 6],
    [4, 5, 8],
    [4, 8, 7],
];

const RETAINED: [usize; 14] = [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15];

pub(super) struct Reference {
    pub(super) chart: Matrix<16, 14>,
    pub(super) mass: Matrix<14, 14>,
    pub(super) inverse_mass: Matrix<14, 14>,
    pub(super) generator: Matrix<14, 14>,
    pub(super) output: Matrix<3, 14>,
}

// Exact affine Whitney moments give the diagonal/leg entries and couple the
// two pairs of interior legs sharing a triangle. The inverse has the same support.
fn electric_block(diagonal: Rational, leg: Rational, coupling: Rational) -> Matrix<8, 8> {
    from_fn(|i| {
        from_fn(|j| {
            if i == j {
                let [a, b] = ELECTRIC_EDGES[i];
                if b == a + 4 { diagonal } else { leg }
            } else if matches!((i, j), (1, 5) | (5, 1) | (3, 6) | (6, 3)) {
                coupling
            } else {
                Rational::ZERO
            }
        })
    })
}

impl Reference {
    pub(super) fn verify() -> Result<Self, PlanarPecSquareBankError> {
        let zero = Rational::ZERO;
        let one = Rational::ONE;
        let electric_mass = electric_block(q(1, 3), q(2, 3), q(-1, 6));
        let electric_inverse = electric_block(q(3, 1), q(8, 5), q(2, 5));
        let electric_identity = product(&electric_mass, &electric_inverse).ok_or(Arithmetic)?;
        let mut magnetic_mass = [[zero; 8]; 8];
        for (i, row) in magnetic_mass.iter_mut().enumerate() {
            row[i] = q(8, 1); // Unit oriented flux on a triangle of area 1/8.
        }
        let mut curl = [[zero; 8]; 8];
        let mut negative_curl = [[zero; 8]; 8];
        for (i, &[a, b, c]) in TRIANGLES.iter().enumerate() {
            let boundary = [[a, b], [b, c], [c, a]];
            for (j, &[start, end]) in ELECTRIC_EDGES.iter().enumerate() {
                let sign = i64::from(boundary.contains(&[start, end]))
                    - i64::from(boundary.contains(&[end, start]));
                curl[i][j] = q(sign, 1);
                negative_curl[i][j] = q(-sign, 1);
            }
        }
        let adjoint = product(&electric_inverse, &transpose(&curl)).ok_or(Arithmetic)?;
        let adjoint = product(&adjoint, &magnetic_mass).ok_or(Arithmetic)?;
        let mut original_mass = [[zero; 16]; 16];
        let mut original_generator = [[zero; 16]; 16];
        for i in 0..8 {
            for j in 0..8 {
                if !identity_entry(electric_identity[i][j], i == j) {
                    return Err(InvalidReference);
                }
                original_mass[i][j] = electric_mass[i][j];
                original_mass[8 + i][8 + j] = magnetic_mass[i][j];
                original_generator[i][8 + j] = adjoint[i][j];
                original_generator[8 + i][j] = negative_curl[i][j];
            }
        }

        // The Gauss row is the mass pairing with the gradient of the centre
        // vertex hat. The other constraint is the total signed magnetic flux.
        let gradient_words: [i64; 8] =
            ELECTRIC_EDGES.map(|[a, b]| i64::from(b == 4) - i64::from(a == 4));
        let gradient = [gradient_words.map(|entry| q(entry, 1))];
        let [gauss] = product(&gradient, &electric_mass).ok_or(Arithmetic)?;
        if !gauss[0].same(q(1, 3)) {
            return Err(InvalidReference);
        }
        let mut constraints = [[zero; 16]; 2];
        constraints[0][..8].copy_from_slice(&gauss);
        constraints[1][8..].fill(one);
        let mut chart = [[zero; 14]; 16];
        for (column, row) in RETAINED.into_iter().enumerate() {
            chart[row][column] = one;
            chart[0][column] = q(-3, 1).mul(constraints[0][row]).ok_or(Arithmetic)?;
            chart[8][column] = if row > 8 { q(-1, 1) } else { zero };
        }
        let constraint_defect = product(&constraints, &chart).ok_or(Arithmetic)?;
        if constraint_defect
            .iter()
            .flatten()
            .any(|entry| !entry.same(zero))
        {
            return Err(InvalidReference);
        }

        let weighted_chart = product(&original_mass, &chart).ok_or(Arithmetic)?;
        let mass = product(&transpose(&chart), &weighted_chart).ok_or(Arithmetic)?;
        // On retained electric coordinates the inverse is the principal block
        // of Me⁻¹ minus d dᵀ/(dᵀ Me d), with dᵀ Me d = 4. On retained magnetic
        // coordinates it is I/8 minus the all-ones matrix divided by 64.
        let mut inverse_mass = [[zero; 14]; 14];
        for i in 0..7 {
            for j in 0..7 {
                let correction = q(gradient_words[i + 1] * gradient_words[j + 1], 4);
                inverse_mass[i][j] = electric_inverse[i + 1][j + 1]
                    .sub(correction)
                    .ok_or(Arithmetic)?;
                inverse_mass[7 + i][7 + j] = q(if i == j { 7 } else { -1 }, 64);
            }
        }
        let identity = product(&mass, &inverse_mass).ok_or(Arithmetic)?;
        let evolved_chart = product(&original_generator, &chart).ok_or(Arithmetic)?;
        let generator = RETAINED.map(|row| evolved_chart[row]);
        let chart_image = product(&chart, &generator).ok_or(Arithmetic)?;
        let energy_forward = product(&mass, &generator).ok_or(Arithmetic)?;
        let energy_adjoint = product(&transpose(&generator), &mass).ok_or(Arithmetic)?;
        for i in 0..14 {
            for j in 0..14 {
                let skew_defect = energy_adjoint[i][j]
                    .add(energy_forward[i][j])
                    .ok_or(Arithmetic)?;
                if !identity_entry(identity[i][j], i == j) || !skew_defect.same(zero) {
                    return Err(InvalidReference);
                }
            }
        }
        for (evolved, lifted) in evolved_chart
            .iter()
            .flatten()
            .zip(chart_image.iter().flatten())
        {
            if !evolved.same(*lifted) {
                return Err(InvalidReference);
            }
        }

        // P_e = M_{e,coarse}^{-1} I_e^T M_e. Integrating the coarse Whitney
        // diagonal on the listed fine edges gives 1/2 at the two end segments
        // and 1/4 on each other free edge. The coarse mass is 1/3.
        let weighted_injection = [from_fn(|i| q(3, if i == 0 || i == 7 { 2 } else { 4 }))];
        let [electric_output] = product(&weighted_injection, &electric_mass).ok_or(Arithmetic)?;
        let mut projection = [[zero; 16]; 3];
        projection[0][..8].copy_from_slice(&electric_output);
        for i in 0..8 {
            // Counterclockwise fluxes add over the lower-right, then upper-left parent.
            let row = if matches!(i, 1 | 4 | 5 | 7) { 2 } else { 1 };
            projection[row][8 + i] = one;
        }
        let output = product(&projection, &chart).ok_or(Arithmetic)?;
        Ok(Self {
            chart,
            mass,
            inverse_mass,
            generator,
            output,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{Rational, Reference, q};

    #[test]
    fn geometry_binds_the_chart_mass_and_signed_drift() {
        // Exact blocks of the independently assembled physical Lean fixture.
        let electric_mass_twelfths = [
            [33, 0, 25, 0, -27, -25, -10],
            [0, 4, 0, 0, 0, 0, 0],
            [25, 0, 33, 0, -25, -27, -10],
            [0, 0, 0, 4, 0, 0, 0],
            [-27, 0, -25, 0, 33, 25, 10],
            [-25, 0, -27, 0, 25, 33, 10],
            [-10, 0, -10, 0, 10, 10, 8],
        ];
        let electric_drift_fifths = [
            [-64, -64, -144, -64, -64, -48, -64],
            [0, -120, 120, 0, 0, 0, 0],
            [-64, 0, 0, 80, 0, 0, -16],
            [0, 0, 0, -120, 120, 0, 0],
            [-16, -16, -96, -16, -16, 48, -16],
            [-16, 0, 0, 80, 0, 0, -64],
            [0, 0, 0, 0, 0, -120, 120],
        ];
        let magnetic_drift_halves = [
            [5, 0, 7, 0, -5, -5, -2],
            [0, 2, 0, 0, 0, 0, 0],
            [2, -2, 0, 0, 2, 0, 0],
            [0, 0, -2, 2, 0, -2, 0],
            [0, 0, 0, -2, 0, 0, 0],
            [0, 0, 0, 0, -2, 0, 2],
            [0, 0, 0, 0, 0, 2, -2],
        ];
        let reference = Reference::verify().unwrap();
        for (i, (mass, drift)) in reference.mass.iter().zip(&reference.generator).enumerate() {
            for (j, (&mass, &drift)) in mass.iter().zip(drift).enumerate() {
                let (expected_mass, expected_drift) = match (i < 7, j < 7) {
                    (true, true) => (q(electric_mass_twelfths[i][j], 12), Rational::ZERO),
                    (true, false) => (Rational::ZERO, q(electric_drift_fifths[i][j - 7], 5)),
                    (false, true) => (Rational::ZERO, q(magnetic_drift_halves[i - 7][j], 2)),
                    (false, false) => (q(if i == j { 16 } else { 8 }, 1), Rational::ZERO),
                };
                assert!(mass.same(expected_mass), "original mass at ({i}, {j})");
                assert!(drift.same(expected_drift), "signed drift at ({i}, {j})");
            }
        }
    }
}

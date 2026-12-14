//! Cartesian curl readout on the reference mid-depth plane.

use super::{Matrix, assembly::Slab};
use crate::moving_graph_kinematics::spectrum::Wave;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::array::from_fn;

/// Place each selected wave's three Cartesian components and both phases
/// in the caller's wave order. Columns outside that selection stay zero.
pub(super) fn curl_rows(slab: &Slab, waves: &[Wave]) -> Matrix<Q> {
    let row_waves: Vec<_> = slab.row_waves().collect();
    let mut matrix = vec![vec![Q::ZERO; row_waves.len()]; 6 * waves.len()];
    for (column, &wave) in row_waves.iter().enumerate() {
        let Some(pair) = waves.iter().position(|&selected| selected == wave) else {
            continue;
        };
        let k = wave.map(|index| slab.wavenumber() * BigInt::from(index));
        let curl = curl_at_mid_depth(&slab.profile(column), slab.depth(), &k);
        for (target, entry) in matrix[6 * pair..6 * (pair + 1)]
            .iter_mut()
            .zip(curl.into_iter().flatten())
        {
            target[column] = entry;
        }
    }
    matrix
}

fn curl_at_mid_depth(profile: &[[Vec<Q>; 2]; 3], depth: &Q, k: &[Q; 2]) -> [[Q; 2]; 3] {
    let half = Q::new(1.into(), 2.into());
    let derivative = |axis: usize, component: usize, phase: usize| {
        if axis == 2 {
            profile[component][phase]
                .iter()
                .enumerate()
                .skip(1)
                .rev()
                .fold(Q::ZERO, |value, (power, coefficient)| {
                    value * &half + coefficient * BigInt::from(power)
                })
                / depth
        } else {
            let other_phase = &profile[component][1 - phase];
            let value = other_phase
                .iter()
                .rev()
                .fold(Q::ZERO, |value, coefficient| value * &half + coefficient);
            let rotated = if phase == 0 { value } else { -value };
            &k[axis] * rotated
        }
    };
    [(1, 2), (2, 0), (0, 1)]
        .map(|(i, j)| from_fn(|phase| derivative(i, j, phase) - derivative(j, i, phase)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mid_depth_curl_uses_all_cartesian_components_and_both_phases() {
        // u=(0, 0, r cos kx), so curl_y=kx r sin kx. Then add transverse
        // u_y=r² sin kx, which contributes curl_x and curl_z.
        let profile = [
            [vec![], vec![]],
            [vec![], vec![Q::ZERO, Q::ZERO, Q::ONE]],
            [vec![Q::ZERO, Q::ONE], vec![]],
        ];
        fn ratio(n: i64, d: i64) -> Q {
            Q::new(n.into(), d.into())
        }
        assert_eq!(
            curl_at_mid_depth(&profile, &ratio(2, 1), &[ratio(3, 1), Q::ZERO]),
            [
                [Q::ZERO, ratio(-1, 2)],
                [Q::ZERO, ratio(3, 2)],
                [ratio(3, 4), Q::ZERO],
            ]
        );
    }
}

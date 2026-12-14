//! Keep a bounded number of exact graph powers and enclose the omitted terms.

use super::super::{column_primitives, invalid};
use crate::moving_graph_kinematics::spectrum::Spectrum;
use num_rational::BigRational as Q;
use std::io;

pub(in super::super) const ORDER: usize = 8;

pub(in super::super) struct Primitives {
    pub(in super::super) centers: Vec<Spectrum>,
    tails: Vec<Q>,
}

impl Primitives {
    pub(in super::super) fn new(relative_height: &Spectrum, max_degree: usize) -> io::Result<Self> {
        let bound = relative_height.sup_upper();
        if bound >= Q::new(1.into(), 2.into()) || max_degree > 15 {
            return Err(invalid(
                "wet successor requires bounded powers and a wet mid-depth plane",
            ));
        }
        let powers = column_primitives(max_degree)?;
        let mut exact = vec![Spectrum::one()];
        for order in 1..=ORDER.min(max_degree + 1) {
            exact.push(exact[order - 1].product(relative_height));
        }
        let mut centers = Vec::with_capacity(powers.len());
        let mut tails = Vec::with_capacity(powers.len());
        for power in powers {
            // Integrate r^(power-1) from 0 to 1+h. Its expansion has
            // coefficient C(power,j)/power at h^j. Bound the omitted
            // terms with |h| <= bound, including negative displacements.
            let mut coefficient = 1_u64;
            let mut center = Spectrum::default();
            let mut tail = Q::ZERO;
            for j in 0..=power {
                let weight = Q::new(coefficient.into(), power.into());
                if let Some(term) = exact.get(j as usize) {
                    center.add(term.clone().scaled(&weight));
                } else {
                    tail += weight * bound.pow(j as i32);
                }
                coefficient = coefficient * u64::from(power - j) / u64::from(j + 1);
            }
            centers.push(center);
            tails.push(tail);
        }
        Ok(Self { centers, tails })
    }

    pub(in super::super) fn tail_through(&self, degree: usize) -> &Q {
        // The nonconstant coefficient C(power-1,j-1)/j grows with power.
        &self.tails[degree]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::moving_graph_kinematics::graph_depth_powers;

    #[test]
    fn bounded_expansion_encloses_the_exact_column_power() {
        let height = Spectrum::from_wave_phases(
            &[[1, 0], [0, 2]],
            &[
                [Q::new(1.into(), 13.into()), Q::new((-1).into(), 47.into())],
                [Q::ZERO, Q::new(1.into(), 64.into())],
            ],
        );
        let bounded = Primitives::new(&height, 9).unwrap();
        for (degree, exact) in graph_depth_powers(&height, 10)
            .into_iter()
            .skip(1)
            .enumerate()
        {
            let exact = exact.scaled(&Q::new(1.into(), (degree + 1).into()));
            let difference = exact.subtract(bounded.centers[degree].clone());
            assert!(difference.sup_upper() <= *bounded.tail_through(degree));
            assert_eq!(difference.first_wave().is_none(), degree < ORDER);
        }
    }
}

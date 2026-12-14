//! Exact dyadic coordinate maps and the outward dense Newton replay.

use super::{
    super::super::{
        I, Problem, Rows,
        advance::{Lu, cholesky},
        invalid,
        sweep::rounding::Rounded as R,
    },
    add_up, l2_up, mul_up, nonnegative_bound, sqrt_q,
};
use crate::reciprocal_graph::decision::{RADAU_WEIGHT_DENOMINATOR, RADAU_WEIGHT_NUMERATORS};
use num_rational::BigRational as Q;
use std::io;

pub(super) struct Coordinates {
    pub(super) sqrt_b: [f64; 2],
    pub(super) sqrt_c: Vec<f64>,
    lower: Vec<Vec<f64>>,
}

pub(super) struct EndpointGains {
    pub(super) velocity: Q,
    pub(super) height: Q,
    /// Upper Loewner comparison of the true incoming mass to L L^T.
    pub(super) normalized_mass_upper: Q,
}

impl EndpointGains {
    pub(super) fn joint_radius(&self, root_radius: &Q) -> Q {
        // The two endpoint blocks share one Euclidean stage radius. Their
        // squares add, so the joint projection uses the larger block gain.
        I::exact(&(root_radius * (&self.velocity).max(&self.height))).upper()
    }
}

fn ranges(rows: &Rows) -> io::Result<Vec<Vec<R>>> {
    rows.iter()
        .map(|row| row.iter().map(R::from_fixed).collect())
        .collect()
}

fn transpose(rows: &[Vec<R>]) -> Vec<Vec<R>> {
    (0..rows[0].len())
        .map(|j| rows.iter().map(|row| row[j]).collect())
        .collect()
}

impl Coordinates {
    pub(super) fn new(problem: &Problem, mass: &Rows) -> io::Result<Self> {
        let matrix = ranges(mass)?
            .into_iter()
            .map(|row| row.into_iter().map(R::midpoint).collect())
            .collect();
        let lower = cholesky(&matrix)?;
        let sqrt_b =
            RADAU_WEIGHT_NUMERATORS.map(|n| (n as f64 / RADAU_WEIGHT_DENOMINATOR as f64).sqrt());
        let sqrt_c = problem
            .restoring
            .iter()
            .map(|c| R::rational(c).map(|r| r.midpoint().sqrt()))
            .collect::<io::Result<Vec<_>>>()?;
        if lower.iter().flatten().any(|x| !x.is_finite())
            || sqrt_b
                .iter()
                .chain(&sqrt_c)
                .any(|x| !x.is_finite() || *x <= 0.0)
        {
            return Err(invalid(
                "moving proof needs finite invertible energy coordinates",
            ));
        }
        Ok(Self {
            sqrt_b,
            sqrt_c,
            lower,
        })
    }

    fn forward(&self, vector: &mut [R]) {
        for (i, row) in self.lower.iter().enumerate() {
            let mut value = vector[i];
            for (&c, &x) in row[..i].iter().zip(&vector[..i]) {
                value = value.add(x.scale(-c));
            }
            vector[i] = value.divide_positive(row[i]);
        }
    }

    pub(super) fn velocity_inverse_column(&self, column: usize) -> Vec<R> {
        let n = self.lower.len();
        let mut vector = vec![R::ZERO; n];
        vector[column] = R::ONE;
        for i in (0..n).rev() {
            let mut value = vector[i];
            for (row, &x) in self.lower[i + 1..].iter().zip(&vector[i + 1..]) {
                value = value.add(x.scale(-row[i]));
            }
            vector[i] = value.divide_positive(self.lower[i][i]);
        }
        vector
    }

    fn right_inverse_e(&self, row: &mut [R]) {
        let nv = self.lower.len();
        let width = nv + self.sqrt_c.len();
        for (j, part) in row.chunks_exact_mut(width).enumerate() {
            // Applying (L^T)^(-1) to a row uses the forward solve on its transpose.
            self.forward(&mut part[..nv]);
            for x in &mut part[..nv] {
                *x = x.divide_positive(self.sqrt_b[j]);
            }
            for (x, &c) in part[nv..].iter_mut().zip(&self.sqrt_c) {
                *x = x.divide_positive(c).divide_positive(self.sqrt_b[j]);
            }
        }
    }

    fn left_d(&self, column: &mut [R]) {
        let nv = self.lower.len();
        let width = nv + self.sqrt_c.len();
        for (j, part) in column.chunks_exact_mut(width).enumerate() {
            let b = self.sqrt_b[j];
            self.forward(&mut part[..nv]);
            for x in &mut part[..nv] {
                *x = x.scale(b);
            }
            for (x, &c) in part[nv..].iter_mut().zip(&self.sqrt_c) {
                *x = x.scale(b).scale(c);
            }
        }
    }

    fn normalized_columns(&self, jacobian: &Rows) -> io::Result<Vec<Vec<R>>> {
        // E uses s_j diag(L^T, S_C) and D uses s_j diag(L^-1, S_C).
        let mut matrix = ranges(jacobian)?;
        for row in &mut matrix {
            self.right_inverse_e(row);
        }
        let mut columns = transpose(&matrix);
        for column in &mut columns {
            self.left_d(column);
        }
        Ok(columns)
    }

    pub(super) fn replay(&self, jacobian: &Rows, raw: &[[Vec<I>; 2]; 2]) -> io::Result<(Q, Q, Q)> {
        let columns = self.normalized_columns(jacobian)?;
        let n = columns.len();
        let midpoint = (0..n)
            .map(|i| columns.iter().map(|c| c[i].midpoint()).collect())
            .collect();
        let h = ApproximateInverse::new(midpoint)?;
        let center_gain = l2_up(columns.iter().enumerate().flat_map(|(i, column)| {
            let mut mapped = h.apply(column);
            mapped[i] = mapped[i].add(R::point(-1.0));
            mapped.into_iter().map(R::magnitude)
        }));
        let mut residual = raw
            .iter()
            .flatten()
            .flatten()
            .map(R::from_fixed)
            .collect::<io::Result<Vec<_>>>()?;
        self.left_d(&mut residual);
        let defect = l2_up(h.apply(&residual).into_iter().map(R::magnitude));
        Ok((
            nonnegative_bound(center_gain)?,
            nonnegative_bound(h.gain())?,
            nonnegative_bound(defect)?,
        ))
    }

    pub(super) fn endpoint_gains(
        &self,
        problem: &Problem,
        reference_mass: &Rows,
    ) -> io::Result<EndpointGains> {
        // A Frobenius bound compares the actual incoming wet mass with L L^T.
        let mut gram = ranges(reference_mass)?;
        for row in &mut gram {
            self.forward(row);
        }
        let mut gram = transpose(&gram);
        for column in &mut gram {
            self.forward(column);
        }
        let gap = l2_up(gram.into_iter().enumerate().flat_map(|(i, mut column)| {
            column[i] = column[i].add(R::point(-1.0));
            column.into_iter().map(R::magnitude)
        }));
        let gap = nonnegative_bound(gap)?;
        if gap >= Q::ONE {
            return Err(invalid(
                "moving energy coordinates do not certify the incoming wet mass",
            ));
        }
        let height_square = problem
            .restoring
            .iter()
            .zip(&self.sqrt_c)
            .map(|(c, &s)| c / dyadic(s).pow(2))
            .max()
            .expect("nonempty restoring metric");
        let b = dyadic(self.sqrt_b[1]);
        let normalized_mass_upper = Q::ONE + gap;
        Ok(EndpointGains {
            velocity: sqrt_q(&normalized_mass_upper) / &b,
            height: sqrt_q(&height_square) / b,
            normalized_mass_upper,
        })
    }
}

pub(super) fn dyadic(value: f64) -> Q {
    Q::from_float(value).expect("finite dyadic coordinate")
}

struct ApproximateInverse(Vec<Vec<f64>>);

impl ApproximateInverse {
    fn new(matrix: Vec<Vec<f64>>) -> io::Result<Self> {
        if matrix.iter().flatten().any(|x| !x.is_finite()) {
            return Err(invalid("moving center Jacobian is nonfinite"));
        }
        let n = matrix.len();
        let lu = Lu::factor(matrix)?;
        let mut unit = vec![0.0; n];
        let columns = (0..n)
            .map(|i| {
                unit[i] = 1.0;
                let column = lu.solve(&unit);
                unit[i] = 0.0;
                column
            })
            .collect::<Vec<_>>();
        if columns.iter().flatten().any(|x| !x.is_finite()) {
            return Err(invalid("moving approximate inverse is nonfinite"));
        }
        Ok(Self(columns))
    }

    fn apply(&self, values: &[R]) -> Vec<R> {
        let mut out = vec![R::ZERO; values.len()];
        for (column, &value) in self.0.iter().zip(values) {
            for (entry, &word) in out.iter_mut().zip(column) {
                *entry = entry.add(value.scale(word));
            }
        }
        out
    }

    fn gain(&self) -> f64 {
        let mut row_sums = vec![0.0; self.0.len()];
        let mut col_max = 0.0_f64;
        for column in &self.0 {
            let mut col_sum = 0.0;
            for (sum, value) in row_sums.iter_mut().zip(column) {
                col_sum = add_up(col_sum, value.abs());
                *sum = add_up(*sum, value.abs());
            }
            col_max = col_max.max(col_sum);
        }
        let row_max = row_sums.into_iter().fold(0.0_f64, f64::max);
        mul_up(row_max, col_max).sqrt().next_up()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    #[test]
    fn the_joint_endpoint_projects_the_shared_radius_and_rounds_up() {
        let gains = EndpointGains {
            velocity: Q::new(5.into(), 3.into()),
            height: Q::new(4.into(), 3.into()),
            normalized_mass_upper: Q::ONE,
        };
        let radius = Q::new(1.into(), 3.into());
        let exact = Q::new(5.into(), 9.into());
        let projected = gains.joint_radius(&radius);
        let quantum = Q::new(1.into(), BigInt::from(1) << 160);
        assert!(exact < projected && projected < exact + quantum);
        assert_eq!(gains.joint_radius(&Q::ZERO), Q::ZERO);
    }
}

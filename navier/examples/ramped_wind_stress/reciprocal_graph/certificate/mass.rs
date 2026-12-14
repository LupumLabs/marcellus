use super::arithmetic::Bounds;
use num_rational::BigRational as Q;

pub(crate) struct Ldl {
    lower: Vec<Vec<Q>>,
    diagonal: Vec<Q>,
}

impl Ldl {
    /// Factor a symmetric form over the rationals. An accepted zero pivot
    /// requires every entry below it in the remaining Schur complement to vanish.
    pub(crate) fn factor(matrix: &[Vec<Q>], positive_definite: bool) -> Option<Self> {
        if matrix.iter().any(|row| row.len() != matrix.len()) {
            return None;
        }
        let mut lower: Vec<Vec<Q>> = Vec::with_capacity(matrix.len());
        let mut diagonal = Vec::with_capacity(matrix.len());
        for (i, row) in matrix.iter().enumerate() {
            let mut coefficients = Vec::with_capacity(i);
            for j in 0..i {
                if row[j] != matrix[j][i] {
                    return None;
                }
                let correction = weighted_dot(&coefficients, &lower[j], &diagonal);
                let entry = &row[j] - correction;
                if diagonal[j] == Q::ZERO {
                    if entry != Q::ZERO {
                        return None;
                    }
                    coefficients.push(Q::ZERO);
                } else {
                    coefficients.push(entry / &diagonal[j]);
                }
            }
            let pivot = &row[i] - weighted_dot(&coefficients, &coefficients, &diagonal);
            if pivot < Q::ZERO || (positive_definite && pivot == Q::ZERO) {
                return None;
            }
            lower.push(coefficients);
            diagonal.push(pivot);
        }
        Some(Self { lower, diagonal })
    }

    /// If M = L diag(p) L^T, then r^T M^-1 r = sum_i (L^-1 r)_i^2 / p_i.
    pub(crate) fn dual_square_upper(&self, residual: Vec<Bounds>) -> Q {
        self.dual_square(residual, Bounds::square_upper)
    }

    pub(crate) fn dual_square_lower(&self, residual: Vec<Bounds>) -> Q {
        self.dual_square(residual, Bounds::square_lower)
    }

    fn dual_square(&self, residual: Vec<Bounds>, square_bound: fn(&Bounds) -> Q) -> Q {
        let mut forward = Vec::with_capacity(residual.len());
        let mut square = Q::ZERO;
        for ((mut value, coefficients), pivot) in
            residual.into_iter().zip(&self.lower).zip(&self.diagonal)
        {
            for (prior, coefficient) in forward.iter().zip(coefficients) {
                if *coefficient != Q::ZERO {
                    value.add_scaled(prior, &-coefficient);
                }
            }
            square += square_bound(&value) / pivot;
            forward.push(value);
        }
        square
    }
}

fn weighted_dot(a: &[Q], b: &[Q], weights: &[Q]) -> Q {
    a.iter()
        .zip(b)
        .zip(weights)
        .filter(|((a, b), weight)| **a != Q::ZERO && **b != Q::ZERO && **weight != Q::ZERO)
        .map(|((a, b), weight)| a * b * weight)
        .sum()
}

use super::{EddyError, MAX_BITS, Q, kernel};

pub(super) type Matrix = Vec<Vec<Q>>;

impl kernel::Scalar for Q {
    fn plus(&self, rhs: &Self) -> Self {
        self + rhs
    }
    fn minus(&self, rhs: &Self) -> Self {
        self - rhs
    }
    fn times(&self, rhs: &Self) -> Self {
        self * rhs
    }
    fn over(&self, rhs: &Self) -> Self {
        self / rhs
    }
    fn same(&self, rhs: &Self) -> bool {
        self == rhs
    }
}

pub(super) fn bounded(v: Q) -> Result<Q, EddyError> {
    if v.numer().bits().max(v.denom().bits()) > MAX_BITS {
        Err(EddyError::Precision)
    } else {
        Ok(v)
    }
}

pub(super) fn sum(mut terms: impl Iterator<Item = Q>) -> Result<Q, EddyError> {
    terms.try_fold(Q::default(), |acc, term| bounded(acc + term))
}

pub(super) fn dot(left: &[Q], right: &[Q]) -> Result<Q, EddyError> {
    sum(left.iter().zip(right).map(|(x, y)| x * y))
}

pub(super) fn matvec(matrix: &Matrix, x: &[Q]) -> Result<Vec<Q>, EddyError> {
    matrix.iter().map(|row| dot(row, x)).collect()
}

/// Symmetric elimination doubles as the passivity check. A zero diagonal
/// requires the rest of its Schur row to vanish. Leave each unconstrained
/// increment zero, preserving its old coordinate even for redundant windings.
pub(super) fn solve(mut matrix: Matrix, mut rhs: Vec<Q>) -> Result<Vec<Q>, EddyError> {
    let n = rhs.len();
    for k in 0..n {
        let pivot = &matrix[k][k];
        if pivot < &Q::default() {
            return Err(EddyError::Inductance);
        }
        if pivot == &Q::default() {
            if matrix[k][k + 1..].iter().any(|v| *v != Q::default()) {
                return Err(EddyError::Inductance);
            }
            if rhs[k] != Q::default() {
                return Err(EddyError::Inconsistent("null row"));
            }
            continue;
        }
        let (previous, remaining) = matrix.split_at_mut(k + 1);
        let (known, loads) = rhs.split_at_mut(k + 1);
        for (row, load) in remaining.iter_mut().zip(loads) {
            let factor = bounded(&row[k] / &previous[k][k])?;
            for (a, b) in row[k + 1..].iter_mut().zip(&previous[k][k + 1..]) {
                *a = bounded(&*a - &factor * b)?;
            }
            *load = bounded(&*load - factor * &known[k])?;
        }
    }
    for k in (0..n).rev() {
        if matrix[k][k] != Q::default() {
            let rest = dot(&matrix[k][k + 1..], &rhs[k + 1..])?;
            rhs[k] = bounded((&rhs[k] - rest) / &matrix[k][k])?;
        }
    }
    Ok(rhs)
}

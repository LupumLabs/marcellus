use num_bigint::BigInt;
use num_rational::BigRational as Q;

pub(super) fn absolute(value: Q) -> Q {
    if value < Q::ZERO { -value } else { value }
}

pub(in crate::reciprocal_graph::wet_volume) fn derivative(polynomial: &[Q]) -> Vec<Q> {
    polynomial
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, coefficient)| coefficient * BigInt::from(i))
        .collect()
}

/// The exact Gram product on the unit depth interval.
pub(super) fn inner(left: &[Q], right: &[Q]) -> Q {
    left.iter()
        .enumerate()
        .filter(|(_, a)| **a != Q::ZERO)
        .flat_map(|(i, a)| {
            right
                .iter()
                .enumerate()
                .filter(|(_, b)| **b != Q::ZERO)
                .map(move |(j, b)| a * b / BigInt::from(i + j + 1))
        })
        .sum()
}

fn shifted_legendre(degree: usize) -> Vec<Vec<Q>> {
    let mut basis = vec![vec![Q::ONE]];
    if degree > 0 {
        basis.push(vec![-Q::ONE, Q::from_integer(2.into())]);
    }
    for n in 1..degree {
        // (n+1) L_(n+1)(r) = (2n+1)(2r-1) L_n(r) - n L_(n-1)(r).
        let scale = Q::new((2 * n + 1).into(), (n + 1).into());
        let trail = Q::new(-BigInt::from(n), (n + 1).into());
        let mut next = vec![Q::ZERO; n + 2];
        for (i, coefficient) in basis[n].iter().enumerate() {
            let scaled = coefficient * &scale;
            next[i + 1] += &scaled * BigInt::from(2);
            next[i] -= scaled;
        }
        for (coefficient, previous) in next.iter_mut().zip(&basis[n - 1]) {
            *coefficient += previous * &trail;
        }
        basis.push(next);
    }
    basis
}

pub(in crate::reciprocal_graph::wet_volume) fn checked_shifted_legendre(
    degree: usize,
) -> Option<Vec<Vec<Q>>> {
    let basis = shifted_legendre(degree);
    for (i, row) in basis.iter().enumerate() {
        for (j, other) in basis[..=i].iter().enumerate() {
            let expected = if i == j {
                Q::new(1.into(), (2 * i + 1).into())
            } else {
                Q::ZERO
            };
            if inner(row, other) != expected {
                return None;
            }
        }
    }
    Some(basis)
}

fn binomial(n: usize, k: usize) -> BigInt {
    (0..k).fold(BigInt::from(1), |value, i| value * (n - i) / (i + 1))
}

pub(in crate::reciprocal_graph::wet_volume) fn sup(polynomial: &[Q], top: &Q) -> Q {
    let Some(degree) = polynomial
        .iter()
        .rposition(|coefficient| *coefficient != Q::ZERO)
    else {
        return Q::ZERO;
    };
    if degree == 0 {
        return absolute(polynomial[0].clone());
    }
    const SUBINTERVALS: usize = 16;
    let width = top / BigInt::from(SUBINTERVALS);
    (0..SUBINTERVALS)
        .map(|index| {
            // Substitute r = start + width*t, then convert to Bernstein
            // on 0 <= t <= 1. The controls enclose both endpoints and the
            // interior because the Bernstein basis is a partition of unity.
            let start = &width * BigInt::from(index);
            let power: Vec<Q> = (0..=degree)
                .map(|power| {
                    let coefficient: Q = polynomial[..=degree]
                        .iter()
                        .enumerate()
                        .skip(power)
                        .map(|(i, value)| {
                            value * binomial(i, power) * start.pow((i - power) as i32)
                        })
                        .sum();
                    coefficient * width.pow(power as i32)
                })
                .collect();
            (0..=degree)
                .map(|j| {
                    let control: Q = power
                        .iter()
                        .enumerate()
                        .take(j + 1)
                        .map(|(i, value)| value * Q::new(binomial(j, i), binomial(degree, i)))
                        .sum();
                    absolute(control)
                })
                .max()
                .unwrap()
        })
        .max()
        .unwrap()
}

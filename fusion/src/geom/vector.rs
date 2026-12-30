//! Physical-space vector operations for binary32 source coordinates.

use hce::{ExactSum64, ExactSumError};

pub(crate) fn delta(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    core::array::from_fn(|i| b[i] - a[i])
}

pub(crate) fn cross([x, y, z]: [f64; 3], [a, b, c]: [f64; 3]) -> [f64; 3] {
    [y * c - z * b, z * a - x * c, x * b - y * a]
}

pub(crate) fn dot([x, y, z]: [f64; 3], [a, b, c]: [f64; 3]) -> f64 {
    x * a + y * b + z * c
}

fn scale([x, y, z]: [f64; 3]) -> f64 {
    x.abs().max(y.abs()).max(z.abs())
}

// Only the first point may be binary64. Each term multiplies the
// other two coordinates first, exactly, before the final product.
fn determinant([o, a, b, c]: [[f64; 3]; 4]) -> Result<f64, ExactSumError> {
    let mut sum = ExactSum64::ZERO;
    for [p, q, r] in [[a, b, c], [o, c, b], [o, a, c], [o, b, a]] {
        for (d, &v) in p.iter().enumerate() {
            let (s, t) = ((d + 1) % 3, (d + 2) % 3);
            sum.add_product(v, q[s] * r[t])?;
            sum.sub_product(v, q[t] * r[s])?;
        }
    }
    Ok(sum.to_f64())
}

pub(super) fn positive(points: [[f64; 3]; 4]) -> Result<bool, ExactSumError> {
    let [o, a, b, c] = points;
    let [a, b, c] = [a, b, c].map(|p| delta(o, p));
    let det = dot(a, cross(b, c));
    // Use a fast sign only outside the subtraction and product error bound.
    let uncertainty = 32. * f64::EPSILON * scale(a) * scale(b) * scale(c);
    if det.abs() > uncertainty {
        return Ok(det > 0.);
    }
    Ok(determinant(points)? > 0.)
}

// Cramer's rule. The common positive determinant drops out on normalization.
pub(super) fn gradient(
    points: [[f64; 3]; 4],
    samples: [f64; 4],
) -> Result<[f64; 3], ExactSumError> {
    let mut result = [0.; 3];
    for (k, entry) in result.iter_mut().enumerate() {
        let mut column = points;
        for (p, v) in column.iter_mut().zip(samples) {
            p[k] = v;
        }
        *entry = determinant(column)?;
    }
    Ok(result)
}

pub(super) fn ratio(numerator: ExactSum64, denominator: f64) -> Result<f64, ExactSumError> {
    divide(numerator, &[denominator])
}

// Divide by a positive sum. Round the denominator once for the estimate,
// then use the original terms to compare against adjacent midpoints.
// The rounded operands and division put us within four neighbors.
// Halving each term avoids forming half an ulp of a subnormal quotient.
pub(super) fn divide(numerator: ExactSum64, terms: &[f64]) -> Result<f64, ExactSumError> {
    let denominator = match terms {
        [a] => *a,
        [a, b] => a + b,
        _ => {
            let mut d = ExactSum64::ZERO;
            d.add_slice(terms)?;
            d.to_f64()
        }
    };
    let mut x = numerator.to_f64() / denominator;
    for _ in 0..4 {
        let mut residual = numerator;
        for &term in terms {
            residual.sub_product(x, term)?;
        }
        if residual.is_zero() {
            break;
        }
        let next = if residual.is_negative() {
            x.next_down()
        } else {
            x.next_up()
        };
        let sign = residual.signum();
        for &term in terms {
            residual.sub_product(next - x, 0.5 * term)?;
        }
        if residual.signum() == -sign || (residual.is_zero() && x.to_bits() & 1 == 0) {
            break;
        }
        x = next;
    }
    Ok(x)
}

#[test]
fn metric_ratios_round_signed_halfway_values_to_even() {
    for width in [f32::from_bits(1), 3., f32::MAX] {
        let square = f64::from(width) * f64::from(width);
        for sign in [-1., 1.] {
            for low in [1_f64, 1_f64.next_up()] {
                let high = low.next_up();
                let mut n = ExactSum64::ZERO;
                n.add_product(sign * low, square).unwrap();
                n.add_product(sign * 0.5 * (high - low), square).unwrap();
                let even = if low.to_bits() & 1 == 0 { low } else { high };
                assert_eq!(ratio(n, square).unwrap(), sign * even);
                n.add_product(sign * f64::EPSILON * f64::EPSILON, square)
                    .unwrap();
                assert_eq!(ratio(n, square).unwrap(), sign * high);
            }
        }
    }
}

// Scale the squared norm to [1,3], where its square root has exponent 0.
// The exact radicand in 2^-104 units fits u128. The nearest integer to
// sqrt(n) rounds up precisely when n - floor(sqrt(n))^2 exceeds the floor.
fn unit_root(x: f64) -> f64 {
    debug_assert!((1.0..=3.0).contains(&x));
    const ONE: u64 = 1 << 52;
    let mantissa = ONE | (x.to_bits() & (ONE - 1));
    let n = u128::from(mantissa) << if x < 2.0 { 52 } else { 53 };
    let floor = n.isqrt();
    let rounded = floor + u128::from(n - floor * floor > floor);
    f64::from_bits((1022 << 52) + rounded as u64)
}

pub(super) fn length(v: [f64; 3]) -> f64 {
    let s = scale(v);
    if s == 0.0 {
        return 0.0;
    }
    let u = v.map(|x| x / s);
    s * unit_root(dot(u, u))
}

pub(crate) fn normalize(v: [f64; 3]) -> Option<[f64; 3]> {
    let n = length(v);
    (n > 0.0 && n.is_finite()).then(|| v.map(|x| x / n))
}

#[cfg(test)]
mod tests {
    extern crate std;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn unit_root_matches_binary64_sqrt(bits in 1.0_f64.to_bits()..=3.0_f64.to_bits()) {
            let x = f64::from_bits(bits);
            prop_assert_eq!(super::unit_root(x).to_bits(), x.sqrt().to_bits());
        }
    }
}

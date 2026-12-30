use helena::{Error, Result};

use super::EIGEN_EPS;

/// Maximum full Jacobi sweeps. One sweep is `n * (n - 1) / 2` rotations.
const MAX_JACOBI_SWEEPS: usize = 64;

pub(in crate::active_rank) fn sorted_eigenpairs(
    scatter: Vec<f64>,
    n: usize,
) -> Result<Vec<(f64, Vec<f64>)>> {
    let (values, vectors) = jacobi_eigen(scatter, n)?;
    let mut pairs: Vec<(usize, f64, Vec<f64>)> = (0..n)
        .map(|idx| {
            let mut vector: Vec<f64> = (0..n).map(|row| vectors[row * n + idx]).collect();
            canonicalize_sign(&mut vector);
            (idx, values[idx].max(0.0), vector)
        })
        .collect();
    pairs.sort_by(|(ia, va, _), (ib, vb, _)| {
        vb.partial_cmp(va)
            .expect("eigenvalues finite")
            .then_with(|| ia.cmp(ib))
    });
    Ok(pairs
        .into_iter()
        .map(|(_, value, vector)| (value, vector))
        .collect())
}

fn jacobi_eigen(mut a: Vec<f64>, n: usize) -> Result<(Vec<f64>, Vec<f64>)> {
    let mut v = vec![0.0f64; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    if n < 2 {
        return Ok(((0..n).map(|i| a[i * n + i]).collect(), v));
    }

    let rotations_per_sweep = n
        .checked_mul(n - 1)
        .and_then(|value| value.checked_div(2))
        .ok_or_else(|| Error::validation("active-rank latent_dim overflows Jacobi budget"))?;
    let budget = rotations_per_sweep
        .checked_mul(MAX_JACOBI_SWEEPS)
        .ok_or_else(|| Error::validation("active-rank latent_dim overflows Jacobi budget"))?;
    let tolerance = offdiag_tolerance(&a, n);

    for _ in 0..budget {
        let Some((p, q, max_offdiag)) = largest_offdiag(&a, n) else {
            break;
        };
        if max_offdiag <= tolerance {
            return Ok(((0..n).map(|i| a[i * n + i]).collect(), v));
        }

        let app = a[p * n + p];
        let aqq = a[q * n + q];
        let apq = a[p * n + q];
        let tau = (aqq - app) / (2.0 * apq);
        let t = tau.signum() / (tau.abs() + (1.0 + tau * tau).sqrt());
        let c = 1.0 / (1.0 + t * t).sqrt();
        let s = t * c;

        for k in 0..n {
            if k != p && k != q {
                let akp = a[k * n + p];
                let akq = a[k * n + q];
                let new_kp = c * akp - s * akq;
                let new_kq = s * akp + c * akq;
                a[k * n + p] = new_kp;
                a[p * n + k] = new_kp;
                a[k * n + q] = new_kq;
                a[q * n + k] = new_kq;
            }
        }
        a[p * n + p] = c * c * app - 2.0 * s * c * apq + s * s * aqq;
        a[q * n + q] = s * s * app + 2.0 * s * c * apq + c * c * aqq;
        a[p * n + q] = 0.0;
        a[q * n + p] = 0.0;

        for k in 0..n {
            let vkp = v[k * n + p];
            let vkq = v[k * n + q];
            v[k * n + p] = c * vkp - s * vkq;
            v[k * n + q] = s * vkp + c * vkq;
        }
    }

    let remaining = largest_offdiag(&a, n).map_or(0.0, |(_, _, value)| value);
    if remaining > tolerance {
        return Err(Error::validation(format!(
            "active-rank eigensolver did not converge for latent_dim {n}: largest \
             off-diagonal {remaining} exceeded tolerance {tolerance} after {budget} \
             rotations"
        )));
    }
    Ok(((0..n).map(|i| a[i * n + i]).collect(), v))
}

fn largest_offdiag(a: &[f64], n: usize) -> Option<(usize, usize, f64)> {
    let mut best = None;
    for p in 0..n {
        for q in p + 1..n {
            let value = a[p * n + q].abs();
            if best.is_none_or(|(_, _, current)| value > current) {
                best = Some((p, q, value));
            }
        }
    }
    best
}

fn offdiag_tolerance(a: &[f64], n: usize) -> f64 {
    let diag_scale = (0..n).map(|i| a[i * n + i].abs()).fold(0.0, f64::max);
    EIGEN_EPS * diag_scale.max(1.0)
}

fn canonicalize_sign(vector: &mut [f64]) {
    let Some((pivot, _)) = vector
        .iter()
        .enumerate()
        .max_by(|(_, a), (_, b)| a.abs().partial_cmp(&b.abs()).expect("finite vector"))
    else {
        return;
    };
    if vector[pivot] < 0.0 {
        for value in vector {
            *value = -*value;
        }
    }
}

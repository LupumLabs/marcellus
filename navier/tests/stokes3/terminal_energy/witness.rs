//! Untrusted supplier of Schur witnesses, in binary64.
//!
//! Nothing computed here is believed: the checker recomputes `C C^T` and the
//! residual outward and decides dominance itself. The producer reads the
//! enclosed `M` of a sector, scales it by `G^(-1/2)` on both sides, factors
//! `G^(-1/2) M G^(-1/2) - c I` by dense Cholesky for the largest cushion
//! `c = 2^-k` that succeeds, unscales and converts every binary64 entry
//! exactly to a `Dyadic`. It lives in the test tree because the certificate
//! module has no floating point, and so that no checker path can call it.

use navier::cartesian::{Dyadic, EnergyCutoff, EnergyMatrices, ParitySector, SchurWitness};

/// Largest and smallest tried cushion exponents `k` of `c = 2^-k`.
const CUSHIONS: std::ops::RangeInclusive<i32> = 7..=24;

fn float(value: Dyadic) -> f64 {
    let e = value.exponent();
    value.mantissa() as f64 * 2f64.powi(e / 2) * 2f64.powi(e - e / 2)
}

/// The exact dyadic of a finite binary64 value.
fn dyadic(value: f64) -> Dyadic {
    if value == 0.0 {
        return Dyadic::ZERO;
    }
    let bits = value.to_bits();
    let negative = bits >> 63 == 1;
    let biased = ((bits >> 52) & 0x7ff) as i32;
    let fraction = (bits & ((1 << 52) - 1)) as i64;
    let (mantissa, exponent) = if biased == 0 {
        (fraction, -1074)
    } else {
        (fraction | 1 << 52, biased - 1075)
    };
    Dyadic::from_parts(if negative { -mantissa } else { mantissa }, exponent).unwrap()
}

/// The sector Gram diagonal `|b_a|^2`.
fn gram(cutoff: &EnergyCutoff) -> Vec<f64> {
    (0..cutoff.sector_dimension())
        .map(|i| cutoff.pairs()[i / 2].gram()[i % 2] as f64)
        .collect()
}

/// `G^(-1/2) mid(M) G^(-1/2)`, dense.
fn scaled(matrices: &EnergyMatrices, cutoff: &EnergyCutoff, sector: ParitySector) -> Vec<Vec<f64>> {
    let n = matrices.dimension();
    let g = gram(cutoff);
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    let [lo, hi] = matrices.entry(sector, i, j).unwrap();
                    (float(lo) + float(hi)) / 2.0 / (g[i] * g[j]).sqrt()
                })
                .collect()
        })
        .collect()
}

/// The lower Cholesky factor of `a - shift I`, or `None` when a pivot is not
/// positive.
fn cholesky(a: &[Vec<f64>], shift: f64) -> Option<Vec<Vec<f64>>> {
    let n = a.len();
    let mut l = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i][j] - if i == j { shift } else { 0.0 };
            for (left, right) in l[i][..j].iter().zip(&l[j][..j]) {
                sum -= left * right;
            }
            if i == j {
                if sum <= 0.0 || !sum.is_finite() {
                    return None;
                }
                l[i][i] = sum.sqrt();
            } else {
                l[i][j] = sum / l[j][j];
            }
        }
    }
    Some(l)
}

/// A witness of `sector` and its cushion, or `None` when no tried cushion
/// factors.
pub fn produce_schur_witness(
    matrices: &EnergyMatrices,
    cutoff: &EnergyCutoff,
    sector: ParitySector,
) -> Option<(SchurWitness, f64)> {
    let a = scaled(matrices, cutoff, sector);
    let g = gram(cutoff);
    for k in CUSHIONS {
        let cushion = 2f64.powi(-k);
        let Some(l) = cholesky(&a, cushion) else {
            continue;
        };
        let mut lower = Vec::with_capacity(a.len() * (a.len() + 1) / 2);
        for (i, row) in l.iter().enumerate() {
            for value in &row[..=i] {
                lower.push(dyadic(value * g[i].sqrt()));
            }
        }
        return Some((SchurWitness::new(a.len(), lower), cushion));
    }
    None
}

/// Binary64 estimate of the least eigenvalue of `G^(-1/2) M G^(-1/2)` by
/// bisection on Cholesky success; a diagnostic only.
pub fn least_eigenvalue(
    matrices: &EnergyMatrices,
    cutoff: &EnergyCutoff,
    sector: ParitySector,
) -> f64 {
    let a = scaled(matrices, cutoff, sector);
    let (mut lo, mut hi) = (-16.0, 16.0);
    for _ in 0..60 {
        let middle = (lo + hi) / 2.0;
        if cholesky(&a, middle).is_some() {
            lo = middle;
        } else {
            hi = middle;
        }
    }
    lo
}

//! Outward per-cell norm bounds by Bernstein convexity.
//!
//! On a cell `b_l(s) = sum_k c_(l,k) B_k(s)` with `B_k >= 0` and
//! `sum_k B_k = 1`, so for nonnegative weights
//! `sum_l w_l |b_l(s)| <= sum_k B_k(s) sum_l w_l |c_(l,k)| <= max_k S_k`.
//! The sums `S_g` are formed once per global control `g` in mantissa units,
//! so the work is linear in the controls and a shared end control is read
//! once; the scale `2^e/d` and the pair factor `2` enter once per cell.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::energy::{dot, pi};
use super::{BERNSTEIN_DEGREE, PhysicalSupport};

/// The weights of `A_rho`, `H_rho` and `H_0`, in that order.
pub(super) type Weights = [Dyadic; 3];

fn up(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).multiply(Enclosure::point(b))?.upper())
}

fn plus(a: Dyadic, b: Dyadic) -> Result<Dyadic, CertificateRefusal> {
    Ok(Enclosure::point(a).sum(Enclosure::point(b))?.upper())
}

/// An upper of `|m|_2`: the exact `|m|^2 <= 3 2^126` enclosed outward in
/// 120 bits, through a quarter when it leaves `i128`, then `sqrt_upper`.
pub(super) fn norm_upper(m: &[i64; 3]) -> Result<Dyadic, CertificateRefusal> {
    let square: u128 = m.iter().map(|x| u128::from(x.unsigned_abs()).pow(2)).sum();
    let enclosed = match i128::try_from(square) {
        Ok(square) => Enclosure::integer(square)?,
        // `ceil(square/4) < 2^127`.
        Err(_) => Enclosure::integer(square.div_ceil(4) as i128)?.shifted(2)?,
    };
    enclosed.upper().sqrt_upper()
}

/// Per row, uppers `[e^(rho r), r e^(rho r), r]` with
/// `r = (pi_hi/D) sqrt_up(|n|^2) >= q`, every step rounded up.
pub(super) fn weights(
    support: &PhysicalSupport,
    analytic_radius: &CertificateRational,
) -> Result<Vec<Weights>, CertificateRefusal> {
    let inverse = Enclosure::from_rational(&support.scale().inverse_denominator()?)?;
    let pi_over_d = pi()?.multiply(inverse)?.upper();
    let rho = Enclosure::from_rational(analytic_radius)?.upper();
    support
        .waves()
        .iter()
        .map(|n| {
            let norm = Enclosure::integer(i128::from(dot(*n, *n)?))?;
            let radius = up(pi_over_d, norm.upper().sqrt_upper()?)?;
            let exponential = up(rho, radius)?.exp_upper()?;
            Ok([exponential, up(radius, exponential)?, radius])
        })
        .collect()
}

/// `S_g = [sum_l w_l |m_(l,g)|_2]` per global control `g`, in mantissa
/// units and rounded up. Requires `controls.len()` a multiple of the rows.
pub(super) fn control_sums(
    weights: &[Weights],
    controls: &[[i64; 3]],
) -> Result<Vec<Weights>, CertificateRefusal> {
    // Admission puts the datum's rows in the support, so it is never empty.
    let rows = weights.len().max(1);
    controls
        .chunks_exact(rows)
        .map(|row| {
            let mut sums = [Dyadic::ZERO; 3];
            for (w, m) in weights.iter().zip(row) {
                if *m == [0; 3] {
                    continue;
                }
                let norm = norm_upper(m)?;
                for (sum, weight) in sums.iter_mut().zip(w) {
                    *sum = plus(*sum, up(*weight, norm)?)?;
                }
            }
            Ok(sums)
        })
        .collect()
}

/// Per cell `c`, `2 (2^e/d)_up max_(k <= 6) S_(6c + k)`, each rounded up.
pub(super) fn cell_uppers(
    sums: &[Weights],
    scale: Dyadic,
) -> Result<Vec<Weights>, CertificateRefusal> {
    let factor = Enclosure::point(scale).shifted(1)?.upper();
    sums.windows(BERNSTEIN_DEGREE + 1)
        .step_by(BERNSTEIN_DEGREE)
        .map(|window| {
            let mut out = [Dyadic::ZERO; 3];
            for (i, slot) in out.iter_mut().enumerate() {
                let largest = window.iter().map(|s| s[i]).max().unwrap_or(Dyadic::ZERO);
                *slot = up(factor, largest)?;
            }
            Ok(out)
        })
        .collect()
}

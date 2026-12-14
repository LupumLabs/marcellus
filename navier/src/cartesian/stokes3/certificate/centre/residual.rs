//! The steady residual `r_z = nu A z + Pi B(z, z) - g` over every output.

use super::super::CertificateRefusal;
use super::super::arithmetic::CertificateRational;
use super::super::dyadic::{Dyadic, Enclosure};
use super::super::energy::{WaveScale, checked, dot, pi};
use super::super::support::positive;
use super::{SineField, physical_upper, plus, square_upper, sum};
use std::collections::HashMap;

/// The largest admitted number of ordered signed pairs, `(2 rows)^2`; the
/// frozen-centre candidate needs `998^2 = 996,004`.
pub const CENTRE_PAIR_WORK: usize = 1 << 22;

/// The upper of `||r_z||_2`, the positive outputs and the pairs summed.
pub(super) struct Residual {
    pub(super) upper: CertificateRational,
    pub(super) outputs: usize,
    pub(super) pairs: usize,
}

/// One signed input `p`: frequency, wave, enclosed wave and `b_p`.
struct Signed {
    frequency: [i64; 3],
    wave: [i64; 3],
    enclosed: [Enclosure; 3],
    value: [Enclosure; 3],
}

fn parallel(a: [i64; 3], b: [i64; 3]) -> bool {
    let (a, b) = (a.map(i128::from), b.map(i128::from));
    a[1] * b[2] == a[2] * b[1] && a[2] * b[0] == a[0] * b[2] && a[0] * b[1] == a[1] * b[0]
}

fn negated(x: [i64; 3]) -> Result<[i64; 3], CertificateRefusal> {
    let mut out = [0; 3];
    for (slot, c) in out.iter_mut().zip(x) {
        *slot = checked(c.checked_neg())?;
    }
    Ok(out)
}

fn enclose(n: [i64; 3]) -> Result<[Enclosure; 3], CertificateRefusal> {
    Ok([
        Enclosure::integer(i128::from(n[0]))?,
        Enclosure::integer(i128::from(n[1]))?,
        Enclosure::integer(i128::from(n[2]))?,
    ])
}

/// Refusals: more than [`CENTRE_PAIR_WORK`] ordered pairs, before any work,
/// or exhausted arithmetic (`Capacity`).
pub(super) fn residual(
    scale: &WaveScale,
    centre: &SineField,
    datum: &SineField,
    viscosity: &CertificateRational,
    volume: &CertificateRational,
) -> Result<Residual, CertificateRefusal> {
    let count = 2 * centre.coefficients().len();
    if count
        .checked_mul(count)
        .is_none_or(|w| w > CENTRE_PAIR_WORK)
    {
        return Err(CertificateRefusal::Capacity);
    }
    let mut signed = Vec::with_capacity(count);
    for c in centre.coefficients() {
        signed.push(Signed {
            frequency: c.frequency,
            wave: c.wave,
            enclosed: enclose(c.wave)?,
            value: c.value,
        });
        let wave = negated(c.wave)?;
        signed.push(Signed {
            frequency: negated(c.frequency)?,
            wave,
            enclosed: enclose(wave)?,
            value: c.value.map(Enclosure::negate),
        });
    }
    // Outputs: every positive `p + q`, and the rows of `z` and `U`, whose
    // linear term may survive alone.
    let mut index: HashMap<[i64; 3], usize> = HashMap::new();
    let mut outputs: Vec<[i64; 3]> = Vec::new();
    let mut slot = |l: [i64; 3], outputs: &mut Vec<[i64; 3]>| {
        *index.entry(l).or_insert_with(|| {
            outputs.push(l);
            outputs.len() - 1
        })
    };
    for c in centre.coefficients().iter().chain(datum.coefficients()) {
        slot(c.frequency, &mut outputs);
    }
    let mut convection: Vec<[Enclosure; 3]> = vec![[Enclosure::ZERO; 3]; outputs.len()];
    let mut pairs = 0;
    for p in &signed {
        for q in &signed {
            let m = sum(p.frequency, q.frequency)?;
            if !positive(&m) || parallel(p.wave, q.wave) {
                continue;
            }
            pairs += 1;
            let mut drive = Enclosure::ZERO;
            for (n, b) in q.enclosed.iter().zip(p.value) {
                drive = drive.sum(n.multiply(b)?)?;
            }
            let o = slot(m, &mut outputs);
            if o == convection.len() {
                convection.push([Enclosure::ZERO; 3]);
            }
            for (acc, b) in convection[o].iter_mut().zip(q.value) {
                *acc = acc.sum(drive.multiply(b)?)?;
            }
        }
    }
    let pi = pi()?;
    let d = scale.denominator();
    let pi_over_d = pi.scale(&scale.inverse_denominator()?)?;
    let nu = Enclosure::from_rational(viscosity)?;
    let mut total = Dyadic::ZERO;
    for (m, c) in outputs.iter().zip(&convection) {
        let n = scale.wave(*m)?;
        let norm = dot(n, n)?;
        // `nu (pi/D) |n|^2`, and `n/|n|^2` of the projector.
        let level = CertificateRational::new(i128::from(norm), u128::from(d.unsigned_abs()))?;
        let diffusion = nu.multiply(pi)?.scale(&level)?;
        let inverse = CertificateRational::new(1, u128::from(norm.unsigned_abs()))?;
        let n = enclose(n)?;
        let mut along = Enclosure::ZERO;
        for (n, c) in n.iter().zip(c) {
            along = along.sum(n.multiply(*c)?)?;
        }
        let along = along.scale(&inverse)?;
        let (z, u) = (centre.at(*m), datum.at(*m));
        let mut r = [Enclosure::ZERO; 3];
        for a in 0..3 {
            let linear = z[a].subtract(u[a])?.multiply(diffusion)?;
            let projected = c[a].subtract(n[a].multiply(along)?)?;
            r[a] = pi_over_d.multiply(linear.sum(projected)?)?;
        }
        total = plus(total, square_upper(&r)?)?;
    }
    Ok(Residual {
        upper: physical_upper(volume, total)?,
        outputs: outputs.len(),
        pairs,
    })
}

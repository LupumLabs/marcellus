//! The exact sums behind [`BernsteinDefect::cell_bound`], a diagnostic
//! oracle for external checkers; no verdict reads them.
//!
//! The kernel's slot `(o, j, a)` holds three integers: `Zp = |n|^2 Pi_l Z`
//! (`Z` the convolution in mantissa units), `T` (the derivative) and `E`
//! (the elevated `m - C(12, j) U`). With `alpha = pi sigma/D`, `beta = 6/h`
//! and `gamma = nu pi^2/D^2`, the `B_j^12` coefficient of `r_l` is
//! `sigma x/C(12, j)`, `x = alpha Zp/|n|^2 + beta T + gamma |n|^2 E`, so
//!
//! ```text
//! sum_(o, a) x^2 = alpha^2 S_ZZ + 2 alpha beta S_ZT + 2 alpha gamma S_ZE
//!                + beta^2 S_TT + 2 beta gamma S_TE + gamma^2 S_EE,
//! S_ZZ = sum Zp^2/|n|^4, S_ZT = sum Zp T/|n|^2, S_ZE = sum Zp E,
//! S_TT = sum T^2,        S_TE = sum T E |n|^2,  S_EE = sum E^2 |n|^4,
//! ```
//!
//! and `eps_up` encloses `max_j (2 |T| sigma^2/C(12, j)^2 sum_(o, a) x^2)^(1/2)`,
//! `|T|` the torus volume. The sums are [`BigRational`]: the common
//! denominator `lcm |n|^4` outgrows [`CertificateRational`] as the support
//! grows (1474 bits at `N_v = 12`).
//!
//! [`CertificateRational`]: super::CertificateRational

use super::super::super::CertificateRefusal;
use super::BernsteinDefect;
use super::kernel::{EMPTY, SLOTS, TERMS, Wide};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::collections::BTreeMap;

/// The six sums of one coefficient `j`, in the order
/// `S_ZZ, S_ZT, S_ZE, S_TT, S_TE, S_EE`.
pub type BernsteinDefectTerm = [BigRational; 6];

/// The exact sums of one cell, per coefficient `j < 13`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BernsteinDefectSums {
    terms: [BernsteinDefectTerm; TERMS],
}

impl BernsteinDefectSums {
    /// Indexed by `j`.
    pub fn terms(&self) -> &[BernsteinDefectTerm; TERMS] {
        &self.terms
    }
}

fn signed(value: Wide) -> BigInt {
    let mut magnitude = BigInt::ZERO;
    for limb in value.magnitude().into_iter().rev() {
        magnitude = (magnitude << 64) + limb;
    }
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `sum_N parts[N]/N^power`, `power <= 2`, exact and reduced: one common
/// denominator `lcm N^power` over the nonzero parts, built by GCDs against
/// `N^power < 2^126`, then one reduction.
fn over(parts: &BTreeMap<u64, BigInt>, power: u32) -> BigRational {
    let live = || parts.iter().filter(|(_, part)| **part != BigInt::ZERO);
    let mut common = BigInt::from(1);
    for (norm, _) in live() {
        let base = u128::from(*norm).pow(power);
        let rest = u128::try_from(&common % base)
            .unwrap_or_else(|_| unreachable!("a residue below 2^126"));
        common *= base / gcd(base, rest);
    }
    let mut numerator = BigInt::ZERO;
    for (norm, part) in live() {
        numerator += part * (&common / u128::from(*norm).pow(power));
    }
    BigRational::new(numerator, common)
}

impl BernsteinDefect<'_> {
    /// The exact sums of `cell`, from the same slot integers as
    /// [`Self::cell_bound`]; refuses as it does.
    pub fn cell_sums(&self, cell: usize) -> Result<BernsteinDefectSums, CertificateRefusal> {
        let work = self.slots(cell)?;
        let (convection, linear) = (work.convection(), work.linear());
        let norms = self.frame.output_norms();
        // Per `j`: `S_ZZ` and `S_ZT` grouped by `|n|^2`, the rest integers.
        let mut zz: [BTreeMap<u64, BigInt>; TERMS] = Default::default();
        let mut zt: [BTreeMap<u64, BigInt>; TERMS] = Default::default();
        let mut integers: [[BigInt; 4]; TERMS] = Default::default();
        for (o, row) in self.frame.output_rows().iter().enumerate() {
            // `new` formed `1/(D |n|^2)`, so `|n|^2 > 0`.
            let norm = norms[o].unsigned_abs();
            let wide = BigInt::from(norm);
            for j in 0..TERMS {
                let (mut zz_o, mut zt_o) = (BigInt::ZERO, BigInt::ZERO);
                let [ze, tt, te, ee] = &mut integers[j];
                for a in 0..3 {
                    let slot = o * SLOTS + 3 * j + a;
                    let z = signed(convection[slot]);
                    let (t, e) = if *row == EMPTY {
                        (BigInt::ZERO, BigInt::ZERO)
                    } else {
                        (BigInt::from(linear[slot][0]), BigInt::from(linear[slot][1]))
                    };
                    zz_o += &z * &z;
                    zt_o += &z * &t;
                    *ze += &z * &e;
                    *tt += &t * &t;
                    *te += &t * &e * &wide;
                    *ee += &e * &e * &wide * &wide;
                }
                *zz[j].entry(norm).or_default() += zz_o;
                *zt[j].entry(norm).or_default() += zt_o;
            }
        }
        let terms = std::array::from_fn(|j| {
            let [ze, tt, te, ee] = integers[j].clone();
            [
                over(&zz[j], 2),
                over(&zt[j], 1),
                BigRational::from_integer(ze),
                BigRational::from_integer(tt),
                BigRational::from_integer(te),
                BigRational::from_integer(ee),
            ]
        });
        Ok(BernsteinDefectSums { terms })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Large prime norms cost one GCD each; zero parts drop out; the result
    /// is the plain rational sum.
    #[test]
    fn the_common_denominator_is_exact_for_large_prime_norms() {
        let prime = 50_000_017_u64;
        let mut parts = BTreeMap::new();
        parts.insert(9 * prime * prime, BigInt::from(-7));
        parts.insert(6 * prime, BigInt::from(5));
        parts.insert(12, BigInt::from(11));
        parts.insert(4_611_686_018_427_387_847, BigInt::ZERO);
        for power in [1, 2] {
            let mut plain = BigRational::from_integer(BigInt::ZERO);
            for (norm, part) in &parts {
                plain += BigRational::new(part.clone(), BigInt::from(*norm).pow(power));
            }
            assert_eq!(over(&parts, power), plain);
        }
        let zero = BTreeMap::from([(4_611_686_018_427_387_847, BigInt::ZERO)]);
        assert_eq!(over(&zero, 2), BigRational::from_integer(BigInt::ZERO));
    }
}

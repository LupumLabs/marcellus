//! Exact group-local scales with captured signed digit replay.

use super::replay::{ReplayGroup, ReplayTerm, replay};
use super::{CertificateRefusal, Rational};
use num_bigint::{BigInt, BigUint, Sign, U64Digits};

// The common denominator and each scaled input numerator are admitted before
// allocating digit columns. A sum adds at most log2(MAX_TERMS) bits and a
// product adds at most 127 bits. The largest native temporary has 8192 bits.
const GROUP_BITS: u64 = 4096;

pub(super) struct Coefficient {
    sign: Sign,
    numerator: BigUint,
    denominator: BigUint,
}

impl Coefficient {
    pub(super) fn new(value: &Rational) -> Result<Self, CertificateRefusal> {
        let (numerator, denominator) = value.bit_sizes();
        if u64::from(numerator.max(denominator)) > GROUP_BITS {
            return Err(CertificateRefusal::Capacity);
        }
        fn magnitude(words: &[u64], bits: u32) -> BigUint {
            let bytes: Vec<_> = words[..bits.div_ceil(64) as usize]
                .iter()
                .flat_map(|word| word.to_le_bytes())
                .collect();
            BigUint::from_bytes_le(&bytes)
        }
        Ok(Self {
            sign: if value.is_negative() {
                Sign::Minus
            } else {
                Sign::Plus
            },
            numerator: magnitude(value.numerator().limbs(), numerator),
            denominator: magnitude(value.denominator().register().limbs(), denominator),
        })
    }
}

fn common_denominator(coefficients: &[Coefficient]) -> Result<BigUint, CertificateRefusal> {
    let mut scale = BigUint::from(1_u8);
    for coefficient in coefficients {
        let mut a = scale.clone();
        let mut b = coefficient.denominator.clone();
        while b != BigUint::default() {
            let remainder = a % &b;
            (a, b) = (b, remainder);
        }
        scale = (scale / a) * &coefficient.denominator;
        if scale.bits() > GROUP_BITS {
            return Err(CertificateRefusal::Capacity);
        }
    }
    Ok(scale)
}

pub(super) struct Merged {
    numerator: BigInt,
    denominator: BigInt,
}

fn signed(word: u64, sign: Sign) -> i128 {
    let word = i128::from(word);
    if sign == Sign::Minus { -word } else { word }
}

pub(super) fn merge(coefficients: &[Coefficient]) -> Result<Merged, CertificateRefusal> {
    let denominator = common_denominator(coefficients)?;
    let mut scaled = Vec::with_capacity(coefficients.len());
    let mut columns = 0_u64;
    for coefficient in coefficients {
        let numerator = &coefficient.numerator * (&denominator / &coefficient.denominator);
        if numerator.bits() > GROUP_BITS {
            return Err(CertificateRefusal::Capacity);
        }
        columns = columns.max(numerator.bits().div_ceil(64));
        scaled.push((coefficient.sign, numerator));
    }
    let mut digits: Vec<(Sign, U64Digits<'_>)> = scaled
        .iter()
        .map(|(sign, n)| (*sign, n.iter_u64_digits()))
        .collect();
    let mut terms = Vec::with_capacity(digits.len());
    let group = [ReplayGroup {
        terms: digits.len(),
        lower: 1,
        upper: 1,
    }];
    let mut numerator = BigInt::default();
    for column in 0..columns {
        terms.clear();
        terms.extend(digits.iter_mut().map(|(sign, digits)| ReplayTerm {
            key: 0,
            coefficient: signed(digits.next().unwrap_or(0), *sign),
        }));
        let (sum, _) = replay(&terms, &group).ok_or(CertificateRefusal::Capacity)?;
        numerator += BigInt::from(sum) << ((column * 64) as usize);
    }
    Ok(Merged {
        numerator,
        denominator: denominator.into(),
    })
}

fn outward(
    numerator: BigInt,
    denominator: &BigInt,
    upper: bool,
) -> Result<i128, CertificateRefusal> {
    let quotient = &numerator / denominator;
    let rounded = if (&numerator % denominator) != BigInt::default() {
        match (numerator.sign(), upper) {
            (Sign::Minus, false) => quotient - 1,
            (Sign::Plus, true) => quotient + 1,
            _ => quotient,
        }
    } else {
        quotient
    };
    i128::try_from(rounded).map_err(|_| CertificateRefusal::Capacity)
}

impl Merged {
    pub(super) fn is_zero(&self) -> bool {
        self.numerator.sign() == Sign::NoSign
    }

    /// All digits of the merged magnitude have the same sign. Reassembling
    /// the products therefore preserves the common ordering of the endpoints.
    pub(super) fn product(
        &self,
        [lower, upper]: [i128; 2],
    ) -> Result<[i128; 2], CertificateRefusal> {
        let group = [ReplayGroup {
            terms: 1,
            lower,
            upper,
        }];
        let mut lo = BigInt::default();
        let mut hi = BigInt::default();
        for (i, digit) in self.numerator.iter_u64_digits().enumerate() {
            let term = [ReplayTerm {
                key: 0,
                coefficient: signed(digit, self.numerator.sign()),
            }];
            let (left, right) = replay(&term, &group).ok_or(CertificateRefusal::Capacity)?;
            lo += BigInt::from(left) << (i * 64);
            hi += BigInt::from(right) << (i * 64);
        }
        Ok([
            outward(lo, &self.denominator, false)?,
            outward(hi, &self.denominator, true)?,
        ])
    }
}

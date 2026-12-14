use super::polynomial::{TIME_TERMS, TimePolynomial};
use crate::comparison::common_denominator;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;
use std::array::from_fn;

const DEGREE: usize = TIME_TERMS - 1;
pub(super) const TIME_BINS: u16 = 1 << 8;

type Controls = [BigInt; TIME_TERMS];

fn binomial(n: usize, k: usize) -> usize {
    (0..k).fold(1, |value, j| value * (n - j) / (j + 1))
}

fn bernstein_controls(polynomial: &TimePolynomial) -> Controls {
    let rational: [Q; TIME_TERMS] = from_fn(|i| {
        polynomial[..=i]
            .iter()
            .enumerate()
            .map(|(k, coefficient)| {
                Q::new(binomial(i, k).into(), binomial(DEGREE, k).into()) * coefficient
            })
            .sum()
    });
    let denominator = common_denominator(rational.iter());
    rational.map(|value| value.numer() * (&denominator / value.denom()))
}

// All degree-six Bernstein basis functions are positive in the interior.
// Allow zero controls alongside a strict sign. Endpoint zeros have zero duration.
fn interior_sign(controls: &Controls) -> Option<Sign> {
    let mut sign = Sign::NoSign;
    for next in controls.iter().map(BigInt::sign) {
        if next != Sign::NoSign {
            if sign != Sign::NoSign && sign != next {
                return None;
            }
            sign = next;
        }
    }
    Some(sign)
}

fn halves(mut controls: Controls) -> [Controls; 2] {
    let mut left = from_fn(|_| BigInt::ZERO);
    let mut right = from_fn(|_| BigInt::ZERO);
    // de Casteljau at 1/2. At each level omit the division by 2,
    // then align all child controls to 2^6 times the parent denominator.
    for (level, (lo, hi)) in left.iter_mut().zip(right.iter_mut().rev()).enumerate() {
        let remaining = DEGREE - level;
        *lo = &controls[0] << remaining;
        *hi = &controls[remaining] << remaining;
        for i in 0..remaining {
            controls[i] = &controls[i] + &controls[i + 1];
        }
    }
    [left, right]
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct OppositeDuration {
    pub(super) lower: u16,
    pub(super) upper: u16,
}

impl OppositeDuration {
    const ZERO: Self = Self { lower: 0, upper: 0 };

    pub(super) fn bound(candidate: &TimePolynomial, control: &TimePolynomial) -> Self {
        if candidate == control {
            return Self::ZERO;
        }
        Self::subinterval([candidate, control].map(bernstein_controls), TIME_BINS)
    }

    fn subinterval([a, b]: [Controls; 2], width: u16) -> Self {
        match [interior_sign(&a), interior_sign(&b)] {
            [Some(Sign::NoSign), _] | [_, Some(Sign::NoSign)] => Self::ZERO,
            [Some(a), Some(b)] if a == b => Self::ZERO,
            [Some(_), Some(_)] => Self {
                lower: width,
                upper: width,
            },
            _ if width == 1 => Self {
                lower: 0,
                upper: width,
            },
            _ => {
                let [a_left, a_right] = halves(a);
                let [b_left, b_right] = halves(b);
                let left = Self::subinterval([a_left, b_left], width / 2);
                let right = Self::subinterval([a_right, b_right], width / 2);
                Self {
                    lower: left.lower + right.lower,
                    upper: left.upper + right.upper,
                }
            }
        }
    }
}

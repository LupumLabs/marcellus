use super::{PatchTraction3Error, RationalTurn3, Stokes3Budget, TurnSpan3, geometry::Ratio};
use crate::free_surface::phase::{self, TurnCoordinate};

pub(super) const SCALE: i128 = 1_i128 << 48;
const ROOT_LO: i128 = 398_065_729_532_860;
// PI_LO/2^48 < pi < (PI_LO+1)/2^48. Directed endpoint division retains
// this uncertainty, including when the sine difference is negative.
pub(super) const PI_LO: i128 = 884_279_719_003_555;

/// Closed signed Q48 endpoints for an unnormalized real kernel weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PatchWeight3 {
    pub(super) lower: i64,
    pub(super) upper: i64,
}
impl PatchWeight3 {
    pub fn lower_q48(self) -> i64 {
        self.lower
    }
    pub fn upper_q48(self) -> i64 {
        self.upper
    }
}

pub(super) fn ceil(n: i128, d: i128) -> i128 {
    -(-n).div_euclid(d)
}
pub(super) fn quotient(n: i128, lower_d: i128, upper_d: i128, upper: bool) -> i128 {
    let d = if (n >= 0) == upper { lower_d } else { upper_d };
    if upper { ceil(n, d) } else { n.div_euclid(d) }
}
fn plain(lower: i64, upper: i64) -> PatchWeight3 {
    // ROOT_LO/2^48 < sqrt(2) < (ROOT_LO+1)/2^48. The one-unit pad
    // covers 2*pi*2^-64 in Q48 units after rational phase conversion.
    let lower = quotient(i128::from(lower) * SCALE, ROOT_LO, ROOT_LO + 1, false) - 1;
    let upper = quotient(i128::from(upper) * SCALE, ROOT_LO, ROOT_LO + 1, true) + 1;
    PatchWeight3 {
        lower: lower.max(-SCALE) as i64,
        upper: upper.min(SCALE) as i64,
    }
}
pub(super) fn trig(phase: Ratio) -> Result<[PatchWeight3; 2], PatchTraction3Error> {
    let four = phase
        .n
        .checked_mul(4)
        .ok_or(PatchTraction3Error::Capacity)?;
    if four.is_multiple_of(phase.d) {
        let [c, s] = match four / phase.d {
            0 => [SCALE, 0],
            1 => [0, SCALE],
            2 => [-SCALE, 0],
            _ => [0, -SCALE],
        };
        return Ok([
            PatchWeight3 {
                lower: c as i64,
                upper: c as i64,
            },
            PatchWeight3 {
                lower: s as i64,
                upper: s as i64,
            },
        ]);
    }
    let returned = phase::evaluate(
        [1, 0],
        [
            TurnCoordinate::from_word(phase.dyadic()?),
            TurnCoordinate::from_word(0),
        ],
    );
    Ok([
        plain(returned.cosine().lower_q48(), returned.cosine().upper_q48()),
        plain(returned.sine().lower_q48(), returned.sine().upper_q48()),
    ])
}

pub(super) struct WeightWork<'b> {
    pub budget: &'b mut Stokes3Budget,
    pub modes: u64,
    pub calls: u64,
}

fn point_mode(
    relative: Ratio,
    mode: usize,
    work: &mut WeightWork<'_>,
) -> Result<PatchWeight3, PatchTraction3Error> {
    work.budget.charge(1)?;
    work.modes += 1;
    work.budget.charge(1)?;
    work.calls += 1;
    Ok(trig(relative.mode(mode))?[0])
}

pub(super) fn point(
    count: usize,
    index: usize,
    offset: u8,
    plane: RationalTurn3,
    work: &mut WeightWork<'_>,
) -> Result<PatchWeight3, PatchTraction3Error> {
    let relative = Ratio::turn(plane).relative(index, count, offset)?;
    let mut lower = SCALE;
    let mut upper = SCALE;
    let mut m = 1;
    let mut status = Ok(());
    while m <= (count - 1) / 2 {
        let c = match point_mode(relative, m, work) {
            Ok(c) => c,
            Err(error) => {
                status = Err(error);
                break;
            }
        };
        lower += 2 * i128::from(c.lower);
        upper += 2 * i128::from(c.upper);
        m += 1;
    }
    status?;
    Ok(PatchWeight3 {
        lower: lower.div_euclid(count as i128).max(-SCALE) as i64,
        upper: ceil(upper, count as i128).min(SCALE) as i64,
    })
}

pub(super) fn integral(
    count: usize,
    index: usize,
    offset: u8,
    start: RationalTurn3,
    span: TurnSpan3,
    work: &mut WeightWork<'_>,
) -> Result<PatchWeight3, PatchTraction3Error> {
    let numerator = i128::from(span.numerator()) * SCALE;
    let denominator = i128::from(span.denominator());
    let mut lower = numerator.div_euclid(denominator);
    let mut upper = ceil(numerator, denominator);
    if !span.is_full() {
        let begin = Ratio::turn(start).relative(index, count, offset)?;
        let end = Ratio::end(start, span)?.relative(index, count, offset)?;
        let mut m = 1;
        while m <= (count - 1) / 2 {
            work.budget.charge(1)?;
            work.modes += 1;
            // A whole number of periods has exactly zero endpoint difference.
            if !(m as u128 * u128::from(span.numerator()))
                .is_multiple_of(u128::from(span.denominator()))
            {
                work.budget.charge(2)?;
                work.calls += 2;
                let first = trig(begin.mode(m))?[1];
                let last = trig(end.mode(m))?[1];
                let lo = i128::from(last.lower) - i128::from(first.upper);
                let hi = i128::from(last.upper) - i128::from(first.lower);
                lower += quotient(
                    lo * SCALE,
                    PI_LO * m as i128,
                    (PI_LO + 1) * m as i128,
                    false,
                );
                upper += quotient(hi * SCALE, PI_LO * m as i128, (PI_LO + 1) * m as i128, true);
            }
            m += 1;
        }
    }
    let bound = ceil(numerator, denominator);
    Ok(PatchWeight3 {
        lower: lower.div_euclid(count as i128).max(-bound) as i64,
        upper: ceil(upper, count as i128).min(bound) as i64,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational as R;

    #[test]
    fn point_preserves_debit_and_counter_order() {
        let plane = RationalTurn3::new(0, 1).unwrap();
        for (credits, modes, calls, succeeds) in
            [(0, 7, 11, false), (1, 8, 11, false), (2, 8, 12, true)]
        {
            let mut budget = Stokes3Budget::new(credits);
            let mut work = WeightWork {
                budget: &mut budget,
                modes: 7,
                calls: 11,
            };
            match point(3, 1, 1, plane, &mut work) {
                Ok(weight) => {
                    assert!(succeeds);
                    assert!(3 * i128::from(weight.lower) <= -SCALE);
                    assert!(3 * i128::from(weight.upper) >= -SCALE);
                }
                Err(PatchTraction3Error::Stokes(crate::cartesian::stokes3::Stokes3Error::Work)) => {
                    assert!(!succeeds);
                }
                Err(error) => panic!("unexpected point refusal: {error:?}"),
            }
            assert_eq!(
                (work.budget.remaining(), work.modes, work.calls),
                (0, modes, calls)
            );
        }
    }

    #[test]
    fn patch_normalization_constants_have_strict_integer_and_machin_bounds() {
        const {
            assert!(ROOT_LO * ROOT_LO < 2 * SCALE * SCALE);
            assert!(2 * SCALE * SCALE < (ROOT_LO + 1) * (ROOT_LO + 1));
        }
        fn atan(n: i64) -> (R, R) {
            let mut sum = R::from_integer(0.into());
            let mut power = BigInt::from(n);
            for k in 0..32 {
                sum += R::new(
                    BigInt::from(if k % 2 == 0 { 1 } else { -1 }),
                    BigInt::from(2 * k + 1) * &power,
                );
                power *= n * n;
            }
            let pad = R::new(1.into(), BigInt::from(65) * power);
            (sum.clone() - &pad, sum + pad)
        }
        let (a, b) = atan(5);
        let (c, d) = atan(239);
        let low = a * R::from_integer(16.into()) - d * R::from_integer(4.into());
        let high = b * R::from_integer(16.into()) - c * R::from_integer(4.into());
        assert!(R::new(PI_LO.into(), SCALE.into()) < low);
        assert!(high < R::new((PI_LO + 1).into(), SCALE.into()));
    }
}

//! Closed fixed-point enclosures for the time-cell replay.
//! Products of two i64 endpoints fit i128. A failed narrowing aborts the test.

use std::ops::{Add, Div, Mul, Sub};

pub(super) const SCALE: i64 = 100_000_000_000_000;

#[derive(Clone, Copy, Debug)]
pub(super) struct Interval {
    lo: i64,
    hi: i64,
}

fn narrow(value: i128) -> i64 {
    value
        .try_into()
        .expect("enclosure exceeds fixed-point range")
}

impl Interval {
    pub(super) const ZERO: Self = Self::point(0);
    pub(super) const ONE: Self = Self::point(SCALE);

    pub(super) const fn point(ticks: i64) -> Self {
        Self {
            lo: ticks,
            hi: ticks,
        }
    }

    pub(super) fn integer(value: i64) -> Self {
        Self::point(value.checked_mul(SCALE).unwrap())
    }

    pub(super) fn hull(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    pub(super) fn upper(self) -> i64 {
        self.hi
    }

    // Only used to propose exact nodes of the piecewise linear trials.
    pub(super) fn midpoint(self) -> Self {
        Self::point(self.lo.midpoint(self.hi))
    }

    fn quotient(num: i128, den: i128) -> Self {
        assert!(den > 0);
        let lo = num.div_euclid(den);
        Self {
            lo: narrow(lo),
            hi: narrow(lo + i128::from(num.rem_euclid(den) != 0)),
        }
    }

    fn corners(self, rhs: Self, f: impl Fn(i128, i128) -> Self) -> Self {
        let at = |a: i64, b: i64| f(a.into(), b.into());
        at(self.lo, rhs.lo)
            .hull(at(self.lo, rhs.hi))
            .hull(at(self.hi, rhs.lo))
            .hull(at(self.hi, rhs.hi))
    }

    pub(super) fn square(self) -> Self {
        let sq = |a: i64| Self::quotient(i128::from(a).pow(2), SCALE.into());
        let ends = sq(self.lo).hull(sq(self.hi));
        if self.lo <= 0 && self.hi >= 0 {
            ends.hull(Self::ZERO)
        } else {
            ends
        }
    }

    /// Alternating Taylor sums of consecutive orders bracket exp(−t)
    /// throughout [0,1]. Horner evaluation also encloses interval inputs.
    pub(super) fn decay(self) -> Self {
        assert!(self.lo >= 0 && self.hi <= SCALE);
        let sum = |n| {
            (1..=n).rev().fold(Self::ONE, |acc, j| {
                Self::ONE - self * acc / Self::integer(j)
            })
        };
        sum(14).hull(sum(15))
    }
}

impl Add for Interval {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.checked_add(rhs.lo).unwrap(),
            hi: self.hi.checked_add(rhs.hi).unwrap(),
        }
    }
}

impl Sub for Interval {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.checked_sub(rhs.hi).unwrap(),
            hi: self.hi.checked_sub(rhs.lo).unwrap(),
        }
    }
}

impl Mul for Interval {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.corners(rhs, |x, y| Self::quotient(x * y, SCALE.into()))
    }
}

impl Div for Interval {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(rhs.lo > 0);
        self.corners(rhs, |x, y| Self::quotient(x * i128::from(SCALE), y))
    }
}

use proptest::prelude::*;

proptest! {
    #[test]
    fn enclosure_contains_exact_corner_arithmetic(
        a in -2*SCALE..2*SCALE, b in -2*SCALE..2*SCALE,
        c in SCALE/10..3*SCALE, d in SCALE/10..3*SCALE,
    ) {
        let x = Interval::point(a).hull(Interval::point(b));
        let y = Interval::point(c).hull(Interval::point(d));
        let contains = |v: Interval, n: i128, den: i128| {
            i128::from(v.lo)*den <= n && n <= i128::from(v.hi)*den
        };
        let scale = i128::from(SCALE);
        for i in [a, b].map(i128::from) {
            prop_assert!(contains(x.square(), i*i, scale));
            for j in [c, d].map(i128::from) {
                prop_assert!(contains(x*y, i*j, scale));
                prop_assert!(contains(x/y, i*scale, j));
                prop_assert!(contains(x-y, i-j, 1));
                prop_assert!(contains(x+y, i+j, 1));
            }
        }
    }
}

#[test]
fn square_crosses_zero_and_decay_includes_the_peak() {
    let both = Interval::point(-SCALE).hull(Interval::ONE);
    assert_eq!(both.square().lo, 0);
    let peak = Interval::point(64_829_497_290_000).hull(Interval::point(64_829_497_291_000));
    let decay = peak.decay();
    assert!(decay.lo <= 52_293_663_821_004 && 52_293_663_821_005 <= decay.hi);
    assert_eq!(Interval::ZERO.decay().lo, SCALE);
    assert_eq!(Interval::ZERO.decay().hi, SCALE);
}

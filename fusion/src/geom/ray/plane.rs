//! An oriented plane along a ray is d*t - n. Retain the original
//! dyadic terms so an arbitrarily close pair of crossings can still
//! be ordered before conversion to binary64 distances.

use super::super::vector::divide;
use core::cmp::Ordering;
use hce::ExactSum64;

#[derive(Clone, Copy)]
pub(super) enum Limit {
    Before,
    After,
}

#[derive(Clone, Copy)]
pub(super) struct Equation {
    n: [f64; 3],
    d: [f64; 2],
}

impl Equation {
    pub(super) const fn new(n: [f64; 3], d: [f64; 2]) -> Self {
        Self { n, d }
    }

    fn slope(self) -> f64 {
        self.d[0] + self.d[1]
    }

    pub(super) fn crossing(self) -> Option<Time> {
        let d = self.slope();
        if d > 0. {
            Some(Time(self))
        } else if d < 0. {
            Some(Time(Self::new(self.n.map(|x| -x), self.d.map(|x| -x))))
        } else {
            None
        }
    }

    // The exact cross product has twelve terms. Each operand is a
    // binary32 value or an integer bounded by the grid vertex ceiling.
    fn determinant(self, other: Self) -> ExactSum64 {
        let mut total = ExactSum64::ZERO;
        for a in self.n {
            for b in other.d {
                if a != 0. && b != 0. {
                    total.add_product(a, b).expect("bounded plane product");
                }
            }
        }
        for a in other.n {
            for b in self.d {
                if a != 0. && b != 0. {
                    total.sub_product(a, b).expect("bounded plane product");
                }
            }
        }
        total
    }

    fn compare(self, other: Self) -> Ordering {
        let numerator = |e: Self| (e.n[0] + e.n[1]) + e.n[2];
        let quick = numerator(self) * other.slope() - numerator(other) * self.slope();
        let bound = |a: Self, b: Self| {
            let n = a.n[0].abs() + a.n[1].abs() + a.n[2].abs();
            n * (b.d[0].abs() + b.d[1].abs())
        };
        let tolerance = 16. * f64::EPSILON * (bound(self, other) + bound(other, self));
        let difference = if quick.abs() > tolerance {
            quick
        } else {
            self.determinant(other).to_f64()
        };
        if difference < 0. {
            Ordering::Less
        } else if difference > 0. {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }

    pub(super) fn side(self, t: Time, limit: Limit) -> Ordering {
        t.0.compare(self).then_with(|| {
            // Signed zeros remain ties from either side.
            let slope = self.slope().partial_cmp(&0.).expect("finite direction");
            match limit {
                Limit::Before => slope.reverse(),
                Limit::After => slope,
            }
        })
    }

    pub(super) fn value(self, t: Time) -> f64 {
        // A tiny component may round out of the slope but still change
        // the nearest weight. Keep both terms until the final division.
        divide(t.0.determinant(self), &t.0.d).expect("bounded barycentric ratio")
    }
}

// Every time has a strictly positive denominator.
#[derive(Clone, Copy)]
pub(super) struct Time(Equation);

impl Time {
    pub(super) const ZERO: Self = Self(Equation::new([0.; 3], [1., 0.]));

    pub(super) fn distance_from(self, start: Self) -> f64 {
        // Products of the original binary32 terms are exact in binary64.
        let [a, b] = self.0.d;
        let [c, d] = start.0.d;
        divide(self.0.determinant(start.0), &[a * c, a * d, b * c, b * d])
            .expect("bounded time interval")
    }
}

impl PartialEq for Time {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for Time {}
impl PartialOrd for Time {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Time {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.compare(other.0)
    }
}

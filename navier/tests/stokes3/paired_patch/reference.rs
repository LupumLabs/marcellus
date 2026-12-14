//! Verbatim outward cell boxes and one Euclidean ball, with no added padding.
//! fixture ad2f98e6...; certificate_N3_20 b94a2ce6..., candidate44f2be2d... .
use super::oracle;
use num_bigint::BigInt;
use num_rational::BigRational as R;
use oracle::r;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Age {
    Comparison,
    HeldOut,
}
impl Age {
    pub(super) fn index(self) -> usize {
        match self {
            Self::Comparison => 0,
            Self::HeldOut => 1,
        }
    }
    pub(super) fn step(self) -> u64 {
        match self {
            Self::Comparison => 8,
            Self::HeldOut => 12,
        }
    }
    pub(super) fn time(self) -> f64 {
        self.step() as f64 / 128.0
    }
    pub(super) fn cell(self) -> usize {
        match self {
            Self::Comparison => 6,
            Self::HeldOut => 9,
        }
    }
}
const FINITE: [[[[&str; 2]; 3]; 3]; 2] = [
    [
        [
            ["-0.036858946485150868", "-0.036761751107916163"],
            ["0.000262271251252218", "0.000297340959607893"],
            ["0.000995822302308679", "0.001140026982951034"],
        ],
        [
            ["0.000381699573976061", "0.000436340135589329"],
            ["0.035686556555083773", "0.035699254379311952"],
            ["0.000439758416796148", "0.000508810412865183"],
        ],
        [
            ["0.000063895283264969", "0.000072873165273547"],
            ["0.000447833994052944", "0.000521476648949507"],
            ["0.017536234190753525", "0.017578619696764895"],
        ],
    ],
    [
        [
            ["-0.036579134107886070", "-0.036493305281554269"],
            ["0.000361185959849757", "0.000390175742178420"],
            ["0.001411819935274801", "0.001539830046352903"],
        ],
        [
            ["0.000538920557267357", "0.000587057856656724"],
            ["0.035720073154301439", "0.035728282696822926"],
            ["0.000643380735595158", "0.000708920713123428"],
        ],
        [
            ["0.000089360071686435", "0.000096865371464841"],
            ["0.000667687587419976", "0.000740213556266929"],
            ["0.017653743516343746", "0.017686589923902115"],
        ],
    ],
];
const BALL: [[&str; 3]; 2] = [
    ["0.000261455858", "0.000174303906", "0.000104582344"],
    ["0.000741737640", "0.000494491760", "0.000296695056"],
];

fn decimal(value: &str) -> R {
    let (whole, fraction) = value.split_once('.').unwrap();
    R::new(
        BigInt::parse_bytes(format!("{whole}{fraction}").as_bytes(), 10).unwrap(),
        BigInt::from(10).pow(fraction.len() as u32),
    )
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Decision {
    Meets,
    Misses,
    ValidWide,
}
pub(super) struct Target {
    pub(super) finite: [(R, R); 3],
    pub(super) ball: R,
    pub(super) stationary: [(R, R); 3],
}
pub(super) fn target(age: Age, axis: usize) -> Target {
    oracle::assert_fixture();
    let time = R::from_float(age.time()).unwrap();
    let (left, right) = match age {
        Age::Comparison => (r(3, 50), r(7, 100)),
        Age::HeldOut => (r(9, 100), r(1, 10)),
    };
    assert!(left <= time && time <= right);
    let linear = oracle::physical(
        axis,
        false,
        r(7, 20),
        [r(9, 10), r(22, 25)],
        [r(4, 15), r(6, 25)],
    );
    let stationary = linear.map(|x| x.bounds());
    let finite = std::array::from_fn(|j| {
        let [lo, hi] = FINITE[age.index()][axis][j];
        (
            &stationary[j].0 + decimal(lo),
            &stationary[j].1 + decimal(hi),
        )
    });
    Target {
        finite,
        ball: decimal(BALL[age.index()][axis]),
        stationary,
    }
}
pub(super) fn distance(actual: [f64; 3], finite: &[(R, R); 3]) -> (R, R) {
    let mut lower = r(0, 1);
    let mut upper = r(0, 1);
    for (word, (lo, hi)) in actual.into_iter().zip(finite) {
        let x = R::from_float(word).unwrap();
        let nearest = if &x < lo {
            lo - &x
        } else if &x > hi {
            &x - hi
        } else {
            r(0, 1)
        };
        let a = &x - lo;
        let b = hi - &x;
        lower += &nearest * &nearest;
        upper += (&a * &a).max(&b * &b);
    }
    (lower, upper)
}
pub(super) fn decision(actual: [f64; 3], target: &Target) -> Decision {
    decision_for(actual, &target.finite, &target.ball)
}
pub(super) fn decision_for(actual: [f64; 3], finite: &[(R, R); 3], ball: &R) -> Decision {
    let (lo, hi) = distance(actual, finite);
    let allowance = r(1, 500) - ball;
    if allowance >= r(0, 1) && hi <= &allowance * &allowance {
        Decision::Meets
    } else {
        let bound = r(1, 500) + ball;
        if lo > &bound * &bound {
            Decision::Misses
        } else {
            Decision::ValidWide
        }
    }
}
// Both candidates face the SAME admitted target. The ball is not duplicated.
pub(super) fn closer(raw: [f64; 3], paired: [f64; 3], target: &Target) -> bool {
    let d: [R; 3] =
        std::array::from_fn(|i| R::from_float(raw[i]).unwrap() - R::from_float(paired[i]).unwrap());
    let mut l = r(0, 1);
    let mut norm = r(0, 1);
    for i in 0..3 {
        let sum = R::from_float(raw[i]).unwrap() + R::from_float(paired[i]).unwrap();
        l += &d[i] * sum;
        l -= r(2, 1) * (&d[i] * &target.finite[i].0).max(&d[i] * &target.finite[i].1);
        norm += &d[i] * &d[i];
    }
    l > r(0, 1) && &l * &l > r(4, 1) * &target.ball * &target.ball * norm
}
pub(super) fn signed(actual: f64, range: &(R, R)) -> (R, R) {
    let x = R::from_float(actual).unwrap();
    (&x - &range.1, x - &range.0)
}

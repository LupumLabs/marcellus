use super::kernel::{
    Ratio, Stage, at_most, ceil_sqrt, floor_sqrt, independent, joint, moment_stage, square_at_most,
    verdict,
};
use super::*;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

const ACCEPT: ExposureVerdict = ExposureVerdict::Accept;
const VIOLATION: ExposureVerdict = ExposureVerdict::Violation;
const UNRESOLVED: ExposureVerdict = ExposureVerdict::Unresolved;
const TOP: i64 = EXPOSURE_COVARIANCE_WORD_LIMIT - 1;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn dyadic(n: i128, bits: u32) -> Q {
    Q::new(n.into(), BigInt::from(1) << bits)
}

fn word(value: &Q) -> i64 {
    i64::try_from(value.to_integer()).unwrap()
}

/// Outward grid enclosure `[floor(x 2^q), ceil(x 2^q)]`.
fn grid(x: &Q, bits: u32) -> [i64; 2] {
    let scaled = x * Q::from_integer(BigInt::from(1) << bits);
    [word(&scaled.floor()), word(&scaled.ceil())]
}

fn absolute(x: &Q) -> Q {
    if *x < Q::from_integer(0.into()) {
        -x
    } else {
        x.clone()
    }
}

/// A weighted finite probability space carrying `r` and `s`.
#[derive(Clone, Debug)]
struct Source {
    weight: Vec<Q>,
    r: Vec<Q>,
    s: Vec<Q>,
}

impl Source {
    fn new(weights: &[i64], r: Vec<Q>, s: Vec<Q>) -> Self {
        let total: i64 = weights.iter().sum();
        let weight = weights.iter().map(|&w| q(w, total)).collect();
        Self { weight, r, s }
    }

    fn uniform(r: &[Q], s: &[Q]) -> Self {
        Self::new(&vec![1; r.len()], r.to_vec(), s.to_vec())
    }

    fn mean(&self, f: impl Fn(usize) -> Q) -> Q {
        (0..self.weight.len()).map(|i| &self.weight[i] * f(i)).sum()
    }

    fn variance(&self, f: impl Fn(usize) -> Q) -> Q {
        let centre = self.mean(&f);
        self.mean(|i| {
            let d = f(i) - &centre;
            &d * &d
        })
    }

    /// `[E r, E s, E[rs], E[s^2], v]`.
    fn moments(&self) -> [Q; 5] {
        [
            self.mean(|i| self.r[i].clone()),
            self.mean(|i| self.s[i].clone()),
            self.mean(|i| &self.r[i] * &self.s[i]),
            self.mean(|i| &self.s[i] * &self.s[i]),
            self.variance(|i| self.r[i].clone()),
        ]
    }

    /// `V(r + s) - V(r)`, independently of the `2m + t` form.
    fn correction(&self) -> Q {
        self.variance(|i| &self.r[i] + &self.s[i]) - self.variance(|i| self.r[i].clone())
    }

    fn omitted_variance(&self) -> Q {
        self.variance(|i| self.s[i].clone())
    }

    fn evidence(&self, bits: u32, slack: [i64; 5], with_variance: bool) -> ExposureEvidence {
        let [a, b, c, d, v] = self.moments();
        let widened = |x: &Q, k: usize| {
            let [lower, upper] = grid(x, bits);
            [lower - slack[k], upper + slack[k]]
        };
        let variance = with_variance.then(|| grid(&v, bits)[1] + slack[4]);
        moments(
            bits,
            widened(&a, 0),
            widened(&b, 1),
            widened(&c, 2),
            widened(&d, 3),
            variance,
        )
    }
}

fn values(atoms: &[(i64, i64)]) -> Vec<Q> {
    atoms.iter().map(|&(n, d)| q(n, d)).collect()
}

fn parameters() -> Parameters {
    Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.7]).unwrap()
}

fn cell(steps: u64) -> ExposureCellWords {
    ExposureCellWords {
        steps,
        start: 0,
        duration: 1.0_f64.to_bits(),
        stage_times: [1.0_f64.to_bits(); 2],
        stages: 1,
        source_height: [[0; 2]; MODES],
        stage_height: [[[0; 2]; MODES]; 2],
    }
}

// The kernel compares words, so its tests build a lineage from words; the
// public constructor admits committed cells only.
fn identity() -> ExposureIdentity {
    let rectangle =
        ExposureRectangle::new([TurnCoordinate::from_word(0); 2], [EXPOSURE_TURN_Q64; 2]).unwrap();
    let lineage = ExposureLineage {
        parameters: parameters(),
        cells: Box::new([cell(1)]),
    };
    ExposureIdentity::new(
        lineage,
        HorizontalObservationMask::new([true, false, false]),
        rectangle,
        [
            CellLocalTime::new(0.0).unwrap(),
            CellLocalTime::new(1.0).unwrap(),
        ],
        [1.0_f64.to_bits(), 0],
    )
    .unwrap()
}

fn moments(
    bits: u32,
    retained_mean: [i64; 2],
    omitted_mean: [i64; 2],
    cross: [i64; 2],
    omitted_square: [i64; 2],
    variance: Option<i64>,
) -> ExposureEvidence {
    ExposureEvidence::Moments(
        MomentEvidence::new(
            bits,
            retained_mean,
            omitted_mean,
            cross,
            omitted_square,
            variance,
        )
        .unwrap(),
    )
}

fn ball(bits: u32, variance: i64, radius_square: i64) -> ExposureEvidence {
    ExposureEvidence::Ball(BallEvidence::new(bits, variance, radius_square).unwrap())
}

fn scale_of(evidence: &ExposureEvidence) -> u32 {
    match evidence {
        ExposureEvidence::Moments(e) => e.fractional_bits(),
        ExposureEvidence::Ball(e) => e.fractional_bits(),
    }
}

/// Interval and verdict of a claim and witness on the same fixed identity.
fn decide(
    evidence: ExposureEvidence,
    tolerance: i64,
) -> Result<([i128; 2], ExposureVerdict), ExposureRefusal> {
    let tolerance = ExposureTolerance::new(tolerance, scale_of(&evidence)).unwrap();
    let claim = ExposureClaim::new(identity(), tolerance);
    let witness = ExposureWitness::new(identity(), evidence);
    let decision = claim.decide(&witness)?;
    let interval = decision.interval();
    Ok(([interval.lower(), interval.upper()], decision.verdict()))
}

fn outcome(evidence: ExposureEvidence, tolerance: i64) -> ([i128; 2], ExposureVerdict) {
    decide(evidence, tolerance).unwrap()
}

fn encloses(bounds: [i128; 2], bits: u32, x: &Q) -> bool {
    dyadic(bounds[0], bits) <= *x && *x <= dyadic(bounds[1], bits)
}

/// Independent integer square root for the references.
fn root(x: i128) -> i128 {
    let mut r = (x as f64).sqrt() as i128;
    while r * r > x {
        r -= 1;
    }
    while (r + 1) * (r + 1) <= x {
        r += 1;
    }
    r
}

#[test]
fn square_roots_bracket_their_argument() {
    for x in 0..5000 {
        let r = floor_sqrt(x);
        assert!(r * r <= x && x < (r + 1) * (r + 1));
        let c = ceil_sqrt(x);
        assert!((c - 1) * (c - 1) < x || c == 0);
        assert!(x <= c * c);
    }
    let top = (1_i128 << 126) - 1;
    assert_eq!(floor_sqrt(top), (1 << 63) - 1);
    assert_eq!(ceil_sqrt(top), 1 << 63);
    let square = ((1_i128 << 63) - 1) * ((1_i128 << 63) - 1);
    assert_eq!(floor_sqrt(square), (1 << 63) - 1);
    assert_eq!(ceil_sqrt(square), (1 << 63) - 1);
    assert_eq!(floor_sqrt(square - 1), (1 << 63) - 2);
}

#[test]
fn ball_accepts_exactly_under_the_square_free_rule() {
    // H15: Accept iff eps >= B^2 and 4 v B^2 <= (eps - B^2)^2; never Violation.
    for v in 0..=12 {
        for radius_square in 0..=12 {
            for eps in 0..=48 {
                let (bounds, found) = outcome(ball(0, v, radius_square), eps);
                let gap = i128::from(eps - radius_square);
                let rule = gap >= 0 && 4 * i128::from(v * radius_square) <= gap * gap;
                assert_eq!(found == ACCEPT, rule, "v={v} B^2={radius_square} eps={eps}");
                assert_ne!(found, VIOLATION);
                assert!(bounds[0] <= 0 && 0 <= bounds[1]);
            }
        }
    }
}

// ---- Arithmetic shortcuts with exact wrong verdicts ----

#[test]
fn nearest_rounding_of_the_omitted_square_never_accepts() {
    // s = (9/32, -9/32): t = 81/1024 > 1/16, a violation.
    let source = Source::uniform(&values(&[(0, 1), (0, 1)]), &values(&[(9, 32), (-9, 32)]));
    assert_eq!(source.correction(), q(81, 1024));
    let coarse = source.evidence(4, [0; 5], true);
    assert_eq!(outcome(coarse, 1), ([1, 2], UNRESOLVED));
    // The nearest word on the 1/16 grid would accept.
    let nearest = moments(4, [0, 0], [0, 0], [0, 0], [1, 1], Some(0));
    assert_eq!(outcome(nearest, 1).1, ACCEPT);
    let fine = source.evidence(10, [0; 5], true);
    assert_eq!(outcome(fine, 64), ([81, 81], VIOLATION));
}

#[test]
fn truncating_division_would_accept_a_violation() {
    // s - E s = -(17/256)(r - E r): m = -17/256 over 2^8 rounds to -2/16, not -1/16.
    let source = Source::uniform(
        &values(&[(-15, 16), (17, 16)]),
        &values(&[(33, 256), (-1, 256)]),
    );
    assert_eq!(source.correction(), q(-8415, 65536));
    assert!(source.correction() < q(-1, 8));
    let evidence = source.evidence(4, [0; 5], true);
    let ExposureEvidence::Moments(words) = evidence else {
        unreachable!()
    };
    assert_eq!(words.cross(), [-1, -1]);
    assert_eq!(moment_stage(&words).unwrap().m, [-2, -1]);
    let (bounds, found) = outcome(evidence, 2);
    assert_eq!((bounds, found), ([-4, -1], UNRESOLVED));
    assert!(encloses(bounds, 4, &source.correction()));
    let truncated = joint(
        &Stage {
            m: [-1, -1],
            t: [0, 1],
        },
        16,
    )
    .unwrap();
    assert_eq!(verdict(truncated[0], truncated[1], 2), ACCEPT);
}

#[test]
fn upper_squares_keep_the_sign_of_the_gap() {
    // v = 1/4, m in [1, 2], t = 4, eps = 1; s = 4 r gives DeltaV = 6.
    let source = Source::uniform(&values(&[(-1, 2), (1, 2)]), &values(&[(-2, 1), (2, 1)]));
    assert_eq!(source.correction(), q(6, 1));
    let evidence = moments(2, [0, 0], [0, 0], [4, 8], [16, 16], Some(1));
    let (bounds, found) = outcome(evidence, 4);
    assert_eq!((bounds, found), ([24, 24], VIOLATION));
    // Without the sign of eps - t the squared test would pass: 4 v t <= (eps - t)^2.
    assert!(4 * 16 <= (4_i64 - 16).pow(2));
}

#[test]
fn lower_squares_keep_the_sign_of_the_gap() {
    // v = t = 1/16, eps = 1: L = t - 2 sqrt(v t) = -1/16, not a violation.
    let source = Source::uniform(&values(&[(-1, 4), (1, 4)]), &values(&[(1, 4), (-1, 4)]));
    assert_eq!(source.correction(), q(-1, 16));
    let evidence = moments(4, [0, 0], [0, 0], [-4, 0], [1, 1], Some(1));
    let (bounds, found) = outcome(evidence, 16);
    assert_eq!((bounds, found), ([-1, 1], ACCEPT));
    assert!(encloses(bounds, 4, &source.correction()));
    // Squares without the sign of t - eps would claim L > eps: (t - eps)^2 > 4 v t.
    assert!((1_i64 - 16).pow(2) > 4);
}

#[test]
fn dropped_mean_product_hides_a_violation() {
    // r = (1, 0), s = (0, 1/2): DeltaV = -3/16 at eps = 1/8.
    let source = Source::uniform(&values(&[(1, 1), (0, 1)]), &values(&[(0, 1), (1, 2)]));
    assert_eq!(source.correction(), q(-3, 16));
    let evidence = source.evidence(4, [0; 5], true);
    assert_eq!(outcome(evidence, 2), ([-3, -3], VIOLATION));
    let ExposureEvidence::Moments(words) = evidence else {
        unreachable!()
    };
    let without = independent(&Stage {
        m: [0, 0],
        t: moment_stage(&words).unwrap().t,
    });
    assert_eq!(verdict(without[0], without[1], 2), ACCEPT);
}

#[test]
fn dropped_mean_square_invents_a_violation() {
    // s = 1 is constant: DeltaV = 0, while E[s^2] alone gives 1.
    let source = Source::uniform(&values(&[(1, 1), (1, 1)]), &values(&[(1, 1), (1, 1)]));
    assert_eq!(source.correction(), q(0, 1));
    let evidence = source.evidence(1, [0; 5], true);
    assert_eq!(outcome(evidence, 1), ([0, 0], ACCEPT));
    let without = independent(&Stage {
        m: [0, 0],
        t: [2, 2],
    });
    assert_eq!(verdict(without[0], without[1], 1), VIOLATION);
}

// ---- Ladder fixtures ----

#[test]
fn s2_equal_variances_decide_both_ways() {
    // r = (0, 1), s = +-(0, 1): v = t = 1/4 but DeltaV in {3/4, -1/4} at eps = 1/2.
    for (sign, expected, correction) in [(1, VIOLATION, q(3, 4)), (-1, ACCEPT, q(-1, 4))] {
        let source = Source::uniform(&values(&[(0, 1), (1, 1)]), &values(&[(0, 1), (sign, 1)]));
        assert_eq!(source.correction(), correction);
        assert_eq!(source.omitted_variance(), q(1, 4));
        for with_variance in [false, true] {
            let (bounds, found) = outcome(source.evidence(2, [0; 5], with_variance), 2);
            assert_eq!(found, expected);
            assert!(encloses(bounds, 2, &correction));
        }
    }
}

#[test]
fn s5_ball_variants_give_no_false_verdict() {
    // v in [1/4, 1], B = 1/10, s = r / 10: DeltaV = 21/100 > 3/20. The v_lo upper
    // end 11/100 would accept; the ball cannot prove the violation.
    let source = Source::uniform(&values(&[(-1, 1), (1, 1)]), &values(&[(-1, 10), (1, 10)]));
    assert_eq!(source.correction(), q(21, 100));
    let radius_square = grid(&q(1, 100), 16)[1];
    let eps = grid(&q(3, 20), 16)[0];
    let (bounds, found) = outcome(ball(16, 1 << 16, radius_square), eps);
    assert_eq!(found, UNRESOLVED);
    assert!(encloses(bounds, 16, &source.correction()));
    // v = 1, B = 3: without the clamp at zero L would be 3 > eps = 2; s = -r gives -1.
    let source = Source::uniform(&values(&[(-1, 1), (1, 1)]), &values(&[(1, 1), (-1, 1)]));
    assert_eq!(source.correction(), q(-1, 1));
    assert_eq!(outcome(ball(0, 1, 9), 2), ([-1, 15], UNRESOLVED));
}

#[test]
fn s6_interval_evaluation_is_sound_but_not_the_hull() {
    // E s occurs twice: the hull over the box is [-1/16, 0], the naive range [-17/16, 15/16].
    let naive = moments(4, [16, 16], [-20, -12], [-25, -25], [34, 34], None);
    assert_eq!(outcome(naive, 2), ([-17, 15], UNRESOLVED));
    let source = Source::uniform(&values(&[(7, 12), (17, 12)]), &values(&[(-1, 2), (-2, 1)]));
    assert_eq!(source.correction(), q(-1, 16));
    assert!(encloses([-17, 15], 4, &source.correction()));
    // v, t in [1/4, 1], r = s = (-1, 1): a cut with v_lo or t_lo would accept DeltaV = 3 at eps = 2.
    let source = Source::uniform(&values(&[(-1, 1), (1, 1)]), &values(&[(-1, 1), (1, 1)]));
    assert_eq!(source.correction(), q(3, 1));
    let cut = moments(2, [0, 0], [0, 0], [-4, 4], [1, 4], Some(4));
    let (bounds, found) = outcome(cut, 8);
    assert_eq!((bounds[1], found), (12, UNRESOLVED));
    assert!(encloses(bounds, 2, &source.correction()));
    // An empty t after intersecting with [0, inf) refuses the witness.
    let empty = moments(2, [0, 0], [4, 4], [0, 0], [0, 3], None);
    assert_eq!(
        decide(empty, 0).unwrap_err(),
        ExposureRefusal::Inconsistent(ExposureInconsistency::OmittedVariance)
    );
}

#[test]
fn s7_joint_lower_bound_beats_independent_bounds() {
    // v = 1, m in [-1/2, 0], t in [0, 1/4], eps = 3/4: joint [-3/4, 1/4] accepts.
    let evidence = moments(2, [0, 0], [0, 0], [-2, 0], [0, 1], Some(4));
    assert_eq!(outcome(evidence, 3), ([-3, 1], ACCEPT));
    let ExposureEvidence::Moments(words) = evidence else {
        unreachable!()
    };
    let stage = moment_stage(&words).unwrap();
    let separate = independent(&stage);
    // The -v cut does not help: max(-1, -v) = -1.
    assert_eq!(separate, [-4, 1]);
    assert_eq!(verdict(separate[0], separate[1], 3), UNRESOLVED);
    // s = -r / 2 attains the joint lower end.
    let source = Source::uniform(&values(&[(-1, 1), (1, 1)]), &values(&[(1, 2), (-1, 2)]));
    assert_eq!(source.correction(), q(-3, 4));
}

#[test]
fn s11_equality_at_tolerance_and_reversed_intervals() {
    let point = |cross: i64, square: i64| {
        moments(4, [0, 0], [0, 0], [cross, cross], [square, square], None)
    };
    assert_eq!(outcome(point(0, 5), 5), ([5, 5], ACCEPT));
    assert_eq!(outcome(point(0, 5), 4).1, VIOLATION);
    // m = -1/4 and t = 1/8, realized by s = -r/2 with v = 1/2.
    assert_eq!(outcome(point(-4, 2), 6), ([-6, -6], ACCEPT));
    assert_eq!(outcome(point(-4, 2), 5).1, VIOLATION);
    assert_eq!(outcome(point(0, 0), 0), ([0, 0], ACCEPT));
    assert_eq!(
        MomentEvidence::new(4, [0, 0], [0, 0], [1, 0], [0, 0], None).unwrap_err(),
        ExposureRefusal::Malformed(ExposureWord::Cross)
    );
    // The kernel rechecks words that bypass the constructors.
    let reversed = MomentEvidence {
        fractional_bits: 4,
        retained_mean: [0, 0],
        omitted_mean: [0, 0],
        cross: [0, 0],
        omitted_square: [2, 1],
        retained_variance_upper: None,
    };
    assert_eq!(
        decide(ExposureEvidence::Moments(reversed), 0).unwrap_err(),
        ExposureRefusal::Malformed(ExposureWord::OmittedSquare)
    );
}

// ---- Refusals and range edges ----

#[test]
fn refusals_are_typed() {
    use ExposureInconsistency::{CauchySchwarz, OmittedVariance, RetainedVariance};
    use ExposureRefusal::{Inconsistent, NegativeTolerance, Range};
    use ExposureWord::{Cross, FractionalBits, RetainedMean, Tolerance};
    let words = |bits, mean, cross, variance| {
        MomentEvidence::new(bits, mean, [0; 2], cross, [0; 2], variance).err()
    };
    // m = 2 while v t <= 1 misses Cauchy-Schwarz; v = 0 forces m = 0.
    let outside = moments(0, [0; 2], [0; 2], [2, 2], [1, 1], Some(1));
    let constant = moments(0, [0; 2], [0; 2], [-1, -1], [1, 1], Some(0));
    let cases = [
        (ExposureTolerance::new(-1, 4).err(), NegativeTolerance),
        (ExposureTolerance::new(TOP + 1, 4).err(), Range(Tolerance)),
        (ExposureTolerance::new(0, 63).err(), Range(FractionalBits)),
        (words(63, [0; 2], [0; 2], None), Range(FractionalBits)),
        (words(0, [-TOP - 1, 0], [0; 2], None), Range(RetainedMean)),
        (words(0, [0; 2], [0, TOP + 1], None), Range(Cross)),
        (
            words(0, [0; 2], [0; 2], Some(-1)),
            Inconsistent(RetainedVariance),
        ),
        (
            BallEvidence::new(0, 0, -1).err(),
            Inconsistent(OmittedVariance),
        ),
        (
            BallEvidence::new(0, i64::MIN, 0).err(),
            Range(ExposureWord::RetainedVariance),
        ),
        (decide(outside, 0).err(), Inconsistent(CauchySchwarz)),
        (decide(constant, 0).err(), Inconsistent(CauchySchwarz)),
    ];
    for (found, expected) in cases {
        assert_eq!(found, Some(expected));
    }
    let claim = ExposureClaim::new(identity(), ExposureTolerance::new(0, 3).unwrap());
    let witness = ExposureWitness::new(identity(), ball(4, 0, 0));
    assert_eq!(claim.decide(&witness).unwrap_err(), ExposureRefusal::Scale);
    let tolerance = ExposureTolerance {
        fractional_bits: 4,
        numerator: -1,
    };
    let negative = ExposureClaim {
        identity: identity(),
        tolerance,
    };
    assert_eq!(negative.decide(&witness).unwrap_err(), NegativeTolerance);
}

#[test]
fn empty_omitted_variance_never_reaches_a_verdict() {
    use ExposureInconsistency::{OmittedVariance, RetainedVariance};
    let empty = ExposureRefusal::Inconsistent(OmittedVariance);
    // E r in [-1, 1], E s = 1, E[rs] = 0, E[s^2] = 0 at eps = 2: t in [0, -1].
    for (bits, unit) in [(0, 1), (4, 16)] {
        for variance in [None, Some(0), Some(unit), Some(TOP)] {
            let evidence = moments(bits, [-unit, unit], [unit, unit], [0, 0], [0, 0], variance);
            assert_eq!(decide(evidence, 2 * unit).unwrap_err(), empty);
        }
    }
    // Exact t_hi = -1/2^8 rounds up to 0 on the 2^-4 grid; emptiness is decided before.
    let sliver = moments(4, [0, 0], [1, 1], [0, 0], [0, 0], Some(1));
    assert_eq!(decide(sliver, 16).unwrap_err(), empty);
    let ExposureEvidence::Moments(words) = sliver else {
        unreachable!()
    };
    assert_eq!(moment_stage(&words).unwrap_err(), empty);
    // No box with t_hi < 0 or t_lo > t_hi reaches the joint thresholds.
    for t in [[0, -1], [-1, 0], [2, 1]] {
        assert_eq!(joint(&Stage { m: [0, 0], t }, 1), Err(empty));
    }
    // Negative ball bounds refuse at construction and again in the kernel.
    assert_eq!(BallEvidence::new(0, 1, -1).unwrap_err(), empty);
    assert_eq!(
        BallEvidence::new(0, -1, 1).unwrap_err(),
        ExposureRefusal::Inconsistent(RetainedVariance)
    );
    let ball = |v, radius_square| {
        ExposureEvidence::Ball(BallEvidence {
            fractional_bits: 0,
            retained_variance_upper: v,
            omitted_variance_upper: radius_square,
        })
    };
    assert_eq!(decide(ball(1, -1), 4).unwrap_err(), empty);
    assert_eq!(
        decide(ball(-1, 1), 4).unwrap_err(),
        ExposureRefusal::Inconsistent(RetainedVariance)
    );
}

#[test]
fn pinned_omitted_mean_carries_zero_covariance() {
    let pinned = ExposureRefusal::Inconsistent(ExposureInconsistency::CauchySchwarz);
    // E s in [1, 2] with E[s^2] = 1 forces E s = 1 and t = 0, so m = 0 needs
    // E[rs] = E r = 1; E[rs] = 2 admits no source. The whole product
    // interval E r E s = [1, 2] would wrongly admit it.
    let empty = moments(0, [1, 1], [1, 2], [2, 2], [1, 1], None);
    assert_eq!(decide(empty, 0).unwrap_err(), pinned);
    // Neighbour: E[rs] = 1 is realized by r = s = 1 and decided exactly.
    let realized = moments(0, [1, 1], [1, 2], [1, 1], [1, 1], None);
    assert_eq!(outcome(realized, 0), ([0, 0], ACCEPT));
    let source = Source::uniform(&values(&[(1, 1), (1, 1)]), &values(&[(1, 1), (1, 1)]));
    assert_eq!(source.correction(), q(0, 1));
}

#[test]
fn constant_retained_slope_needs_an_admissible_omitted_mean() {
    let pinned = ExposureRefusal::Inconsistent(ExposureInconsistency::CauchySchwarz);
    // v_hi = 0 forces m = 0, so E[rs] = 2 = E r E s needs E s = 2, where
    // t = 1 - 4 < 0. No source, although the product interval meets E[rs].
    let empty = moments(0, [1, 1], [0, 2], [2, 2], [1, 1], Some(0));
    assert_eq!(decide(empty, 1).unwrap_err(), pinned);
    // Neighbours: E[rs] = 0 at E s = 0 with s = +-1, and E[s^2] = 4 at s = 2.
    let centered = moments(0, [1, 1], [0, 2], [0, 0], [1, 1], Some(0));
    assert_eq!(outcome(centered, 1), ([0, 1], ACCEPT));
    let source = Source::uniform(&values(&[(1, 1), (1, 1)]), &values(&[(-1, 1), (1, 1)]));
    assert_eq!(source.correction(), q(1, 1));
    let shifted = moments(0, [1, 1], [0, 2], [2, 2], [4, 4], Some(0));
    assert_eq!(outcome(shifted, 4), ([0, 4], ACCEPT));
    let source = Source::uniform(&values(&[(1, 1), (1, 1)]), &values(&[(2, 1), (2, 1)]));
    assert_eq!(source.correction(), q(0, 1));
}

#[test]
fn cauchy_schwarz_refusal_is_sound_but_not_complete() {
    // q = 1, E r = E s = 1/2, E[rs] = 1, E[s^2] = 1/2, v_hi = 1/2. Exactly m = 3/4
    // and t = 1/4, so m^2 > v_hi t and no source exists. The outward box
    // m in [1/2, 1], t in [0, 1/2] meets Cauchy-Schwarz, so the kernel decides;
    // the verdict holds vacuously. This pins the documented boundary.
    assert!(q(3, 4) * q(3, 4) > q(1, 2) * q(1, 4));
    let empty = moments(1, [1, 1], [1, 1], [2, 2], [1, 1], Some(1));
    let ExposureEvidence::Moments(words) = empty else {
        unreachable!()
    };
    assert_eq!(
        moment_stage(&words).unwrap(),
        Stage {
            m: [1, 2],
            t: [0, 1]
        }
    );
    assert_eq!(outcome(empty, 2), ([3, 3], VIOLATION));
    assert_eq!(outcome(empty, 3), ([3, 3], ACCEPT));
    // Neighbour: v_hi = 5/2 >= 9/4 admits s - E s = (r - E r) / 3 with v = 9/4,
    // DeltaV = 7/4, and the same moments are decided as a violation at 1/2.
    let realized = moments(1, [1, 1], [1, 1], [2, 2], [1, 1], Some(5));
    let (bounds, found) = outcome(realized, 1);
    assert_eq!(found, VIOLATION);
    assert!(encloses(bounds, 1, &q(7, 4)));
    let source = Source::uniform(&values(&[(-1, 1), (2, 1)]), &values(&[(0, 1), (1, 1)]));
    assert_eq!(source.moments()[..4], [q(1, 2), q(1, 2), q(1, 1), q(1, 2)]);
    assert_eq!(source.correction(), q(7, 4));
}

#[test]
fn identity_parts_are_compared_literally_in_order() {
    use ExposurePart as Part;
    let base = identity();
    let evidence = ball(0, 1, 1);
    let claim = ExposureClaim::new(base.clone(), ExposureTolerance::new(4, 0).unwrap());
    let mut other = base.clone();
    other.direction = [0, 1.0_f64.to_bits()];
    other.shutter[0] = CellLocalTime::new(-0.0).unwrap();
    other.rectangle.span_q64[1] = 1;
    other.mask = HorizontalObservationMask::new([false, true, true]);
    other.lineage.cells[0].source_height[2][1] = 1;
    other.lineage.parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.75]).unwrap();
    let mut order = Vec::new();
    let parts = [
        Part::Parameters,
        Part::Lineage,
        Part::Mask,
        Part::Rectangle,
        Part::Shutter,
        Part::Direction,
    ];
    for part in parts {
        let witness = ExposureWitness::new(other.clone(), evidence);
        order.push(claim.decide(&witness).unwrap_err());
        match part {
            Part::Parameters => other.lineage.parameters = base.lineage.parameters,
            Part::Lineage => other.lineage = base.lineage.clone(),
            Part::Mask => other.mask = base.mask,
            Part::Rectangle => other.rectangle = base.rectangle,
            Part::Shutter => other.shutter = base.shutter,
            Part::Direction => other.direction = base.direction,
        }
    }
    assert_eq!(order, parts.map(ExposureRefusal::Mismatch));
    let witness = ExposureWitness::new(other, evidence);
    let decision = claim.decide(&witness).unwrap();
    // The decision borrows exactly the words it decided on.
    assert!(std::ptr::eq(decision.claim(), &claim));
    assert!(std::ptr::eq(decision.witness(), &witness));
    assert!(*decision.witness().identity() == base);
}

fn big_pair(pair: [i64; 2]) -> [BigInt; 2] {
    [BigInt::from(pair[0]), BigInt::from(pair[1])]
}

/// Independent v = 0 admission in big rationals: some `b` in `B` with
/// `b^2 <= limit` and the product interval `A b` meeting `target`.
fn constant_oracle(words: &MomentEvidence, target: [BigInt; 2], limit: &BigInt) -> bool {
    let [a0, a1] = words.retained_mean().map(|x| q(x, 1));
    let [b0, b1] = words.omitted_mean().map(|x| q(x, 1));
    let [low, high] = target.map(Q::from_integer);
    let zero = q(0, 1);
    let mut halves = Vec::new();
    if b1 >= zero {
        halves.push((
            b0.clone().max(zero.clone()),
            b1.clone(),
            a0.clone(),
            a1.clone(),
        ));
    }
    if b0 <= zero {
        halves.push(((-&b1).max(zero.clone()), -&b0, -&a1, -&a0));
    }
    halves.into_iter().any(|(mut lower, mut upper, k1, k2)| {
        let mut feasible = true;
        // k1 b <= high and k2 b >= low on b >= 0.
        if k1 > zero {
            upper = upper.min(&high / &k1);
        } else if k1 < zero {
            lower = lower.max(&high / &k1);
        } else {
            feasible &= high >= zero;
        }
        if k2 > zero {
            lower = lower.max(&low / &k2);
        } else if k2 < zero {
            upper = upper.min(&low / &k2);
        } else {
            feasible &= low <= zero;
        }
        feasible && lower <= upper && &lower * &lower <= Q::from_integer(limit.clone())
    })
}

/// Exact stage 1, its exact refusals and outward re-rounding in big integers.
fn reference_stage(words: &MomentEvidence) -> Result<[BigInt; 4], ExposureRefusal> {
    let n = BigInt::from(1) << words.fractional_bits();
    let [a, b, c, d] = [
        big_pair(words.retained_mean()),
        big_pair(words.omitted_mean()),
        big_pair(words.cross()),
        big_pair(words.omitted_square()),
    ];
    let products = [&a[0] * &b[0], &a[0] * &b[1], &a[1] * &b[0], &a[1] * &b[1]];
    let squares = [&b[0] * &b[0], &b[1] * &b[1]];
    let zero = BigInt::from(0);
    let near = if b[0] > zero {
        b[0].clone()
    } else if b[1] < zero {
        b[1].clone()
    } else {
        zero.clone()
    };
    let m_low = &c[0] * &n - products.iter().max().unwrap();
    let m_high = &c[1] * &n - products.iter().min().unwrap();
    let t_low = (&d[0] * &n - squares.iter().max().unwrap()).max(zero.clone());
    let t_high = &d[1] * &n - &near * &near;
    let refused = |kind| Err(ExposureRefusal::Inconsistent(kind));
    if t_high < zero {
        return refused(ExposureInconsistency::OmittedVariance);
    }
    if t_high == zero {
        let pinned = [&a[0] * &near, &a[1] * &near];
        let (low, high) = (pinned.iter().min().unwrap(), pinned.iter().max().unwrap());
        if *high < &c[0] * &n || *low > &c[1] * &n {
            return refused(ExposureInconsistency::CauchySchwarz);
        }
        return Ok([0, 0, 0, 0].map(BigInt::from));
    }
    let constant = words.retained_variance_upper() == Some(0);
    let target = [&c[0] * &n, &c[1] * &n];
    if constant && !constant_oracle(words, target, &(&d[1] * &n)) {
        return refused(ExposureInconsistency::CauchySchwarz);
    }
    let floor = |x: &BigInt| Q::new(x.clone(), n.clone()).floor().to_integer();
    let ceil = |x: &BigInt| Q::new(x.clone(), n.clone()).ceil().to_integer();
    let [m0, m1] = if constant {
        [zero.clone(), zero.clone()]
    } else {
        [floor(&m_low), ceil(&m_high)]
    };
    Ok([m0, m1, floor(&t_low), ceil(&t_high)])
}

#[test]
fn largest_scales_and_extreme_words_stay_exact() {
    let means = [[-TOP, TOP], [TOP, TOP], [-TOP, -TOP], [-TOP, 0], [0, 0]];
    for bits in [0, 1, 31, 61, 62] {
        for omitted_mean in means {
            let evidence =
                MomentEvidence::new(bits, [-TOP, TOP], omitted_mean, [-TOP, TOP], [0, TOP], None)
                    .unwrap();
            let found = moment_stage(&evidence).map(|s| [s.m[0], s.m[1], s.t[0], s.t[1]]);
            assert_eq!(
                found.map(|w| w.map(BigInt::from)),
                reference_stage(&evidence)
            );
        }
        for (v, radius_square) in [(TOP, TOP), (TOP, 1), (1, TOP), (0, TOP)] {
            let (bounds, _) = outcome(ball(bits, v, radius_square), TOP);
            let product = BigInt::from(v) * BigInt::from(radius_square) * BigInt::from(4);
            let upper = BigInt::from(radius_square) + {
                let r = product.sqrt();
                if &r * &r == product { r } else { r + 1 }
            };
            assert_eq!(BigInt::from(bounds[1]), upper);
        }
    }
    for bits in [0, 62] {
        let zero_width = moments(bits, [0, 0], [0, 0], [TOP, TOP], [TOP, TOP], None);
        assert_eq!(
            outcome(zero_width, TOP),
            ([3 * i128::from(TOP); 2], VIOLATION)
        );
    }
}

// ---- Properties ----

/// Joint range of `2m + t` over the box and `m^2 <= v t`, on a grid of `1/64`.
fn grid_range(stage: &Stage, v: i128) -> Option<[i128; 2]> {
    const K: i128 = 64;
    let mut range: Option<[i128; 2]> = None;
    for i in stage.t[0] * K..=stage.t[1] * K {
        let reach = root(v * i * K);
        let low = (stage.m[0] * K).max(-reach);
        let high = (stage.m[1] * K).min(reach);
        if low <= high {
            let [lo, hi] = range.unwrap_or([i128::MAX, i128::MIN]);
            range = Some([lo.min(2 * low + i), hi.max(2 * high + i)]);
        }
    }
    range
}

fn atoms() -> impl Strategy<Value = Source> {
    (
        prop::collection::vec(
            (1_i64..=6, -12_i64..=12, 1_i64..=6, -12_i64..=12, 1_i64..=6),
            2..=5,
        ),
        prop::option::of((-6_i64..=6, 1_i64..=6, -6_i64..=6, 1_i64..=4)),
    )
        .prop_map(|(atoms, line)| {
            let weights: Vec<i64> = atoms.iter().map(|a| a.0).collect();
            let r: Vec<Q> = atoms.iter().map(|a| q(a.1, a.2)).collect();
            let s = match line {
                // s = lambda r + mu: the Cauchy-Schwarz equality family.
                Some((ln, ld, cn, cd)) => r.iter().map(|x| q(ln, ld) * x + q(cn, cd)).collect(),
                None => atoms.iter().map(|a| q(a.3, a.4)).collect(),
            };
            Source::new(&weights, r, s)
        })
}

fn scales() -> impl Strategy<Value = u32> {
    prop::sample::select(vec![0_u32, 1, 4, 8, 16, 40])
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn joint_hull_matches_a_rational_grid(
        m_low in -12_i128..=6, m_width in 0_i128..=10,
        t_low in 0_i128..=6, t_width in 0_i128..=6, v in 0_i128..=6,
    ) {
        let stage = Stage { m: [m_low, m_low + m_width], t: [t_low, t_low + t_width] };
        match (joint(&stage, v), grid_range(&stage, v)) {
            (Err(refusal), None) => prop_assert_eq!(
                refusal,
                ExposureRefusal::Inconsistent(ExposureInconsistency::CauchySchwarz)
            ),
            (Ok([lower, upper]), Some([grid_low, grid_high])) => {
                // Sound, and within one grid unit plus the 1/64 grid error of the exact range.
                prop_assert!(64 * lower <= grid_low && grid_low < 64 * (lower + 1) + 4);
                prop_assert!(grid_high <= 64 * upper && 64 * (upper - 1) - 4 < grid_high);
                let separate = independent(&stage);
                prop_assert!(separate[0] <= lower && upper <= separate[1]);
            }
            (joint, grid) => prop_assert!(false, "joint {:?} against grid {:?}", joint, grid),
        }
    }

    #[test]
    fn verdicts_never_contradict_their_source(
        source in atoms(), bits in scales(), slack in prop::array::uniform5(0_i64..=3),
        with_variance in any::<bool>(), eps_sixteenths in 0_i64..=64, as_ball in any::<bool>(),
    ) {
        let correction = source.correction();
        let evidence = if as_ball {
            let [.., v] = source.moments();
            ball(
                bits,
                grid(&v, bits)[1] + slack[0],
                grid(&source.omitted_variance(), bits)[1] + slack[1],
            )
        } else {
            source.evidence(bits, slack, with_variance)
        };
        let tolerance = (eps_sixteenths << bits) >> 4;
        let decision = decide(evidence, tolerance);
        prop_assert!(decision.is_ok(), "genuine witness refused: {:?}", decision);
        let (bounds, found) = decision.unwrap();
        prop_assert!(encloses(bounds, bits, &correction));
        let eps = dyadic(tolerance.into(), bits);
        match found {
            ExposureVerdict::Accept => prop_assert!(absolute(&correction) <= eps),
            ExposureVerdict::Violation => prop_assert!(absolute(&correction) > eps),
            ExposureVerdict::Unresolved => {}
        }
    }

    #[test]
    fn widening_never_decides_against_the_tighter_witness(
        source in atoms(), bits in scales(), slack in prop::array::uniform5(0_i64..=2),
        extra in prop::array::uniform5(0_i64..=3), with_variance in any::<bool>(), drop_variance in any::<bool>(),
        eps_sixteenths in 0_i64..=64,
    ) {
        let tight = source.evidence(bits, slack, with_variance);
        let wider = std::array::from_fn(|k| slack[k] + extra[k]);
        let mut wide = source.evidence(bits, wider, with_variance && !drop_variance);
        if let ExposureEvidence::Moments(words) = &mut wide {
            words.retained_variance_upper = words.retained_variance_upper.map(|v| v + extra[4]);
        }
        let tolerance = (eps_sixteenths << bits) >> 4;
        let (tight_bounds, tight_verdict) = outcome(tight, tolerance);
        let (wide_bounds, wide_verdict) = outcome(wide, tolerance);
        prop_assert!(wide_bounds[0] <= tight_bounds[0] && tight_bounds[1] <= wide_bounds[1]);
        if wide_verdict != UNRESOLVED {
            prop_assert_eq!(wide_verdict, tight_verdict);
        }
    }

    #[test]
    fn admitted_extremes_never_panic(
        bits in 0_u32..=62,
        raw in prop::array::uniform9(prop_oneof![Just(TOP), Just(-TOP), Just(0_i64), -TOP..=TOP]),
        variance in prop::option::of(prop_oneof![Just(TOP), Just(0_i64), 0..=TOP]),
        tolerance in prop_oneof![Just(TOP), Just(0_i64), 0..=TOP],
    ) {
        let pair = |k: usize| [raw[k].min(raw[k + 1]), raw[k].max(raw[k + 1])];
        let words = MomentEvidence {
            fractional_bits: bits,
            retained_mean: pair(0),
            omitted_mean: pair(2),
            cross: pair(4),
            omitted_square: pair(6),
            retained_variance_upper: variance,
        };
        let expected = reference_stage(&words);
        match (decide(ExposureEvidence::Moments(words), tolerance), expected) {
            (Ok((bounds, _)), Ok(expected)) => {
                prop_assert!(bounds[0] <= bounds[1]);
                if variance.is_none() {
                    let two = BigInt::from(2);
                    prop_assert_eq!(BigInt::from(bounds[0]), &two * &expected[0] + &expected[2]);
                    prop_assert_eq!(BigInt::from(bounds[1]), &two * &expected[1] + &expected[3]);
                }
            }
            (Err(refusal), Err(exact)) => prop_assert_eq!(refusal, exact),
            // Only the rounded Cauchy-Schwarz test refuses beyond the exact classes.
            (Err(refusal), Ok(_)) => {
                prop_assert_eq!(
                    refusal,
                    ExposureRefusal::Inconsistent(ExposureInconsistency::CauchySchwarz)
                );
                prop_assert!(variance.is_some_and(|v| v > 0));
            }
            (found, Err(exact)) => prop_assert!(false, "{:?} decided: {:?}", exact, found),
        }
        let radius = raw[8].max(0);
        let (bounds, found) = outcome(ball(bits, variance.unwrap_or(0), radius), tolerance);
        prop_assert!(bounds[0] <= 0 && 0 <= bounds[1] && found != VIOLATION);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn zero_variance_strata_match_the_exact_oracle(
        bits in 0_u32..=3,
        raw in prop::array::uniform8(-12_i64..=12),
        constant in any::<bool>(),
    ) {
        let pair = |k: usize| [raw[k].min(raw[k + 1]), raw[k].max(raw[k + 1])];
        let words = MomentEvidence {
            fractional_bits: bits,
            retained_mean: pair(0),
            omitted_mean: pair(2),
            cross: pair(4),
            omitted_square: pair(6),
            retained_variance_upper: constant.then_some(0),
        };
        let found = moment_stage(&words).map(|s| [s.m[0], s.m[1], s.t[0], s.t[1]].map(BigInt::from));
        prop_assert_eq!(found, reference_stage(&words));
    }

    #[test]
    fn ratio_comparisons_are_exact_at_full_width(
        num in prop::array::uniform2(0_i128..(1 << 124)),
        den in prop::array::uniform2(1_i128..(1 << 62)),
        k in 1_i128..(1 << 124),
        remainder in 0_i128..(1 << 62),
    ) {
        let [x, y] = [0, 1].map(|i| Ratio { num: num[i], den: den[i] });
        let exact = |r: Ratio| Q::new(r.num.into(), r.den.into());
        prop_assert_eq!(at_most(x, y), exact(x) <= exact(y));
        // On the boundary quotient floor(sqrt(k)) with any remainder.
        let root = floor_sqrt(k);
        let near = Ratio { num: root * den[0] + remainder % den[0], den: den[0] };
        let square = exact(near) * exact(near);
        prop_assert_eq!(square_at_most(near, k), square <= Q::from_integer(k.into()));
        let below = Ratio { num: num[0] % (root * den[1] + 1), den: den[1] };
        let square = exact(below) * exact(below);
        prop_assert_eq!(square_at_most(below, k), square <= Q::from_integer(k.into()));
    }
}

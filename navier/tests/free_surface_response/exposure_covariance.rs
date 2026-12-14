//! Public decision tests. Lineages come from actual committed cells. No moment
//! producer exists in this slice, so each witness carries the ladder's
//! one-dimensional moments (S2 and S8: `A sin X` against `A sin 2X` on a half
//! period, a linear shutter ramp, a three-wave mask), not moments derived from
//! the acquisition its words denote. The tests check the verdicts on those
//! values and that a witness bound to one word set is refused for another.
//! A full-torus and a quarter-window witness are derived exactly from the
//! committed cells they name; general derived moments belong with the
//! producer adapter.

use super::*;
use navier::free_surface::phase::TurnCoordinate;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::sync::OnceLock;

const BITS: u32 = 32;
const QUARTER: u64 = 1 << 62;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn zero() -> Q {
    q(0, 1)
}

fn scaled(x: &Q) -> Q {
    x * Q::from_integer(BigInt::from(1) << BITS)
}

fn word(x: &Q) -> i64 {
    i64::try_from(x.to_integer()).unwrap()
}

/// Outward Q32 words of `a + b / pi`, from `pi` in [3.14159265358979, 3.14159265358980].
fn enclose(a: &Q, b: &Q) -> [i64; 2] {
    let low = q(314_159_265_358_979, 100_000_000_000_000);
    let high = q(314_159_265_358_980, 100_000_000_000_000);
    let (first, second) = if *b >= zero() {
        (a + b / &high, a + b / &low)
    } else {
        (a + b / &low, a + b / &high)
    };
    [word(&scaled(&first).floor()), word(&scaled(&second).ceil())]
}

/// Both directed Q32 roundings of a rational tolerance.
fn tolerances(eps: &Q) -> [ExposureTolerance; 2] {
    [scaled(eps).floor(), scaled(eps).ceil()]
        .map(|value| ExposureTolerance::new(word(&value), BITS).unwrap())
}

/// Zero means; `m = c / pi`, `t` and `v = v0 + v1 / pi` exactly.
fn moments(c: Q, t: Q, v: [Q; 2]) -> ExposureEvidence {
    let variance = enclose(&v[0], &v[1])[1];
    ExposureEvidence::Moments(
        MomentEvidence::new(
            BITS,
            [0, 0],
            [0, 0],
            enclose(&zero(), &c),
            enclose(&t, &zero()),
            Some(variance),
        )
        .unwrap(),
    )
}

fn loads(scale: f64) -> Loads {
    std::array::from_fn(|m| Traction {
        normal: [scale * (m + 1) as f64 / 4.0, -scale / 8.0],
        shear: [[scale / 16.0, -scale / 32.0], [0.0, scale / 64.0]],
    })
}

fn shared() -> &'static Operator {
    static OPERATOR: OnceLock<Operator> = OnceLock::new();
    OPERATOR.get_or_init(|| operator(2))
}

fn commit<'o>(
    probe: &mut ResponseProbe<'o>,
    state: &mut State<'o>,
    scale: f64,
    method: Method,
) -> ProbedCell<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), 0.125, loads(scale), loads(-scale))
        .unwrap();
    let prepared = state
        .prepare(&cell, method, Limits::default(), &mut budget())
        .unwrap();
    probe.commit(prepared, &mut budget()).unwrap()
}

fn bind<'o>(state: &State<'o>) -> ResponseProbe<'o> {
    ResponseProbe::bind(
        state,
        [TurnCoordinate::from_word(0); 2],
        DetailDepth::new(1.0).unwrap(),
    )
}

/// `count` consecutive commits from rest through one probe. The solve is
/// deterministic, so equal arguments give literally equal cell words.
fn history(op: &Operator, count: usize, scale: f64, method: Method) -> Vec<ProbedCell<'_>> {
    let mut state = op.rest(0.0).unwrap();
    let mut probe = bind(&state);
    (0..count)
        .map(|_| commit(&mut probe, &mut state, scale, method))
        .collect()
}

fn lineage(count: usize) -> ExposureLineage {
    ExposureLineage::new(&history(shared(), count, 1.0, Method::BackwardEuler)).unwrap()
}

fn time(theta: f64) -> CellLocalTime {
    CellLocalTime::new(theta).unwrap()
}

#[derive(Clone, Copy)]
struct Acquisition {
    origin: u64,
    mask: [bool; MODES],
    shutter: [f64; 2],
    direction: [f64; 2],
}

/// Tag words: the window `[-pi/2, pi/2]` in x, the whole axis in y, one cell.
const BASE: Acquisition = Acquisition {
    origin: 3 * QUARTER,
    mask: [true, false, true],
    shutter: [0.0, 1.0],
    direction: [1.0, 0.0],
};

fn identity(acquisition: Acquisition) -> ExposureIdentity {
    let rectangle = ExposureRectangle::new(
        [
            TurnCoordinate::from_word(acquisition.origin),
            TurnCoordinate::from_word(0),
        ],
        [EXPOSURE_TURN_Q64 / 2, EXPOSURE_TURN_Q64],
    )
    .unwrap();
    ExposureIdentity::new(
        lineage(1),
        HorizontalObservationMask::new(acquisition.mask),
        rectangle,
        acquisition.shutter.map(time),
        acquisition.direction.map(f64::to_bits),
    )
    .unwrap()
}

fn verdicts(acquisition: Acquisition, evidence: ExposureEvidence, eps: &Q) -> [ExposureVerdict; 2] {
    let witness = ExposureWitness::new(identity(acquisition), evidence);
    tolerances(eps).map(|tolerance| {
        let claim = ExposureClaim::new(identity(acquisition), tolerance);
        claim.decide(&witness).unwrap().verdict()
    })
}

fn refusal(
    claimed: Acquisition,
    bound: Acquisition,
    evidence: ExposureEvidence,
) -> ExposureRefusal {
    let tolerance = ExposureTolerance::new(0, BITS).unwrap();
    let claim = ExposureClaim::new(identity(claimed), tolerance);
    claim
        .decide(&ExposureWitness::new(identity(bound), evidence))
        .unwrap_err()
}

const ACCEPT: [ExposureVerdict; 2] = [ExposureVerdict::Accept; 2];
const VIOLATION: [ExposureVerdict; 2] = [ExposureVerdict::Violation; 2];

/// The exact rational value of a finite binary64 word.
fn exact(value: f64) -> Q {
    let bits = value.to_bits();
    let exponent = ((bits >> 52) & 2047) as i32;
    assert!(exponent < 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let (mantissa, exponent) = if exponent == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1_u64 << 52), exponent - 1075)
    };
    let n = BigInt::from(mantissa) * if bits >> 63 == 0 { 1 } else { -1 };
    if exponent < 0 {
        Q::new(n, BigInt::from(1) << (-exponent) as usize)
    } else {
        Q::from_integer(n << exponent as usize)
    }
}

#[test]
fn full_torus_witness_is_derived_from_its_committed_cell() {
    // Direction x on the full torus with mode 1 omitted: s is the x slope of
    // mode [1, 0], r that of [1, 2] (mode [0, 2] has none). Distinct waves are
    // orthogonal over the torus, so E r = E s = E[rs] = 0 at every time, and
    // t and v are k0^2 times the time mean of h_c^2 + h_s^2 of their mode.
    let cells = history(shared(), 1, 1.0, Method::BackwardEuler);
    let receipt = cells[0].receipt();
    let k0 = exact(parameters().values()[5]);
    // h = (1 - theta) a + theta b has mean square (a^2 + a b + b^2) / 3.
    let energy = |mode: usize| -> Q {
        let [a, b] = [
            receipt.source()[mode].height,
            receipt.stages()[0][mode].height,
        ];
        let sum: Q = (0..2)
            .map(|p| {
                let (x, y) = (exact(a[p]), exact(b[p]));
                &x * &x + &x * &y + &y * &y
            })
            .sum();
        &k0 * &k0 * sum / q(3, 1)
    };
    let (t, v) = (energy(0), energy(2));
    assert!(t > zero() && v > zero());
    // The numerical readout approximates the same field: an 8 x 8 grid and
    // Simpson's rule in theta are exact for these trigonometric quadratics.
    let mut mean = 0.0;
    for (theta, weight) in [(0.0, 1.0), (0.5, 4.0), (1.0, 1.0)] {
        let mut values = [ModeCoefficients::ZERO; MODES];
        let [a, b] = [receipt.source()[0].height, receipt.stages()[0][0].height];
        values[0].height = [0, 1].map(|p| (1.0 - theta) * a[p] + theta * b[p]);
        let mut square = 0.0;
        for i in 0..8_u64 {
            for j in 0..8_u64 {
                let point = [i << 61, j << 61].map(TurnCoordinate::from_word);
                let slope = shared().readout(&values, point, 1.0).unwrap().gradient[0];
                square += slope * slope / 64.0;
            }
        }
        mean += weight * square / 6.0;
    }
    let reference = word(&(&t * Q::from_integer(BigInt::from(1) << 52))) as f64 / 2f64.powi(52);
    assert!((mean - reference).abs() <= 1e-9 * reference);
    // The witness for exactly this acquisition, at denominator 2^40.
    let grid = |x: &Q| {
        let scaled = x * Q::from_integer(BigInt::from(1) << 40);
        [word(&scaled.floor()), word(&scaled.ceil())]
    };
    let evidence = ExposureEvidence::Moments(
        MomentEvidence::new(40, [0, 0], [0, 0], [0, 0], grid(&t), Some(grid(&v)[1])).unwrap(),
    );
    let rectangle =
        ExposureRectangle::new([TurnCoordinate::from_word(0); 2], [EXPOSURE_TURN_Q64; 2]).unwrap();
    let lineage = ExposureLineage::new(&cells).unwrap();
    let identity = |lineage| {
        ExposureIdentity::new(
            lineage,
            HorizontalObservationMask::new([false, true, true]),
            rectangle,
            [time(0.0), time(1.0)],
            [1.0_f64, 0.0].map(f64::to_bits),
        )
        .unwrap()
    };
    let witness = ExposureWitness::new(identity(lineage.clone()), evidence);
    let [low, high] = grid(&t);
    for (tolerance, verdict) in [
        (high, ExposureVerdict::Accept),
        (low - 1, ExposureVerdict::Violation),
    ] {
        let claim = ExposureClaim::new(
            identity(lineage.clone()),
            ExposureTolerance::new(tolerance, 40).unwrap(),
        );
        let decision = claim.decide(&witness).unwrap();
        assert_eq!(decision.verdict(), verdict);
        let interval = decision.interval();
        assert_eq!(
            [interval.lower(), interval.upper()],
            [low, high].map(i128::from)
        );
    }
}

/// Mean over theta in [0, 1] of the product of two linear interpolants.
fn linear_mean(p: &[Q; 2], r: &[Q; 2]) -> Q {
    (q(2, 1) * &p[0] * &r[0] + &p[0] * &r[1] + &p[1] * &r[0] + q(2, 1) * &p[1] * &r[1]) / q(6, 1)
}

#[test]
fn partial_rectangle_witness_carries_its_signed_covariance() {
    // Direction x, x over a full turn, y over a quarter turn from `origin`:
    // r is the x slope of mode [1, 0] and s that of mode [1, 2]. Full x turns
    // make every mean zero; the y window leaves E[rs] = +-(2/pi) k0^2 turn
    // with turn = mean(c1 s3 - s1 c3), the sign set by origin 0 or 1/4,
    // t = k0^2 mean(c3^2 + s3^2) and v = k0^2 mean(c1^2 + s1^2).
    let cells = history(shared(), 1, 1.0, Method::BackwardEuler);
    let receipt = cells[0].receipt();
    let k0 = exact(parameters().values()[5]);
    let height = |mode: usize, theta: f64| {
        let [a, b] = [
            receipt.source()[mode].height,
            receipt.stages()[0][mode].height,
        ];
        [0, 1].map(|p| (1.0 - theta) * a[p] + theta * b[p])
    };
    let ends = |mode: usize, p: usize| [height(mode, 0.0)[p], height(mode, 1.0)[p]].map(exact);
    let [c1, s1, c3, s3] = [(0, 0), (0, 1), (2, 0), (2, 1)].map(|(m, p)| ends(m, p));
    let k2 = &k0 * &k0;
    let turn = &k2 * (linear_mean(&c1, &s3) - linear_mean(&s1, &c3));
    let t = &k2 * (linear_mean(&c3, &c3) + linear_mean(&s3, &s3));
    let v = &k2 * (linear_mean(&c1, &c1) + linear_mean(&s1, &s1));
    assert!(turn != zero());
    // The readout of the same field: 8 points span x exactly; Simpson in y
    // (64 intervals) and in theta.
    let mut mean_rs = 0.0;
    for (theta, weight) in [(0.0, 1.0), (0.5, 4.0), (1.0, 1.0)] {
        let field = |mode: usize| {
            let mut values = [ModeCoefficients::ZERO; MODES];
            values[mode].height = height(mode, theta);
            values
        };
        let [retained, omitted] = [field(0), field(2)];
        for i in 0..8_u64 {
            for j in 0..=64_u64 {
                let point = [i << 61, j << 56].map(TurnCoordinate::from_word);
                let slope = |values| shared().readout(values, point, 1.0).unwrap().gradient[0];
                let simpson = if j == 0 || j == 64 {
                    1.0
                } else {
                    2.0 + 2.0 * (j % 2) as f64
                };
                mean_rs +=
                    weight / 6.0 * simpson / 192.0 / 8.0 * slope(&retained) * slope(&omitted);
            }
        }
    }
    let turn_f64 = word(&(&turn * Q::from_integer(BigInt::from(1) << 60))) as f64 / 2f64.powi(60);
    let expected = 2.0 * turn_f64 / std::f64::consts::PI;
    assert!((mean_rs - expected).abs() <= 1e-7 * expected.abs());
    // Witnesses for both windows, decided at a tolerance between |DeltaV|.
    let pi = [
        q(314_159_265_358_979, 100_000_000_000_000),
        q(314_159_265_358_980, 100_000_000_000_000),
    ];
    let correction = |sign: i64| pi.clone().map(|p| &t + q(4 * sign, 1) * &turn / p);
    let magnitude = |x: &Q| if *x < zero() { -x } else { x.clone() };
    let size = |sign: i64| {
        let [a, b] = correction(sign);
        magnitude(&a).max(magnitude(&b))
    };
    let eps = (size(1) + size(-1)) / q(2, 1);
    let tolerance = word(&scaled(&eps).floor());
    let identity = |origin: u64| {
        let rectangle = ExposureRectangle::new(
            [0, origin].map(TurnCoordinate::from_word),
            [EXPOSURE_TURN_Q64, EXPOSURE_TURN_Q64 / 4],
        )
        .unwrap();
        ExposureIdentity::new(
            ExposureLineage::new(&cells).unwrap(),
            HorizontalObservationMask::new([true, true, false]),
            rectangle,
            [time(0.0), time(1.0)],
            [1.0_f64, 0.0].map(f64::to_bits),
        )
        .unwrap()
    };
    let witness = |origin: u64, sign: i64| {
        let evidence = MomentEvidence::new(
            BITS,
            [0, 0],
            [0, 0],
            enclose(&zero(), &(q(2 * sign, 1) * &turn)),
            enclose(&t, &zero()),
            Some(enclose(&v, &zero())[1]),
        )
        .unwrap();
        ExposureWitness::new(identity(origin), ExposureEvidence::Moments(evidence))
    };
    let unit = Q::from_integer(BigInt::from(1) << BITS);
    let verdicts = [(0, 1), (QUARTER, -1)].map(|(origin, sign)| {
        let claim = ExposureClaim::new(
            identity(origin),
            ExposureTolerance::new(tolerance, BITS).unwrap(),
        );
        let witness = witness(origin, sign);
        let decision = claim.decide(&witness).unwrap();
        let interval = decision.interval();
        let [low, high] = correction(sign);
        let (low, high) = (low.clone().min(high.clone()), low.max(high));
        assert!(Q::from_integer(interval.lower().into()) / &unit <= low);
        assert!(high <= Q::from_integer(interval.upper().into()) / &unit);
        let expected = if size(sign) > eps {
            ExposureVerdict::Violation
        } else {
            ExposureVerdict::Accept
        };
        assert_eq!(decision.verdict(), expected);
        expected
    });
    // Exactly one window violates; a witness for one cannot serve the other.
    assert_ne!(verdicts[0], verdicts[1]);
    let shifted = ExposureClaim::new(
        identity(QUARTER),
        ExposureTolerance::new(tolerance, BITS).unwrap(),
    );
    assert_eq!(
        shifted.decide(&witness(0, 1)).unwrap_err(),
        ExposureRefusal::Mismatch(ExposurePart::Rectangle)
    );
}

#[test]
fn ladder_witnesses_stay_with_their_words() {
    // Ladder S2/S8 with r = A sin X, A = 1/20: s = A sin 2X on a half period
    // and its half-torus shift, DeltaV = (3 pi +- 16)/(2400 pi) at eps = 1/500;
    // s = A sin 2X (1 - 2 theta) on either half shutter, (pi +- 8)/(2400 pi)
    // at 1/1000. Mask: sin X - sin 2X / 2 - sin 3X / 2 with either of the
    // last two waves omitted, at 1/5.
    let shifted = Acquisition {
        origin: QUARTER,
        ..BASE
    };
    let early = Acquisition {
        shutter: [0.0, 0.5],
        ..BASE
    };
    let late = Acquisition {
        shutter: [0.5, 1.0],
        ..BASE
    };
    let omit_third = Acquisition {
        mask: [true, true, false],
        ..BASE
    };
    let small = [q(1, 800), zero()];
    let cases = [
        (
            BASE,
            shifted,
            ExposurePart::Rectangle,
            q(1, 500),
            [q(1, 300), q(-1, 300)],
            q(1, 800),
            [small.clone(), small.clone()],
        ),
        (
            early,
            late,
            ExposurePart::Shutter,
            q(1, 1000),
            [q(1, 600), q(-1, 600)],
            q(1, 2400),
            [small.clone(), small.clone()],
        ),
        (
            omit_third,
            BASE,
            ExposurePart::Mask,
            q(1, 5),
            [q(1, 5), q(-7, 15)],
            q(1, 8),
            [[q(5, 8), q(-4, 3)], [q(5, 8), zero()]],
        ),
    ];
    for (violating, accepting, part, eps, cross, square, variance) in cases {
        let [first, second] = variance;
        let violation = moments(cross[0].clone(), square.clone(), first);
        let acceptance = moments(cross[1].clone(), square, second);
        assert_eq!(verdicts(violating, violation, &eps), VIOLATION);
        assert_eq!(verdicts(accepting, acceptance, &eps), ACCEPT);
        assert_eq!(
            refusal(accepting, violating, violation),
            ExposureRefusal::Mismatch(part)
        );
    }
}

#[test]
fn direction_parameters_and_lineage_are_bound() {
    let evidence = moments(q(1, 300), q(1, 800), [q(1, 800), zero()]);
    let turned = Acquisition {
        direction: [0.0, 1.0],
        ..BASE
    };
    assert_eq!(
        refusal(turned, BASE, evidence),
        ExposureRefusal::Mismatch(ExposurePart::Direction)
    );
    let base = identity(BASE);
    let tolerance = ExposureTolerance::new(0, BITS).unwrap();
    let other_parameters = Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, 0.71]).unwrap();
    let other = Operator::new(other_parameters, VerticalOrder::new(2, 2).unwrap()).unwrap();
    let elsewhere = ExposureLineage::new(&history(&other, 1, 1.0, Method::BackwardEuler)).unwrap();
    // A longer lineage of the same history, and a one-cell history under other loads.
    let longer = lineage(2);
    let reloaded = ExposureLineage::new(&history(shared(), 1, 2.0, Method::BackwardEuler)).unwrap();
    for (variant, part) in [
        (elsewhere, ExposurePart::Parameters),
        (longer, ExposurePart::Lineage),
        (reloaded, ExposurePart::Lineage),
    ] {
        let variant = ExposureIdentity::new(
            variant,
            base.mask(),
            base.rectangle(),
            base.shutter(),
            base.direction(),
        );
        let claim = ExposureClaim::new(variant.unwrap(), tolerance);
        let witness = ExposureWitness::new(base.clone(), evidence);
        assert_eq!(
            claim.decide(&witness).unwrap_err(),
            ExposureRefusal::Mismatch(part)
        );
    }
}

#[test]
fn decisions_borrow_their_words() {
    let evidence = moments(q(-1, 300), q(1, 800), [q(1, 800), zero()]);
    let tolerance = tolerances(&q(1, 500))[0];
    let claim = ExposureClaim::new(identity(BASE), tolerance);
    let witness = ExposureWitness::new(identity(BASE), evidence);
    let decision = claim.decide(&witness).unwrap();
    assert!(std::ptr::eq(decision.claim(), &claim));
    assert!(std::ptr::eq(decision.witness(), &witness));
    assert_eq!(decision.witness().evidence(), evidence);
    assert_eq!(decision.claim().tolerance(), tolerance);
    assert_eq!(decision.verdict(), ExposureVerdict::Accept);
    assert_eq!(decision.interval().fractional_bits(), BITS);
}

const LINEAGE: Option<ExposureRefusal> = Some(ExposureRefusal::Acquisition(ExposurePart::Lineage));

fn identity_refusal(
    count: usize,
    shutter: [f64; 2],
    direction: [f64; 2],
) -> Option<ExposureRefusal> {
    let rectangle =
        ExposureRectangle::new([TurnCoordinate::from_word(0); 2], [EXPOSURE_TURN_Q64; 2]).unwrap();
    ExposureIdentity::new(
        lineage(count),
        HorizontalObservationMask::new([true; MODES]),
        rectangle,
        shutter.map(time),
        direction.map(f64::to_bits),
    )
    .err()
}

#[test]
fn lineages_copy_the_words_their_commits_recorded() {
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let cells = history(shared(), 3, 1.0, method);
        let lineage = ExposureLineage::new(&cells).unwrap();
        assert_eq!(lineage.count(), 3);
        assert_eq!(lineage.parameters(), parameters());
        for (words, cell) in lineage.cells().iter().zip(&cells) {
            let receipt = cell.receipt();
            assert_eq!(words.steps(), cell.steps());
            assert_eq!(words.start(), receipt.start().to_bits());
            assert_eq!(words.duration(), receipt.duration().to_bits());
            assert_eq!(usize::from(words.stages()), method.stages());
            let end = receipt.stage_times()[method.stages() - 1].to_bits();
            assert_eq!(words.stage_times()[1], end);
            assert_eq!(words.stage_times()[0], receipt.stage_times()[0].to_bits());
            for mode in 0..MODES {
                let source = receipt.source()[mode].height.map(f64::to_bits);
                assert_eq!(words.source_height()[mode], source);
                for (stage, values) in receipt.stages().iter().enumerate() {
                    let heights = values[mode].height.map(f64::to_bits);
                    assert_eq!(words.stage_height()[stage][mode], heights);
                }
            }
            if method == Method::BackwardEuler {
                assert_eq!(words.stage_height()[1], [[0; 2]; MODES]);
            }
        }
        // The commit installs its endpoint as the next source.
        let cells = lineage.cells();
        assert_eq!(
            cells[1].source_height(),
            cells[0].stage_height()[method.stages() - 1]
        );
    }
    // Original duration words, not rounded clock differences: 1.1 - 1.0 != 0.1.
    let mut state = shared().rest(1.0).unwrap();
    let mut probe = bind(&state);
    let cell = shared()
        .traction_cell(1.0, 0.1, loads(1.0), loads(-1.0))
        .unwrap();
    let prepared = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    let committed = [probe.commit(prepared, &mut budget()).unwrap()];
    let receipt = committed[0].receipt();
    let elapsed = receipt.stage_times()[0] - receipt.start();
    assert_ne!(elapsed.to_bits(), receipt.duration().to_bits());
    let words = ExposureLineage::new(&committed).unwrap().cells()[0];
    assert_eq!(
        [words.start(), words.duration()],
        [1.0, 0.1].map(f64::to_bits)
    );
}

#[test]
fn verdicts_quantify_over_slope_pairs_not_the_acquisition() {
    // Retaining every mode leaves no omitted slope, yet t = 1 decides
    // Violation: that the witness fits the acquisition is the producer premise.
    let all = Acquisition {
        mask: [true; MODES],
        ..BASE
    };
    let evidence = MomentEvidence::new(0, [0, 0], [0, 0], [0, 0], [1, 1], None).unwrap();
    let witness = ExposureWitness::new(identity(all), ExposureEvidence::Moments(evidence));
    let claim = ExposureClaim::new(identity(all), ExposureTolerance::new(0, 0).unwrap());
    let decision = claim.decide(&witness).unwrap();
    assert_eq!(decision.verdict(), ExposureVerdict::Violation);
}

#[test]
fn lineages_continue_across_vertical_transfers() {
    let high = operator(4);
    let low = operator(2);
    let mut state = high.rest(0.0).unwrap();
    let mut probe = bind(&state);
    let previous = commit(&mut probe, &mut state, 1.0, Method::RadauIIA);
    let mut state = {
        let (state, transfer) = state.transfer(&low, previous.receipt()).unwrap();
        probe
            .follow_transfer(&state, &transfer, &mut budget())
            .unwrap();
        state
    };
    let next = commit(&mut probe, &mut state, 1.0, Method::BackwardEuler);
    let lineage = ExposureLineage::new(&[previous, next]).unwrap();
    let cells = lineage.cells();
    // The transfer changes vertical detail and keeps the height words.
    assert_eq!(cells[1].source_height(), cells[0].stage_height()[1]);
    assert_eq!(lineage.parameters(), parameters());
}

#[test]
fn lineages_admit_only_one_committed_history_in_order() {
    assert_eq!(ExposureLineage::new(&[]).err(), LINEAGE);
    let mut cells = history(shared(), 3, 1.0, Method::BackwardEuler);
    let third = cells.pop().unwrap();
    let second = cells.pop().unwrap();
    let first = cells.pop().unwrap();
    assert_eq!(ExposureLineage::new(&[second, first]).err(), LINEAGE);
    let mut cells = history(shared(), 3, 1.0, Method::BackwardEuler);
    let third_again = cells.pop().unwrap();
    let _ = cells.pop();
    let first_again = cells.pop().unwrap();
    assert_eq!(
        ExposureLineage::new(&[first_again, third_again]).err(),
        LINEAGE
    );
    // Consecutive steps and meeting clocks, but the second cell continues a
    // history under other loads: its source heights are not this endpoint.
    let own = history(shared(), 1, 1.0, Method::BackwardEuler);
    let mut foreign = history(shared(), 2, 2.0, Method::BackwardEuler);
    let successor = foreign.pop().unwrap();
    assert_eq!(own[0].steps() + 1, successor.steps());
    assert_ne!(
        ExposureLineage::new(&own).unwrap().cells()[0].stage_height()[0],
        ExposureLineage::new(&foreign).unwrap().cells()[0].stage_height()[0]
    );
    let [own] = <[ProbedCell<'_>; 1]>::try_from(own).unwrap();
    assert_eq!(ExposureLineage::new(&[own, successor]).err(), LINEAGE);
    assert_eq!(ExposureLineage::new(&[third]).map(|l| l.count()), Ok(1));
    // The count limit, on one long history.
    let long = history(
        shared(),
        EXPOSURE_COVARIANCE_MAX_CELLS + 1,
        1.0,
        Method::BackwardEuler,
    );
    let admitted = ExposureLineage::new(&long[..EXPOSURE_COVARIANCE_MAX_CELLS]).unwrap();
    assert_eq!(admitted.count(), EXPOSURE_COVARIANCE_MAX_CELLS);
    assert_eq!(ExposureLineage::new(&long).err(), LINEAGE);
}

fn fault<T>(part: ExposurePart) -> Result<T, ExposureRefusal> {
    Err(ExposureRefusal::Acquisition(part))
}

#[test]
fn rectangles_shutters_and_directions_are_admitted_canonically() {
    let origin = [TurnCoordinate::from_word(0); 2];
    assert_eq!(
        ExposureRectangle::new(origin, [0, 1]),
        fault(ExposurePart::Rectangle)
    );
    assert_eq!(
        ExposureRectangle::new(origin, [1, EXPOSURE_TURN_Q64 + 1]),
        fault(ExposurePart::Rectangle)
    );
    let shutter = Some(ExposureRefusal::Acquisition(ExposurePart::Shutter));
    let direction = Some(ExposureRefusal::Acquisition(ExposurePart::Direction));
    assert_eq!(identity_refusal(1, [0.5, 0.5], [1.0, 0.0]), shutter);
    assert_eq!(identity_refusal(2, [1.0, -0.0], [1.0, 0.0]), shutter);
    assert_eq!(identity_refusal(2, [1.0, 0.25], [1.0, 0.0]), None);
    assert_eq!(identity_refusal(3, [1.0, 0.0], [1.0, 0.0]), None);
    assert_eq!(identity_refusal(1, [0.0, 1.0], [f64::NAN, 0.0]), direction);
    assert_eq!(
        identity_refusal(1, [0.0, 1.0], [0.0, f64::NEG_INFINITY]),
        direction
    );
    assert_eq!(identity_refusal(1, [0.0, 1.0], [0.0, -0.0]), direction);
    assert_eq!(identity_refusal(1, [0.0, 1.0], [0.0, 2.0]), None);
}

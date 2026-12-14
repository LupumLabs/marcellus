//! Moment witnesses produced from committed acquisitions and decided by the
//! kernel. References are exact: rational shutter integrals of the committed
//! height words with closed-form window means, pi enclosed. The numerical
//! readout of the same field is only a 1e-7 cross-check.

use super::*;
use navier::free_surface::phase::TurnCoordinate;
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::sync::OnceLock;

const BITS: u32 = 40;

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn zero() -> Q {
    q(0, 1)
}

fn unit(bits: u32) -> Q {
    Q::from_integer(BigInt::from(1) << bits)
}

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

/// Whether the words over `2^bits` contain every value in `[low, high]`.
fn encloses(words: [i64; 2], bits: u32, low: &Q, high: &Q) -> bool {
    Q::from_integer(words[0].into()) / unit(bits) <= *low
        && *high <= Q::from_integer(words[1].into()) / unit(bits)
}

/// `pi` in `[3.14159265358979, 3.14159265358980]`.
fn pi() -> [Q; 2] {
    [
        q(314_159_265_358_979, 100_000_000_000_000),
        q(314_159_265_358_980, 100_000_000_000_000),
    ]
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

/// Consecutive commits from rest, one per duration.
fn history(durations: &[f64], scale: f64, method: Method) -> Vec<ProbedCell<'static>> {
    let mut state = shared().rest(0.0).unwrap();
    let mut probe = ResponseProbe::bind(
        &state,
        [TurnCoordinate::from_word(0); 2],
        DetailDepth::new(1.0).unwrap(),
    );
    durations
        .iter()
        .map(|&duration| {
            let cell = state
                .operator()
                .traction_cell(state.time(), duration, loads(scale), loads(-scale))
                .unwrap();
            let prepared = state
                .prepare(&cell, method, Limits::default(), &mut budget())
                .unwrap();
            probe.commit(prepared, &mut budget()).unwrap()
        })
        .collect()
}

fn time(theta: f64) -> CellLocalTime {
    CellLocalTime::new(theta).unwrap()
}

fn identity(
    cells: &[ProbedCell<'_>],
    mask: [bool; MODES],
    origin: [u64; 2],
    span: [u128; 2],
    shutter: [f64; 2],
) -> ExposureIdentity {
    ExposureIdentity::new(
        ExposureLineage::new(cells).unwrap(),
        HorizontalObservationMask::new(mask),
        ExposureRectangle::new(origin.map(TurnCoordinate::from_word), span).unwrap(),
        shutter.map(time),
        [1.0_f64, 0.0].map(f64::to_bits),
    )
    .unwrap()
}

fn moments(witness: &ExposureWitness) -> MomentEvidence {
    match witness.evidence() {
        ExposureEvidence::Moments(words) => words,
        other => panic!("not moments: {other:?}"),
    }
}

/// Node heights of `mode`, phase `p`, of a committed cell, and their nodes.
fn nodes(cell: &ProbedCell<'_>, mode: usize, p: usize) -> (Vec<Q>, Vec<Q>) {
    let receipt = cell.receipt();
    let mut values = vec![exact(receipt.source()[mode].height[p])];
    for stage in receipt.stages() {
        values.push(exact(stage[mode].height[p]));
    }
    let nodes = if values.len() == 2 {
        vec![zero(), q(1, 1)]
    } else {
        vec![zero(), q(1, 3), q(1, 1)]
    };
    (nodes, values)
}

/// `int_a^b f g` for the Lagrange interpolants of two node sets, exactly.
fn product_integral(nodes: &[Q], f: &[Q], g: &[Q], a: &Q, b: &Q) -> Q {
    let basis = |values: &[Q]| -> Vec<Q> {
        let mut out = vec![zero(); nodes.len()];
        for (i, value) in values.iter().enumerate() {
            let mut term = vec![q(1, 1)];
            for (j, node) in nodes.iter().enumerate() {
                if i != j {
                    let scale = q(1, 1) / (&nodes[i] - node);
                    let mut next = vec![zero(); term.len() + 1];
                    for (k, c) in term.iter().enumerate() {
                        next[k] -= c * node * &scale;
                        next[k + 1] += c * &scale;
                    }
                    term = next;
                }
            }
            for (k, c) in term.iter().enumerate() {
                out[k] += c * value;
            }
        }
        out
    };
    let [u, v] = [basis(f), basis(g)];
    let mut total = zero();
    for (i, x) in u.iter().enumerate() {
        for (j, y) in v.iter().enumerate() {
            let n = (i + j + 1) as i32;
            total += x * y * (b.pow(n) - a.pow(n)) / Q::from_integer(n.into());
        }
    }
    total
}

/// The elapsed-time mean of `f g` over the shutter, `f`, `g` given per cell.
fn shutter_mean(
    cells: &[ProbedCell<'_>],
    shutter: [f64; 2],
    pair: impl Fn(&ProbedCell<'_>, &Q, &Q) -> Q,
) -> Q {
    let count = cells.len();
    let clip = |c: usize| {
        let a = if c == 0 { exact(shutter[0]) } else { zero() };
        let b = if c + 1 == count {
            exact(shutter[1])
        } else {
            q(1, 1)
        };
        (a, b)
    };
    let mut total = zero();
    let mut weight = zero();
    for (c, cell) in cells.iter().enumerate() {
        let (a, b) = clip(c);
        let duration = exact(cell.receipt().duration());
        total += &duration * pair(cell, &a, &b);
        weight += &duration * (&b - &a);
    }
    total / weight
}

/// Elapsed-time mean of `h_(m p) h_(n r)` over the shutter.
fn height_product(
    cells: &[ProbedCell<'_>],
    shutter: [f64; 2],
    first: (usize, usize),
    second: (usize, usize),
) -> Q {
    shutter_mean(cells, shutter, |cell, a, b| {
        let (points, f) = nodes(cell, first.0, first.1);
        let (_, g) = nodes(cell, second.0, second.1);
        product_integral(&points, &f, &g, a, b)
    })
}

#[test]
fn full_torus_witnesses_carry_the_exact_energies() {
    // Direction x over the full torus: distinct waves are orthogonal, so the
    // means and E[r s] are exactly zero and E[s^2], v are k0^2 n_x^2 times
    // the time mean of h_c^2 + h_s^2 of their modes. Two Radau cells of
    // durations 0.125 and 0.0625, the shutter from 1/4 of the first to 3/4
    // of the second.
    let cells = history(&[0.125, 0.0625], 1.0, Method::RadauIIA);
    let shutter = [0.25, 0.75];
    let acquisition = identity(
        &cells,
        [false, true, true],
        [0, 0],
        [EXPOSURE_TURN_Q64; 2],
        shutter,
    );
    let witness = acquisition.moment_witness(BITS).unwrap();
    assert!(*witness.identity() == acquisition);
    let words = moments(&witness);
    assert_eq!(
        [words.retained_mean(), words.omitted_mean(), words.cross()],
        [[0, 0]; 3]
    );
    let k0 = exact(parameters().values()[5]);
    let energy = |mode: usize| {
        let sum = height_product(&cells, shutter, (mode, 0), (mode, 0))
            + height_product(&cells, shutter, (mode, 1), (mode, 1));
        &k0 * &k0 * sum
    };
    // Mode [1, 0] is omitted; [1, 2] is retained with n_x = 1; [0, 2] has none.
    let (t, v) = (energy(0), energy(2));
    assert!(t > zero() && v > zero());
    assert!(encloses(words.omitted_square(), BITS, &t, &t));
    assert!(Q::from_integer(words.retained_variance_upper().unwrap().into()) / unit(BITS) >= v);
    // Readout cross-check: an 8 x 8 grid is exact for these waves, Boole's
    // rule in local time for the quartic integrands.
    let mut mean = 0.0;
    let mut elapsed = 0.0;
    for (c, cell) in cells.iter().enumerate() {
        let receipt = cell.receipt();
        let (a, b) = if c == 0 { (0.25, 1.0) } else { (0.0, 0.75) };
        let duration = receipt.duration();
        let height = |theta: f64, p: usize| {
            let [y0, y1, y2] = [
                receipt.source()[0].height[p],
                receipt.stages()[0][0].height[p],
                receipt.stages()[1][0].height[p],
            ];
            let l0 = (1.0 - theta) * (1.0 - 3.0 * theta);
            let l1 = 4.5 * theta * (1.0 - theta);
            let l2 = 0.5 * theta * (3.0 * theta - 1.0);
            l0 * y0 + l1 * y1 + l2 * y2
        };
        for (k, weight) in [7.0, 32.0, 12.0, 32.0, 7.0].into_iter().enumerate() {
            let theta = a + (b - a) * k as f64 / 4.0;
            let mut values = [ModeCoefficients::ZERO; MODES];
            values[0].height = [height(theta, 0), height(theta, 1)];
            let mut square = 0.0;
            for i in 0..8_u64 {
                for j in 0..8_u64 {
                    let point = [i << 61, j << 61].map(TurnCoordinate::from_word);
                    let slope = shared().readout(&values, point, 1.0).unwrap().gradient[0];
                    square += slope * slope / 64.0;
                }
            }
            mean += duration * (b - a) * weight / 90.0 * square;
        }
        elapsed += duration * (b - a);
    }
    mean /= elapsed;
    let fine = moments(&acquisition.moment_witness(62).unwrap()).omitted_square();
    let middle = (fine[0] / 2 + fine[1] / 2) as f64 / 2f64.powi(62);
    assert!((mean - middle).abs() <= 1e-7 * middle, "{mean} {middle}");
    // DeltaV = t here. The kernel accepts at the upper word and finds a
    // violation one unit below the lower one, both true of t.
    let [low, high] = words.omitted_square();
    assert!(Q::from_integer((low - 1).into()) / unit(BITS) < t);
    for (tolerance, verdict) in [
        (high, ExposureVerdict::Accept),
        (low - 1, ExposureVerdict::Violation),
    ] {
        let claim = ExposureClaim::new(
            acquisition.clone(),
            ExposureTolerance::new(tolerance, BITS).unwrap(),
        );
        assert_eq!(claim.decide(&witness).unwrap().verdict(), verdict);
    }
}

#[test]
fn quarter_strip_witnesses_flip_with_their_origin() {
    // x over a full turn, y over a quarter turn from 0 or 1/4: r is the x slope
    // of mode [1, 0], s that of [1, 2]; E[r s] = +-(2/pi) k0^2 turn with
    // turn = mean(c1 s3 - s1 c3), t = k0^2 mean(c3^2 + s3^2).
    let cells = history(&[0.125], 1.0, Method::BackwardEuler);
    let shutter = [0.0, 1.0];
    let k0 = exact(parameters().values()[5]);
    let k2 = &k0 * &k0;
    let mean = |a, b| height_product(&cells, shutter, a, b);
    let turn = &k2 * (mean((0, 0), (2, 1)) - mean((0, 1), (2, 0)));
    let t = &k2 * (mean((2, 0), (2, 0)) + mean((2, 1), (2, 1)));
    assert!(turn != zero());
    let acquisition = |origin: u64, mask: [bool; MODES]| {
        identity(
            &cells,
            mask,
            [0, origin],
            [EXPOSURE_TURN_Q64, EXPOSURE_TURN_Q64 / 4],
            shutter,
        )
    };
    let quarter = 1_u64 << 62;
    let mask = [true, true, false];
    let witnesses =
        [0, quarter].map(|origin| acquisition(origin, mask).moment_witness(BITS).unwrap());
    let correction = |sign: i64| {
        let [low, high] = pi().map(|p| &t + q(4 * sign, 1) * &turn / p);
        if low <= high {
            [low, high]
        } else {
            [high, low]
        }
    };
    for (witness, sign) in witnesses.iter().zip([1, -1]) {
        let words = moments(witness);
        let cross = pi().map(|p| q(2 * sign, 1) * &turn / p);
        let (low, high) = if cross[0] <= cross[1] {
            (&cross[0], &cross[1])
        } else {
            (&cross[1], &cross[0])
        };
        assert!(encloses(words.cross(), BITS, low, high));
        assert!(encloses(words.omitted_square(), BITS, &t, &t));
    }
    // A tolerance between the two |DeltaV|: exactly one window violates.
    let magnitude = |x: &Q| if *x < zero() { -x } else { x.clone() };
    let size = |sign: i64| {
        let [a, b] = correction(sign);
        magnitude(&a).max(magnitude(&b))
    };
    let eps = (size(1) + size(-1)) / q(2, 1);
    let tolerance = ExposureTolerance::new(
        (&eps * unit(BITS)).floor().to_integer().try_into().unwrap(),
        BITS,
    )
    .unwrap();
    let verdicts = [0, quarter].map(|origin| {
        let claim = ExposureClaim::new(acquisition(origin, mask), tolerance);
        let witness = &witnesses[usize::from(origin != 0)];
        let decision = claim.decide(witness).unwrap();
        let [low, high] = correction(if origin == 0 { 1 } else { -1 });
        assert!(Q::from_integer(decision.interval().lower().into()) / unit(BITS) <= low);
        assert!(high <= Q::from_integer(decision.interval().upper().into()) / unit(BITS));
        decision.verdict()
    });
    assert_ne!(verdicts[0], verdicts[1]);
    assert!(verdicts.iter().all(|v| *v != ExposureVerdict::Unresolved));
    // The shifted window's witness is refused for the original claim; so is
    // the witness of another mask on the same history.
    let claim = ExposureClaim::new(acquisition(0, mask), tolerance);
    assert_eq!(
        claim.decide(&witnesses[1]).unwrap_err(),
        ExposureRefusal::Mismatch(ExposurePart::Rectangle)
    );
    let other = acquisition(0, [true, false, true])
        .moment_witness(BITS)
        .unwrap();
    assert_eq!(
        claim.decide(&other).unwrap_err(),
        ExposureRefusal::Mismatch(ExposurePart::Mask)
    );
    // The retained-all mask leaves no omitted slope and accepts at zero.
    let all = acquisition(0, [true; MODES]);
    let witness = all.moment_witness(BITS).unwrap();
    let words = moments(&witness);
    assert_eq!(
        [words.omitted_mean(), words.cross(), words.omitted_square()],
        [[0, 0]; 3]
    );
    let claim = ExposureClaim::new(all, ExposureTolerance::new(0, BITS).unwrap());
    assert_eq!(
        claim.decide(&witness).unwrap().verdict(),
        ExposureVerdict::Accept
    );
}

#[test]
fn window_means_match_the_readout_in_their_places() {
    // A quarter-turn square from (1/16, 1/8) with direction (1, 1/2): E r of
    // modes [1, 0] and [1, 2] and E s of mode [0, 2] are distinct and
    // nonzero. The readout of the same field, by Simpson's rule on 128
    // intervals per axis and exactly in local time, agrees to 1e-7.
    let cells = history(&[0.125], 1.0, Method::BackwardEuler);
    let direction = [1.0, 0.5];
    let origin = [1_u64 << 60, 1 << 61];
    let span = EXPOSURE_TURN_Q64 / 4;
    let acquisition = ExposureIdentity::new(
        ExposureLineage::new(&cells).unwrap(),
        HorizontalObservationMask::new([true, false, true]),
        ExposureRectangle::new(origin.map(TurnCoordinate::from_word), [span; 2]).unwrap(),
        [time(0.0), time(1.0)],
        direction.map(f64::to_bits),
    )
    .unwrap();
    let words = moments(&acquisition.moment_witness(62).unwrap());
    let middle = |w: [i64; 2]| (w[0] / 2 + w[1] / 2) as f64 / 2f64.powi(62);
    let [r, s] = [words.retained_mean(), words.omitted_mean()].map(middle);
    let receipt = cells[0].receipt();
    let field = |modes: &[usize], theta: f64| {
        let mut values = [ModeCoefficients::ZERO; MODES];
        for &m in modes {
            let [a, b] = [receipt.source()[m].height, receipt.stages()[0][m].height];
            values[m].height = [0, 1].map(|p| (1.0 - theta) * a[p] + theta * b[p]);
        }
        values
    };
    const N: u64 = 128;
    let simpson = |i: u64| match i {
        0 | N => 1.0,
        _ if i % 2 == 1 => 4.0,
        _ => 2.0,
    };
    let mut means = [0.0; 2];
    for theta in [0.0, 1.0] {
        let [retained, omitted] = [field(&[0, 2], theta), field(&[1], theta)];
        for i in 0..=N {
            for j in 0..=N {
                let point = [origin[0] + i * (1 << 55), origin[1] + j * (1 << 55)]
                    .map(TurnCoordinate::from_word);
                let weight = simpson(i) * simpson(j) / (3.0 * N as f64).powi(2) / 2.0;
                for (mean, values) in means.iter_mut().zip([&retained, &omitted]) {
                    let gradient = shared().readout(values, point, 1.0).unwrap().gradient;
                    *mean += weight * (direction[0] * gradient[0] + direction[1] * gradient[1]);
                }
            }
        }
    }
    assert!(
        r.abs() > 1e-6 && s.abs() > 1e-6 && (r - s).abs() > 1e-6,
        "{r} {s}"
    );
    for (readout, witness) in means.into_iter().zip([r, s]) {
        assert!(
            (readout - witness).abs() <= 1e-7 * witness.abs(),
            "{readout} {witness}"
        );
    }
}

#[test]
fn producer_refusals_are_typed_at_the_public_entry() {
    let cells = history(&[0.125], 1.0, Method::BackwardEuler);
    let acquisition = identity(
        &cells,
        [true, false, true],
        [0, 0],
        [EXPOSURE_TURN_Q64; 2],
        [0.0, 1.0],
    );
    assert_eq!(
        acquisition.moment_witness(63).unwrap_err(),
        ExposureMomentRefusal::FractionalBits
    );
    // An off-grid shutter time.
    let tiny = identity(
        &cells,
        [true, false, true],
        [0, 0],
        [EXPOSURE_TURN_Q64; 2],
        [1e-30, 1.0],
    );
    assert_eq!(
        tiny.moment_witness(BITS).unwrap_err(),
        ExposureMomentRefusal::LocalTime
    );
    assert!(
        acquisition
            .moment_witness(EXPOSURE_COVARIANCE_MAX_FRACTIONAL_BITS)
            .is_ok()
    );
}

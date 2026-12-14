//!. Exact finite lower witness for the common metric of B_{±20}.
//!
//! Let y = B_20 x. Checkerboard sign conjugates the two endpoints, so the
//! averaged dissipation splits into Sym(x_j y_jᵀ) on the two colours j.
//! We check the unrestricted chord and, separately, the trace tests for
//! metrics scalar outside a cube. Only the chord bounds unrestricted C_Q.

use navier_arith::hom_poly::{
    HomStatus,
    cyclic::{MetricObstruction, check_metric_exclusion},
};
use num_bigint::BigInt;
use num_rational::BigRational;
use std::{array, collections::BTreeMap};

type Triple = [i128; 3];
const N: i128 = 13;
const GRID: u64 = 1_000_000_000_000_000_000;

fn radius(k: Triple) -> i128 {
    k.into_iter().map(i128::abs).max().unwrap()
}

fn dot(a: Triple, b: Triple) -> i128 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

// lower_N13_certificate.json, integer_input only. Each row gives
// k₀ k₁ k₂ x₀ x₁ x₂ for the lexicographically first cyclic rotation.
// Expand sector 000 on the physical lattice, checking the stabilizers of
// zero coordinates by requiring all repeated images to agree.
fn witness() -> BTreeMap<Triple, Triple> {
    let mut input = BTreeMap::new();
    let mut representatives = 0;
    for row in include_str!("shear_metric/n13.txt").lines() {
        let [a, b, c, u, v, w]: [i128; 6] = row
            .split_ascii_whitespace()
            .map(|s| s.parse().unwrap())
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let mut k = [a, b, c];
        let mut x = [u, v, w];
        assert!(k.into_iter().all(|z| (0..=N).contains(&z)) && radius(k) > 2);
        assert!(k < [b, c, a] && k < [c, a, b]);
        assert!(x != [0; 3] && x.into_iter().all(|z| z.unsigned_abs() < 1 << 51));
        for _ in 0..3 {
            assert!(!input.contains_key(&k));
            representatives += 1;
            for mask in 0..8 {
                let d: Triple = array::from_fn(|j| 1 - 2 * i128::from(mask & (1 << j) != 0));
                let phase: i128 = (0..3)
                    .filter(|&j| k[j] % 2 != 0)
                    .map(|j| d[j] * d[(j + 1) % 3])
                    .product();
                let l = array::from_fn(|r| d[r] * k[r]);
                let value = array::from_fn(|r| phase * d[r] * x[r]);
                assert_eq!(dot(l, value), 0);
                assert_eq!(*input.entry(l).or_insert(value), value);
            }
            k.rotate_left(1);
            x.rotate_left(1);
        }
    }
    assert_eq!((representatives, input.len()), (1386, 9558));
    input
}

// Square the lcm of the possible weights to clear w_l w_k on every edge.
// Reducing d/w leaves precisely the missing factor of w in its denominator.
fn common_scale() -> BigInt {
    let mut d = BigInt::from(20);
    for w in 1..=3 * (N + 1).pow(2) {
        d *= BigRational::new(d.clone(), w.into()).denom();
    }
    &d * &d
}

#[derive(Default)]
struct Moments {
    xx: BigInt,
    xy: BigInt,
    yy: BigInt,
}

type Colours = [Moments; 2];

struct Replay {
    full: Colours,
    cuts: [Colours; 4],
    exit_squares: [BigInt; 2],
}

fn replay() -> Replay {
    let x = witness();
    let scale = common_scale();
    let diagonal = &scale / 20 * 19;
    let mut y = BTreeMap::<Triple, [BigInt; 3]>::new();
    for (&l, &v) in &x {
        for (entry, z) in y.entry(l).or_default().iter_mut().zip(v) {
            *entry += &diagonal * z;
        }
        // Push all six directed edges, including every exit through N+1.
        // L_l v = v was checked above. With |v_r| < 2^51 and |k_r| ≤ 14
        // even the projected integer numerator below has magnitude < 2^66.
        for j in 0..3 {
            let h = (j + 1) % 3;
            for s in [-1, 1] {
                let mut k = l;
                k[j] += s;
                if radius(k) <= 2 {
                    continue;
                }
                let mut z = v.map(|u| s * l[h] * u);
                z[h] += v[j];
                let wk = dot(k, k);
                let kz = dot(k, z);
                // (10/w_l) L_k z in units of 1/scale.
                let denominator = dot(l, l) * wk;
                let factor = &scale / denominator;
                assert_eq!(&factor * denominator, scale);
                let factor = factor * 10;
                for (r, entry) in y.entry(k).or_default().iter_mut().enumerate() {
                    *entry += &factor * (wk * z[r] - k[r] * kz);
                }
            }
        }
    }

    // Scale both x and y so all pairings have the same factor scale².
    assert_eq!(y.len(), 11_536); // Includes exact cancellations.
    let mut full = Colours::default();
    let mut cuts = <[Colours; 4]>::default();
    let mut exits = [0; 2];
    let mut exit_squares = [BigInt::ZERO, BigInt::ZERO];
    let mut nonzero = 0;
    for (k, image) in y {
        let shell = radius(k);
        let colour = k.into_iter().sum::<i128>().rem_euclid(2) as usize;
        if image.iter().any(|z| z != &BigInt::ZERO) {
            nonzero += 1;
            if shell == N + 1 {
                exits[colour] += 1;
            }
        }
        let mut row = Moments::default();
        let input = x.get(&k).copied().unwrap_or_default();
        for (u, v) in input.into_iter().zip(image) {
            let u = &scale * u;
            row.xx += &u * &u;
            row.xy += &u * &v;
            row.yy += &v * &v;
        }
        if shell == N + 1 {
            exit_squares[colour] += &row.yy;
        }
        for (i, cut) in cuts.iter_mut().enumerate() {
            if shell <= 3 + i as i128 {
                cut[colour].xx += &row.xx;
                cut[colour].xy += &row.xy;
                cut[colour].yy += &row.yy;
            }
        }
        full[colour].xx += row.xx;
        full[colour].xy += row.xy;
        full[colour].yy += row.yy;
    }
    assert_eq!((nonzero, exits), (11_430, [96, 72]));
    Replay {
        full,
        cuts,
        exit_squares,
    }
}

fn check_chord(full: &Colours, exit_squares: &[BigInt; 2]) {
    // D± = Σ_j ||x_j ± t_j y_j||² / t_j.
    let mut common = BigRational::from_integer(BigInt::ZERO);
    let mut exits = BigRational::from_integer(BigInt::ZERO);
    let lengths = [436_235_942_587_u64, 285_102_344_663];
    for ((row, length), exit) in full.iter().zip(lengths).zip(exit_squares) {
        let t = BigRational::new(length.into(), 1_000_000_000_000_u64.into());
        exits += &t * exit;
        common += t.recip() * &row.xx + t * &row.yy;
    }
    let cross = (&full[0].xy + &full[1].xy) * 2;
    let plus = &common + &cross;
    let minus = common - cross;
    assert!(plus > BigRational::from_integer(BigInt::ZERO));
    let excludes = |numerator: u64| {
        let q = BigRational::new(numerator.into(), 100_000_000_000_000_000_u64.into());
        minus > &q * &q * &plus
    };
    assert!(excludes(102_851_018_485_454_177));
    assert!(!excludes(102_851_018_485_454_178));

    // Clipping shell fourteen subtracts the same positive mass from D±.
    // The quotient then crosses a threshold the complete witness cannot exclude.
    let between = BigRational::new(
        10_285_101_848_545_417_790_860_518_045_u128.into(),
        BigInt::from(10).pow(28),
    );
    let squared = &between * &between;
    assert!(plus > exits);
    assert!(minus < &squared * &plus);
    assert!(minus - &exits > squared * (plus - exits));
}

// All trace quantities are normalized by ||x||². Return -tr(S) rounded
// down and the two support coefficients rounded up, in units of 10^-18.
fn trace_words(full: &Colours, cut: &Colours) -> (u64, [u64; 2]) {
    let units = BigInt::from(GRID);
    let norm = &full[0].xx + &full[1].xx;
    let trace = &full[0].xy + &full[1].xy;
    let exterior = &trace - &cut[0].xy - &cut[1].xy;
    assert!(trace < BigInt::ZERO);
    let negative_trace = u64::try_from(-trace * &units / &norm).unwrap();

    // Each colour contributes ||P_R x_j|| ||P_R y_j|| to the trace norm.
    // Taking floor(sqrt(floor(a))) + 1 encloses sqrt(a) from above.
    let precision = BigInt::from(10).pow(40);
    let mut upper = BigInt::ZERO;
    for row in cut {
        let a = &row.xx * &row.yy * &precision * &precision;
        let root = (&a / (&norm * &norm)).sqrt() + 1;
        assert!(&root * &root * &norm * &norm >= a);
        upper += root;
    }
    let uncertainty = BigRational::new(2.into(), precision.clone());
    let tau = BigRational::new(upper, precision);
    let extra = BigRational::new(exterior.magnitude().clone().into(), norm);
    let coefficients = [tau.clone(), tau + extra].map(|v| {
        let cap = (&v * &units).ceil();
        // Both ends of the two-root enclosure round to the same word.
        assert_eq!(cap, ((v - &uncertainty) * &units).ceil());
        u64::try_from(cap.to_integer()).unwrap()
    });
    (negative_trace, coefficients)
}

// For a conversion q in units of 10^-11, round δ = (q²-1)/(q²+1) up.
fn delta_ceiling(q: u64) -> u64 {
    let q2 = BigInt::from(q).pow(2);
    let unit = BigInt::from(10).pow(22);
    let delta = BigRational::new(&q2 - &unit, q2 + unit);
    u64::try_from((delta * BigInt::from(GRID)).ceil().to_integer()).unwrap()
}

#[test]
fn two_colour_chord_and_restricted_metric_exclusions() {
    let Replay {
        full,
        cuts,
        exit_squares,
    } = replay();
    check_chord(&full, &exit_squares);

    // R = 3 through 6. Each row gives conversions, expected δ ceilings and
    // expected response caps. The first column of each pair is centered.
    let claims = [
        (
            [103_091_594_287, 102_907_106_923],
            [30_438_266_542_817_971, 28_648_679_141_345_356],
            [2_673_923_093_065_598_593, 2_840_954_147_520_459_400],
        ),
        (
            [102_859_127_044, 102_852_396_390],
            [28_182_702_419_614_096, 28_117_316_481_456_853],
            [2_887_926_877_809_976_033, 2_894_642_661_302_699_193],
        ),
        (
            [102_851_137_672, 102_851_034_604],
            [28_105_087_976_809_988, 28_104_086_659_334_697],
            [2_895_902_119_131_378_231, 2_896_005_296_408_580_718],
        ),
        (
            [102_851_019_498, 102_851_018_720],
            [28_103_939_902_718_095, 28_103_932_344_353_404],
            [2_896_020_419_309_971_016, 2_896_021_198_530_351_159],
        ),
    ];
    for (cut, (q, expected_delta, expected_response)) in cuts.iter().zip(claims) {
        let (deficit_floor, responses) = trace_words(&full, cut);
        let deltas = q.map(delta_ceiling);
        assert_eq!(deficit_floor, 81_389_583_832_726_890);
        assert_eq!(responses, expected_response);
        assert_eq!(deltas, expected_delta);

        let [fixed, movable] = responses.map(|response_cap| MetricObstruction {
            deficit_floor,
            response_cap,
        });
        let [centered, free] = deltas;
        assert_eq!(check_metric_exclusion(fixed, centered, GRID), HomStatus::Ok);
        assert_eq!(check_metric_exclusion(movable, free, GRID), HomStatus::Ok);
        // Moving the exterior scalar adds |tr(Q_R S Q_R)|. The stronger
        // centered exclusion no longer follows from this witness.
        assert_eq!(
            check_metric_exclusion(movable, centered, GRID),
            HomStatus::BracketFailed
        );
    }
}

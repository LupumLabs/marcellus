//! Mask-free space and time tables against independent references: window
//! means of exponentials from their rectangle corners, and exact rational
//! shutter integrals of the interpolated amplitudes.

use super::super::ExposureMomentRefusal;
use super::super::outward::Interval;
use super::super::reference::{self, Real, dyadic, exact, q};
use super::super::space::{BASIS, SpaceTables, space_tables};
use super::super::time::{
    DURATION_BITS, TIME_BITS, TIME_ONE, TimeTables, decode, gram, power_means, ratio, time_tables,
};
use crate::free_surface::phase::TurnCoordinate;
use crate::free_surface::response::exposure_covariance::{
    EXPOSURE_TURN_Q64, ExposureCellWords, ExposureIdentity, ExposureLineage, ExposureRectangle,
};
use crate::free_surface::response::{
    CellLocalTime, HorizontalObservationMask, MODES, Parameters, WAVES,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use proptest::prelude::*;

const TURN: u128 = EXPOSURE_TURN_Q64;
const SPACE_BITS: u32 = 48;

fn width(x: Interval) -> i128 {
    x[1] - x[0]
}

// ---- Fixtures: acquisitions written as words ----

/// One cell: method, duration and node heights `[node][mode][phase]`
/// (source, then stages; an Euler cell ignores node 2).
#[derive(Clone, Debug)]
pub(super) struct Cell {
    pub(super) radau: bool,
    pub(super) duration: f64,
    pub(super) heights: [[[f64; 2]; MODES]; 3],
}

#[derive(Clone, Debug)]
pub(super) struct Fixture {
    pub(super) k0: f64,
    pub(super) direction: [f64; 2],
    pub(super) cells: Vec<Cell>,
    pub(super) mask: [bool; MODES],
    pub(super) origin: [u64; 2],
    pub(super) span: [u128; 2],
    pub(super) shutter: [f64; 2],
}

impl Cell {
    pub(super) fn words(&self, steps: u64) -> ExposureCellWords {
        let bits = |node: usize| self.heights[node].map(|mode| mode.map(f64::to_bits));
        let stages = if self.radau { 2 } else { 1 };
        ExposureCellWords {
            steps,
            start: 0,
            duration: self.duration.to_bits(),
            stage_times: [1.0_f64.to_bits(); 2],
            stages,
            source_height: bits(0),
            stage_height: [bits(1), if self.radau { bits(2) } else { [[0; 2]; MODES] }],
        }
    }
}

impl Fixture {
    /// The identity these words denote, built directly: adjacency is the
    /// lineage constructor's concern, not the producer's.
    pub(super) fn identity(&self) -> ExposureIdentity {
        ExposureIdentity {
            lineage: ExposureLineage {
                parameters: Parameters::new([1.0, 1.0, 0.1, 1.0, 0.2, self.k0]).unwrap(),
                cells: (0..self.cells.len())
                    .map(|c| self.cells[c].words(c as u64 + 1))
                    .collect(),
            },
            mask: HorizontalObservationMask::new(self.mask),
            rectangle: ExposureRectangle::new(
                self.origin.map(TurnCoordinate::from_word),
                self.span,
            )
            .unwrap(),
            shutter: self.shutter.map(|t| CellLocalTime::new(t).unwrap()),
            direction: self.direction.map(f64::to_bits),
        }
    }
}

// ---- Exact time reference ----

type Poly = Vec<Q>;

fn poly_mul(a: &Poly, b: &Poly) -> Poly {
    let mut out = vec![q(0, 1); a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

fn integral(p: &Poly, from: &Q, to: &Q) -> Q {
    let mut total = q(0, 1);
    for (k, c) in p.iter().enumerate() {
        let n = k as i32 + 1;
        total += c * (to.pow(n) - from.pow(n)) / Q::from_integer(n.into());
    }
    total
}

/// The interpolant through `(node, value)` in powers of `theta`, by the
/// Lagrange product formula.
fn interpolant(nodes: &[Q], values: &[Q]) -> Poly {
    let mut out = vec![q(0, 1)];
    for (a, value) in values.iter().enumerate() {
        let mut basis = vec![q(1, 1)];
        for (b, node) in nodes.iter().enumerate() {
            if a != b {
                let scale = Q::from_integer(1.into()) / (&nodes[a] - node);
                basis = poly_mul(&basis, &vec![-node * &scale, scale]);
            }
        }
        let term: Poly = basis.iter().map(|c| c * value).collect();
        if term.len() > out.len() {
            out.resize(term.len(), q(0, 1));
        }
        for (k, c) in term.into_iter().enumerate() {
            out[k] += c;
        }
    }
    out
}

/// Exact `[mean[b], pair[a][b]]` of the interpolated slope amplitudes under
/// the elapsed-time weight, read from the identity's words.
pub(super) fn exact_time(identity: &ExposureIdentity) -> (Vec<Q>, Vec<Vec<Q>>) {
    let cells = &identity.lineage.cells;
    let count = cells.len();
    let k0 = exact(identity.lineage.parameters.bits()[5]);
    let d = identity.direction.map(exact);
    let factor: Vec<Q> = WAVES
        .iter()
        .map(|n| {
            &k0 * (&d[0] * Q::from_integer(n[0].into()) + &d[1] * Q::from_integer(n[1].into()))
        })
        .collect();
    let [open, close] = identity.shutter.map(|t| exact(t.bits()));
    let times = |c: usize| {
        let start = if c == 0 { open.clone() } else { q(0, 1) };
        let stop = if c + 1 == count {
            close.clone()
        } else {
            q(1, 1)
        };
        (start, stop)
    };
    let total: Q = (0..count)
        .map(|c| {
            let (start, stop) = times(c);
            exact(cells[c].duration) * (stop - start)
        })
        .sum();
    let mut mean = vec![q(0, 1); BASIS];
    let mut pair = vec![vec![q(0, 1); BASIS]; BASIS];
    for (c, cell) in cells.iter().enumerate() {
        let (start, stop) = times(c);
        let weight = exact(cell.duration) / &total;
        let nodes: Vec<Q> = if cell.stages == 2 {
            vec![q(0, 1), q(1, 3), q(1, 1)]
        } else {
            vec![q(0, 1), q(1, 1)]
        };
        let height = |node: usize, b: usize| {
            let words = if node == 0 {
                cell.source_height
            } else {
                cell.stage_height[node - 1]
            };
            exact(words[b / 2][b % 2])
        };
        let amplitude: Vec<Poly> = (0..BASIS)
            .map(|b| {
                let values: Vec<Q> = (0..nodes.len())
                    .map(|node| &factor[b / 2] * height(node, b))
                    .collect();
                interpolant(&nodes, &values)
            })
            .collect();
        for a in 0..BASIS {
            mean[a] += &weight * integral(&amplitude[a], &start, &stop);
            for b in 0..BASIS {
                pair[a][b] +=
                    &weight * integral(&poly_mul(&amplitude[a], &amplitude[b]), &start, &stop);
            }
        }
    }
    (mean, pair)
}

fn inside(words: Interval, bits: u32, x: &Q) -> bool {
    Real::exact(x).inside(words, bits)
}

// ---- Independent space reference: window means from rectangle corners ----

#[derive(Clone)]
struct Complex(Real, Real);

impl Complex {
    fn mul(&self, o: &Complex) -> Complex {
        Complex(
            self.0.mul(&o.0).sub(&self.1.mul(&o.1)),
            self.0.mul(&o.1).add(&self.1.mul(&o.0)),
        )
    }
    fn add(&self, o: &Complex) -> Complex {
        Complex(self.0.add(&o.0), self.1.add(&o.1))
    }
    /// Times `i sigma` (`gamma` of a cosine coefficient) or one.
    fn times_gamma(&self, phase: usize, sigma: i64) -> Complex {
        if phase == 0 {
            Complex(self.1.scale(-sigma), self.0.scale(sigma))
        } else {
            self.clone()
        }
    }
}

/// Mean of `e^(2 pi i k x)` over `[o, o + s]` turns: one, zero at an integer
/// `k s`, else `(e^(2 pi i k (o + s)) - e^(2 pi i k o)) / (2 pi i k s)`.
fn axis_mean(k: i64, origin: &Q, span: &Q) -> Complex {
    if k == 0 {
        return Complex(Real::integer(1), Real::zero());
    }
    let kq = Q::from_integer(k.into());
    if (&kq * span).is_integer() {
        return Complex(Real::zero(), Real::zero());
    }
    let (c1, s1) = reference::turn(&(&kq * (origin + span)));
    let (c0, s0) = reference::turn(&(&kq * origin));
    let scale = reference::pi().scale(2 * k.abs()).mul_q(span).recip();
    let sign = k.signum();
    // (re + i im) / i = im - i re.
    Complex(
        s1.sub(&s0).mul(&scale).scale(sign),
        c0.sub(&c1).mul(&scale).scale(sign),
    )
}

fn rectangle_mean(k: [i64; 2], origin: &[Q; 2], span: &[Q; 2]) -> Complex {
    axis_mean(k[0], &origin[0], &span[0]).mul(&axis_mean(k[1], &origin[1], &span[1]))
}

/// `(mean[b], pair[a][b])` of the unit slope shapes `phi_b`, from
/// `phi_(i0) = (sqrt 2 / 2) sum_sigma (i sigma) e^(i sigma theta_i)` and
/// `phi_(i1) = (sqrt 2 / 2) sum_sigma e^(i sigma theta_i)`.
pub(super) fn exact_space(origin: [u64; 2], span: [u128; 2]) -> (Vec<Real>, Vec<Vec<Real>>) {
    let o = origin.map(|w| dyadic(w as i128, 64));
    let s = span.map(|w| Q::new(BigInt::from(w), BigInt::from(1) << 64));
    let wave = |i: usize, sigma: i64| WAVES[i].map(|k| sigma * i64::from(k));
    let mut mean = Vec::new();
    for b in 0..BASIS {
        let mut total = Complex(Real::zero(), Real::zero());
        for sigma in [1, -1] {
            total =
                total.add(&rectangle_mean(wave(b / 2, sigma), &o, &s).times_gamma(b % 2, sigma));
        }
        mean.push(total.0.mul(&reference::sqrt_two()).div_int(2));
    }
    let mut pair = vec![vec![Real::zero(); BASIS]; BASIS];
    for (a, row) in pair.iter_mut().enumerate() {
        for (b, entry) in row.iter_mut().enumerate() {
            let mut total = Complex(Real::zero(), Real::zero());
            for sigma in [1, -1] {
                for tau in [1, -1] {
                    let k = [0, 1].map(|x| wave(a / 2, sigma)[x] + wave(b / 2, tau)[x]);
                    let term = rectangle_mean(k, &o, &s)
                        .times_gamma(a % 2, sigma)
                        .times_gamma(b % 2, tau);
                    total = total.add(&term);
                }
            }
            *entry = total.0.div_int(2);
        }
    }
    (mean, pair)
}

fn check_space(origin: [u64; 2], span: [u128; 2]) -> [i128; 2] {
    let tables =
        space_tables(&ExposureRectangle::new(origin.map(TurnCoordinate::from_word), span).unwrap());
    let (mean, pair) = exact_space(origin, span);
    let mut worst = [0, 0];
    for (a, row) in pair.iter().enumerate() {
        assert!(
            mean[a].inside(tables.mean[a], SPACE_BITS),
            "mean {a} {origin:?} {span:?}"
        );
        worst[0] = worst[0].max(width(tables.mean[a]));
        for (b, exact) in row.iter().enumerate() {
            assert_eq!(tables.pair[a][b], tables.pair[b][a]);
            assert!(
                exact.inside(tables.pair[a][b], SPACE_BITS),
                "pair {a} {b} {origin:?} {span:?}"
            );
            worst[1] = worst[1].max(width(tables.pair[a][b]));
        }
    }
    worst
}

#[test]
fn the_full_torus_space_tables_are_exact() {
    // Every window factor of a nonzero wavevector vanishes: zero means and
    // the identity Gram, phi_b being orthonormal over the torus.
    let tables = space_tables(
        &ExposureRectangle::new([TurnCoordinate::from_word(77); 2], [TURN; 2]).unwrap(),
    );
    let one = 1_i128 << SPACE_BITS;
    let mut expected = SpaceTables {
        mean: [[0; 2]; BASIS],
        pair: [[[0; 2]; BASIS]; BASIS],
    };
    for (b, row) in expected.pair.iter_mut().enumerate() {
        row[b] = [one, one];
    }
    assert_eq!(tables, expected);
}

#[test]
fn space_tables_enclose_corner_means_at_adversarial_rectangles() {
    let mut worst = [0, 0];
    let cases: [([u64; 2], [u128; 2]); 8] = [
        ([1 << 62, 0], [1 << 63, TURN]),
        ([0, 0], [1 << 63, TURN]),
        ([0, 0], [1, 1]),
        ([u64::MAX, 3], [3, TURN - 1]),
        ([5 << 60, 7 << 59], [TURN / 3, TURN / 5]),
        ([0, 1 << 63], [TURN - 1, 2]),
        // Taylor and quotient branches of every window factor near A = 1/2.
        ([123, 456], [(1 << 63) / 7, (1 << 63) / 12]),
        ([1 << 61, 3 << 61], [(1 << 63) / 6, (1 << 63) / 13]),
    ];
    for (origin, span) in cases {
        let found = check_space(origin, span);
        worst = [worst[0].max(found[0]), worst[1].max(found[1])];
    }
    eprintln!(
        "space worst widths: mean {} pair {} (2^-48)",
        worst[0], worst[1]
    );
    assert!(worst[0] <= 1 << 10 && worst[1] <= 1 << 11, "{worst:?}");
}

#[test]
fn sub_rectangle_tables_keep_their_cross_terms() {
    // On the quarter strip the products of distinct modes do not average out:
    // a producer that zeroed them by torus orthogonality would be wrong.
    let tables = space_tables(
        &ExposureRectangle::new(
            [
                TurnCoordinate::from_word(1 << 62),
                TurnCoordinate::from_word(0),
            ],
            [1 << 63, TURN],
        )
        .unwrap(),
    );
    let nonzero = |x: Interval| x[0] > 0 || x[1] < 0;
    assert!(nonzero(tables.pair[2][4]), "{:?}", tables.pair[2][4]);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn space_tables_enclose_corner_means(
        origin in prop::array::uniform2(any::<u64>()),
        span in prop::array::uniform2(prop_oneof![1_u128..=TURN, Just(TURN), 1_u128..(1 << 20)]),
    ) {
        let found = check_space(origin, span);
        prop_assert!(found[0] <= 1 << 10 && found[1] <= 1 << 11, "{:?}", found);
    }
}

// ---- Time kernels ----

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn masses_are_the_outward_rounding_of_the_exact_ratio(
        pair in prop::array::uniform2(prop_oneof![1_i128..=i128::MAX, 1_i128..(1 << 20), Just(i128::MAX)]),
        zero in any::<bool>(),
        bits in 0_u32..=62,
    ) {
        let total = pair[0].max(pair[1]);
        let w = if zero { 0 } else { pair[0].min(pair[1]) };
        let found = ratio(w, total, bits);
        let exact = Q::new(BigInt::from(w) << bits, BigInt::from(total));
        prop_assert_eq!(BigInt::from(found[0]), exact.floor().to_integer());
        prop_assert_eq!(BigInt::from(found[1]), exact.ceil().to_integer());
    }

    #[test]
    fn power_means_and_grams_enclose_the_exact_cell_means(
        theta in prop::array::uniform2(0_i128..=TIME_ONE),
        radau in any::<bool>(),
    ) {
        let times = [theta[0].min(theta[1]), theta[0].max(theta[1])];
        let [start, stop] = times.map(|t| dyadic(t, TIME_BITS));
        let means = power_means(times);
        for (l, mean) in means.iter().enumerate() {
            let n = l as i32 + 1;
            let exact = if start == stop {
                start.pow(l as i32)
            } else {
                (stop.pow(n) - start.pow(n)) / ((&stop - &start) * Q::from_integer(n.into()))
            };
            prop_assert!(inside(*mean, TIME_BITS, &exact), "M{} {:?}", l, mean);
            prop_assert!(width(*mean) <= 8);
        }
        let nodes: Vec<Q> = if radau { vec![q(0, 1), q(1, 3), q(1, 1)] } else { vec![q(0, 1), q(1, 1)] };
        let basis: Vec<Poly> = (0..nodes.len())
            .map(|a| interpolant(&nodes, &(0..nodes.len()).map(|b| q(i64::from(a == b), 1)).collect::<Vec<_>>()))
            .collect();
        let found = gram(if radau { 2 } else { 1 }, &means);
        let cell_mean = |p: &Poly| if start == stop {
            p.iter().enumerate().map(|(k, c)| c * start.pow(k as i32)).sum::<Q>()
        } else {
            integral(p, &start, &stop) / (&stop - &start)
        };
        for a in 0..nodes.len() {
            prop_assert!(inside(found.mean[a], TIME_BITS, &cell_mean(&basis[a])));
            for b in 0..nodes.len() {
                prop_assert!(inside(found.pair[a][b], TIME_BITS, &cell_mean(&poly_mul(&basis[a], &basis[b]))));
                prop_assert!(width(found.pair[a][b]) <= 1 << 10);
            }
        }
    }
}

#[test]
fn local_time_and_duration_words_decode_exactly() {
    assert_eq!(decode(f64::NAN.to_bits()), None);
    assert_eq!(decode(f64::INFINITY.to_bits()), None);
    let tiny = decode(5e-324_f64.to_bits()).unwrap();
    assert_eq!((tiny.mantissa, tiny.exponent), (1, -1074));
    let one = decode(1.0_f64.to_bits()).unwrap();
    assert_eq!(
        (one.mantissa, one.exponent, one.negative),
        (1 << 52, -52, false)
    );
    assert!(decode((-0.0_f64).to_bits()).unwrap().negative);
}

/// A word-level fixture with the given cells and shutter on a quarter strip.
fn strip(cells: Vec<Cell>, shutter: [f64; 2]) -> Fixture {
    Fixture {
        k0: 0.7,
        direction: [0.6, -1.3],
        cells,
        mask: [true, false, true],
        origin: [1 << 62, 3],
        span: [1 << 63, TURN],
        shutter,
    }
}

fn smooth_cell(radau: bool, duration: f64, seed: f64) -> Cell {
    let mut heights = [[[0.0; 2]; MODES]; 3];
    for (node, values) in heights.iter_mut().enumerate() {
        for (mode, phases) in values.iter_mut().enumerate() {
            for (phase, value) in phases.iter_mut().enumerate() {
                *value = seed * (1.0 + node as f64) / (3.0 + mode as f64 + 2.0 * phase as f64)
                    - 0.01 * (mode as f64 - phase as f64);
            }
        }
    }
    Cell {
        radau,
        duration,
        heights,
    }
}

fn check_time(fixture: &Fixture) -> TimeTables {
    let tables = time_tables(&fixture.identity()).unwrap();
    let (mean, pair) = exact_time(&fixture.identity());
    for (a, row) in pair.iter().enumerate() {
        assert!(inside(tables.mean[a], TIME_BITS, &mean[a]), "mean {a}");
        for (b, exact) in row.iter().enumerate() {
            assert_eq!(tables.pair[a][b], tables.pair[b][a]);
            assert!(inside(tables.pair[a][b], TIME_BITS, exact), "pair {a} {b}");
        }
    }
    tables
}

fn worst_width(tables: &TimeTables) -> i128 {
    let mut worst = 0;
    for (&mean, row) in tables.mean.iter().zip(&tables.pair) {
        worst = worst.max(width(mean));
        for &entry in row {
            worst = worst.max(width(entry));
        }
    }
    worst
}

#[test]
fn time_tables_weight_unequal_clipped_cells_by_their_durations() {
    // Three cells of durations 0.1, 0.3, 0.05: the first exposed from 0.75,
    // the last to 0.25, the middle one in full; Radau, Euler, Radau.
    let cells = vec![
        smooth_cell(true, 0.1, 0.03),
        smooth_cell(false, 0.3, -0.02),
        smooth_cell(true, 0.05, 0.05),
    ];
    let tables = check_time(&strip(cells.clone(), [0.75, 0.25]));
    // Equal weights per local time would be wrong by far more than the width.
    let mut equal = strip(cells, [0.75, 0.25]);
    for cell in &mut equal.cells {
        cell.duration = 0.125;
    }
    let (_, pair) = exact_time(&equal.identity());
    assert!(!inside(tables.pair[0][0], TIME_BITS, &pair[0][0]));
    eprintln!("time worst width: {} (2^-62)", worst_width(&tables));
    assert!(worst_width(&tables) <= 1 << 20);
}

#[test]
fn zero_measure_end_cells_contribute_nothing() {
    // The first cell opens at 1 and the last closes at 0: only the middle
    // cell is exposed, so the tables equal the middle cell's alone.
    let cells = vec![
        smooth_cell(true, 0.1, 0.9),
        smooth_cell(true, 0.3, -0.02),
        smooth_cell(false, 0.05, 0.7),
    ];
    let tables = check_time(&strip(cells.clone(), [1.0, 0.0]));
    let alone = check_time(&strip(vec![cells[1].clone()], [0.0, 1.0]));
    let (mean, pair) = exact_time(&strip(vec![cells[1].clone()], [0.0, 1.0]).identity());
    for (a, row) in pair.iter().enumerate() {
        assert!(inside(tables.mean[a], TIME_BITS, &mean[a]));
        for (b, exact) in row.iter().enumerate() {
            assert!(inside(tables.pair[a][b], TIME_BITS, exact));
        }
    }
    assert!(worst_width(&tables) <= 2 * worst_width(&alone) + 64);
}

#[test]
fn constant_amplitudes_have_exact_cell_means() {
    // Equal node values: the interpolant is constant and its time mean is the
    // value itself, however the cells are clipped or weighted.
    let mut cell = smooth_cell(true, 0.3, 0.0);
    cell.heights = [[[0.03125, -0.0625], [0.0, 0.015625], [0.5, 0.25]]; 3];
    let fixture = strip(vec![cell.clone(), cell], [0.5, 0.5]);
    let tables = check_time(&fixture);
    let (mean, _) = exact_time(&fixture.identity());
    for (found, exact) in tables.mean.iter().zip(&mean) {
        assert!(width(*found) <= 1 << 18, "{found:?}");
        assert!(inside(*found, TIME_BITS, exact));
    }
}

/// Arbitrary binary64 heights and durations on a common 57-bit grid.
pub(super) fn fixtures() -> impl Strategy<Value = Fixture> {
    let height = prop_oneof![-0.2_f64..0.2, Just(0.0), Just(-0.0), Just(1e-30)];
    let cell = (
        any::<bool>(),
        prop::sample::select(vec![0.125, 0.1, 0.15, 0.3, 0.05, 0.0625]),
        prop::array::uniform3(prop::array::uniform3(prop::array::uniform2(height))),
    )
        .prop_map(|(radau, duration, heights)| Cell {
            radau,
            duration,
            heights,
        });
    (
        prop::sample::select(vec![0.7, 1.0, 2.5, 0.0628]),
        prop::array::uniform2(-2.0_f64..2.0),
        prop::collection::vec(cell, 1..=4),
        prop::array::uniform3(any::<bool>()),
        prop::array::uniform2(any::<u64>()),
        prop::array::uniform2(1_u128..=TURN),
        prop::array::uniform2(0_u32..=(1 << 20)),
    )
        .prop_map(|(k0, direction, cells, mask, origin, span, shutter)| {
            let mut shutter = shutter.map(|t| f64::from(t) / f64::from(1 << 20));
            if cells.len() == 1 && shutter[0] >= shutter[1] {
                shutter = [shutter[1].min(shutter[0]), shutter[0].max(shutter[1])];
                if shutter[0] == shutter[1] {
                    shutter = [0.0, 1.0];
                }
            }
            if cells.len() == 2 && shutter == [1.0, 0.0] {
                shutter = [0.5, 0.5];
            }
            Fixture {
                k0,
                direction,
                cells,
                mask,
                origin,
                span,
                shutter,
            }
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn time_tables_enclose_the_exact_shutter_integrals(fixture in fixtures()) {
        let tables = check_time(&fixture);
        prop_assert!(worst_width(&tables) <= 1 << 20, "{}", worst_width(&tables));
    }
}

// ---- Refusals ----

fn refusal(fixture: &Fixture) -> ExposureMomentRefusal {
    time_tables(&fixture.identity()).unwrap_err()
}

#[test]
fn time_refusals_are_typed() {
    use ExposureMomentRefusal as R;
    let base = strip(
        vec![smooth_cell(true, 0.1, 0.03), smooth_cell(false, 0.3, 0.01)],
        [0.5, 0.5],
    );
    assert!(time_tables(&base.identity()).is_ok());
    // A nonfinite height in the second cell, and an amplitude at 2^12.
    let mut nan = base.clone();
    nan.cells[1].heights[1][2][1] = f64::NAN;
    assert_eq!(refusal(&nan), R::Height { cell: 1 });
    let mut large = base.clone();
    large.k0 = 1.0;
    large.direction = [1.0, 0.0];
    large.cells[0].heights[0][0][0] = 4096.0;
    assert_eq!(refusal(&large), R::Amplitude { cell: 0 });
    large.cells[0].heights[0][0][0] = 4095.0;
    assert!(time_tables(&large.identity()).is_ok());
    // Axis terms of 6000 that cancel: d . (1, 2) = 0 leaves a zero amplitude,
    // which is admitted, while d . (1, 0) = 2 doubles mode 0 past 2^12.
    let mut cancel = base.clone();
    cancel.k0 = 1.0;
    cancel.direction = [2.0, -1.0];
    cancel.cells[1].heights[0][2] = [3000.0, -3000.0];
    assert!(time_tables(&cancel.identity()).is_ok());
    cancel.cells[1].heights[0][0] = [2048.0, 0.0];
    assert_eq!(refusal(&cancel), R::Amplitude { cell: 1 });
    // At the 2^74 cut of an axis term: unit heights in mode (1, 2) only, so
    // d . (1, 2) = 0 again. Terms of 2^73 shift left to the last admitted
    // word and cancel exactly; 2^74 and 2^200 are refused, not shifted out.
    let mut edge = base.clone();
    edge.k0 = 1.0;
    for cell in &mut edge.cells {
        cell.heights = [[[0.0; 2], [0.0; 2], [1.0, -1.0]]; 3];
    }
    edge.direction = [2f64.powi(73), -2f64.powi(72)];
    let tables = time_tables(&edge.identity()).unwrap();
    let zero = TimeTables {
        mean: [[0; 2]; BASIS],
        pair: [[[0; 2]; BASIS]; BASIS],
    };
    assert_eq!(tables, zero);
    for exponent in [74, 200] {
        edge.direction = [2f64.powi(exponent), -2f64.powi(exponent - 1)];
        assert_eq!(refusal(&edge), R::Amplitude { cell: 0 });
    }
    // Euler cells ignore the second stage words.
    let mut ignored = base.clone();
    ignored.cells[1].heights[2][0][0] = f64::NAN;
    assert!(time_tables(&ignored.identity()).is_ok());
    // Durations: nonpositive, and a spread past the 57-bit grid.
    let mut negative = base.clone();
    negative.cells[1].duration = -0.3;
    assert_eq!(refusal(&negative), R::Duration { cell: 1 });
    let mut spread = base.clone();
    // 0.1 uses bits 2^-4 down to 2^-55: scaled by 2^6 the joint span is 58.
    spread.cells[0].duration = 0.1;
    spread.cells[1].duration = 0.1 * 2f64.powi(DURATION_BITS - 51);
    assert_eq!(refusal(&spread), R::DurationGrid);
    spread.cells[1].duration = 0.1 * 2f64.powi(DURATION_BITS - 52);
    assert!(time_tables(&spread.identity()).is_ok());
    // A local time off the Q62 grid, one on it.
    let mut tiny = base.clone();
    tiny.shutter[0] = 3.0 * 2f64.powi(-63);
    assert_eq!(refusal(&tiny), R::LocalTime);
    tiny.shutter[0] = 3.0 * 2f64.powi(-62);
    assert!(time_tables(&tiny.identity()).is_ok());
    // Words no constructor admits are still refused.
    let mut identity = base.identity();
    identity.lineage.parameters = Parameters {
        bits: [
            1.0_f64.to_bits(),
            1.0_f64.to_bits(),
            0.1_f64.to_bits(),
            1.0_f64.to_bits(),
            0.2_f64.to_bits(),
            f64::NAN.to_bits(),
        ],
    };
    assert_eq!(time_tables(&identity), Err(R::Wavenumber));
    let mut identity = base.identity();
    identity.direction[1] = f64::INFINITY.to_bits();
    assert_eq!(time_tables(&identity), Err(R::Direction));
    let mut identity = base.identity();
    identity.lineage.cells[0].stages = 3;
    assert_eq!(time_tables(&identity), Err(R::Lineage));
    let mut identity = base.identity();
    identity.lineage.cells = Box::new([]);
    assert_eq!(time_tables(&identity), Err(R::Lineage));
    let mut closed = base.clone();
    closed.shutter = [1.0, 0.0];
    assert_eq!(refusal(&closed), R::Weight);
    let mut reversed = strip(vec![smooth_cell(true, 0.1, 0.03)], [0.5, 0.25]);
    assert_eq!(refusal(&reversed), R::LocalTime);
    reversed.shutter = [0.25, 0.25];
    assert_eq!(refusal(&reversed), R::Weight);
}

#[test]
fn the_longest_lineage_on_the_widest_duration_grid_keeps_its_weights() {
    // 256 fully exposed cells: 255 of duration 2 - 2^-52, whose word on the
    // grid 2^-56 is just below 2^57, and one of 2^-56. The weight sum is
    // 255 (2^57 - 16) 2^62 + 2^62, just below 2^127.
    let mut cells = vec![smooth_cell(false, 2.0 - 2f64.powi(-52), 0.02); 256];
    cells[100] = smooth_cell(true, 2f64.powi(-56), 0.05);
    for (c, cell) in cells.iter_mut().enumerate() {
        cell.heights[1][0][0] += c as f64 / 1024.0;
    }
    let fixture = strip(cells, [0.0, 1.0]);
    check_time(&fixture);
    // One more bit of spread is refused.
    let mut wider = fixture.clone();
    wider.cells[100].duration = 2f64.powi(-57);
    assert_eq!(refusal(&wider), ExposureMomentRefusal::DurationGrid);
}

#[test]
fn masses_use_duration_words_not_clock_differences() {
    // Cells starting at 2^53: the clock words of consecutive ends differ by 2
    // and 2, while the durations 1.5 and 3.0 weight them 1 : 2.
    let cells = vec![
        smooth_cell(false, 1.5, 0.04),
        smooth_cell(false, 3.0, -0.03),
    ];
    let fixture = strip(cells, [0.0, 1.0]);
    let mut identity = fixture.identity();
    let start = 2f64.powi(53);
    let ends = [start + 1.5, start + 1.5 + 3.0];
    assert_eq!([ends[0] - start, ends[1] - ends[0]], [2.0, 2.0]);
    identity.lineage.cells[0].start = start.to_bits();
    identity.lineage.cells[0].stage_times = [ends[0].to_bits(); 2];
    identity.lineage.cells[1].start = ends[0].to_bits();
    identity.lineage.cells[1].stage_times = [ends[1].to_bits(); 2];
    let tables = time_tables(&identity).unwrap();
    let (mean, pair) = exact_time(&identity);
    let mut clock = fixture.clone();
    clock.cells[0].duration = 2.0;
    clock.cells[1].duration = 2.0;
    let (_, clocked) = exact_time(&clock.identity());
    assert!(inside(tables.pair[0][0], TIME_BITS, &pair[0][0]));
    assert!(inside(tables.mean[1], TIME_BITS, &mean[1]));
    assert!(!inside(tables.pair[0][0], TIME_BITS, &clocked[0][0]));
}

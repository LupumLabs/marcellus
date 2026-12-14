//! Independent replay for Navier.UnitSignCapture.Shear and an adjoint reference.
//! Floating-point searches only propose thresholds and sample points.

use navier_arith::unit_sign::{
    DyadicLeaf, UnitPoint, UnitRefutationRefusal, UnitSignCertificate, UnitSignClaim,
    UnitSignRefusal, propose_leaves, refute_unit_sign, verify_unit_sign,
};
use std::num::NonZeroU16;

const SCALE: u64 = 1_000_000_000_000;

#[derive(Clone, Copy, Debug)]
struct Shear {
    numerator: i16,
    denominator: NonZeroU16,
}

impl Shear {
    fn integer(value: i16) -> Self {
        Self {
            numerator: value,
            denominator: NonZeroU16::MIN,
        }
    }

    fn amplitude(self) -> f64 {
        f64::from(self.numerator) / f64::from(self.denominator.get())
    }

    // 180 b² SCALE (n/SCALE − gain(a/b,x)). The largest product is
    // 180 b² n < 2^104 over the entire input types.
    fn margin(self, n: u64) -> [i128; 11] {
        let a2 = i128::from(self.numerator).pow(2);
        let b2 = i128::from(self.denominator.get()).pow(2);
        let d = i128::from(SCALE);
        [
            180 * b2 * i128::from(n),
            0,
            -45 * a2 * d,
            90 * a2 * d,
            -(180 * b2 + 46 * a2) * d,
            0,
            0,
            2 * a2 * d,
            0,
            0,
            -a2 * d,
        ]
    }
}

proptest::proptest! {
    #[test]
    fn integer_margin_matches_the_unexpanded_row(
        a in proptest::num::i16::ANY, b in 1u16..=u16::MAX,
        n in proptest::num::u64::ANY, x in 0u16..=10_000
    ) {
        use num_rational::BigRational;
        let int = |v:i128| BigRational::from_integer(v.into());
        let shear = Shear { numerator: a, denominator: NonZeroU16::new(b).unwrap() };
        let x = BigRational::new(x.into(), 10_000.into());
        let evaluated = shear.margin(n).iter().rev().fold(int(0), |acc,&c| acc*&x + int(c));
        let a = BigRational::new(a.into(), b.into());
        let gain = x.pow(4) + (&a * (&x-x.pow(2))/int(2)).pow(2)
            + (&a * (x.pow(2)-x.pow(5))/int(6)).pow(2)/int(5);
        let expected = int(180)*int(b.into()).pow(2)*(int(n.into())-int(SCALE.into())*gain);
        proptest::prop_assert_eq!(evaluated,expected);
    }
}

fn cover(p: &[i128]) -> Vec<DyadicLeaf> {
    let mut leaves = vec![DyadicLeaf { depth: 0, index: 0 }; 64];
    let count = propose_leaves(p, 48, &mut leaves).expect("positive margin cover");
    leaves.truncate(count);
    leaves
}

fn upper(p: &[i128], leaves: &[DyadicLeaf]) -> Result<(), UnitSignRefusal> {
    let cert = UnitSignCertificate {
        scale: 1,
        left_order: 0,
        right_order: 0,
        root: &[1],
        factor: p,
        leaves,
    };
    verify_unit_sign(UnitSignClaim::Positive, p, &cert).map(|_| ())
}

#[derive(Clone, Copy, Debug)]
struct Proposal {
    shear: Shear,
    floor: u64,
    point: UnitPoint,
}

impl Proposal {
    fn replay(self, leaves: &[DyadicLeaf]) {
        let lo = self.shear.margin(self.floor);
        let hi = self.shear.margin(self.floor + 1);
        refute_unit_sign(UnitSignClaim::Nonnegative, &lo, self.point).expect("attainable lower");
        upper(&hi, leaves).expect("uniform upper");
    }
}

// Candidate for the positive winning time, on the proven supercritical branch.
fn stationary(order: i16) -> f64 {
    assert!(ORDERS.contains(&order));
    let target = 360.0 / f64::from(order).powi(2);
    let mut x: f64 = 0.52;
    for _ in 0..5 {
        let slope = (135.0 * x - 45.0) / x.powi(2) + 7.0 * x.powi(3) - 5.0 * x.powi(6) - 92.0;
        let derivative = (90.0 - 135.0 * x) / x.powi(3) + 21.0 * x.powi(2) - 30.0 * x.powi(5);
        x -= (slope - target) / derivative;
    }
    assert!((0.5..0.555).contains(&x));
    x
}

fn propose(order: i16) -> Proposal {
    let shear = Shear::integer(order);
    let x = stationary(order);
    let a = shear.amplitude();
    let height =
        x.powi(4) + (a / 2.0 * (x - x * x)).powi(2) + (a / 6.0 * (x * x - x.powi(5))).powi(2) / 5.0;
    Proposal {
        shear,
        floor: (height * SCALE as f64).floor() as u64,
        point: UnitPoint {
            numerator: (x * SCALE as f64).round() as u64,
            denominator: SCALE,
        },
    }
}

#[test]
fn all_time_brackets() {
    for a in 8..=32 {
        let proposal = propose(a);
        let leaves = cover(&proposal.shear.margin(proposal.floor + 1));
        proposal.replay(&leaves);
        if a == 12 {
            assert_eq!(proposal.floor, 2_359_260_612_923);
            assert_eq!(proposal.point.numerator, 522_936_638_210);
        }
    }
}

#[test]
fn missing_leaf_and_false_lower_witness_are_rejected() {
    let p = propose(12);
    let hi = p.shear.margin(p.floor + 1);
    let mut leaves = cover(&hi);
    assert!(leaves.pop().is_some());
    assert_eq!(upper(&hi, &leaves), Err(UnitSignRefusal::ShortCover));
    assert_eq!(
        refute_unit_sign(UnitSignClaim::Nonnegative, &hi, p.point),
        Err(UnitRefutationRefusal::NoViolation)
    );
    let lo = p.shear.margin(p.floor);
    assert_eq!(
        refute_unit_sign(
            UnitSignClaim::Nonnegative,
            &lo,
            UnitPoint {
                numerator: 1,
                denominator: 1
            }
        ),
        Err(UnitRefutationRefusal::NoViolation)
    );
}

#[test]
fn signed_fractional_amplitudes_straddle_onset() {
    let shear = Shear {
        numerator: -7614,
        denominator: NonZeroU16::new(1000).unwrap(),
    };
    let hi = shear.margin(SCALE);
    // Synthetic division by 1-x. The initial time is the only contact.
    let mut factor = [0; 10];
    let mut sum = 0;
    for (q, c) in factor.iter_mut().zip(hi) {
        sum += c;
        *q = sum;
    }
    assert_eq!(sum + hi[10], 0);
    let leaves = cover(&factor);
    let cert = UnitSignCertificate {
        scale: 1,
        left_order: 0,
        right_order: 1,
        root: &[1],
        factor: &factor,
        leaves: &leaves,
    };
    verify_unit_sign(UnitSignClaim::FirstContact, &hi, &cert).unwrap();
    let adjacent = Shear {
        numerator: 7615,
        ..shear
    };
    let lo = adjacent.margin(SCALE);
    let sample = UnitPoint {
        numerator: 55508,
        denominator: 100000,
    };
    refute_unit_sign(UnitSignClaim::Nonnegative, &lo, sample).unwrap();
    assert_eq!(
        shear.margin(SCALE),
        Shear {
            numerator: 7614,
            ..shear
        }
        .margin(SCALE)
    );
}

// Fast companion to Navier.Shear.Sweep. The Lean kernel separately
// checks all 25 rows. This test exercises the same four inequalities.
const UNIT: u128 = 1 << 63;

fn powers(x: u128) -> [u128; 11] {
    let mut p = [UNIT; 11];
    for j in 1..=10 {
        p[j] = (p[j - 1] * x) >> 63;
    }
    p
}

fn left(a2: u128, p: &[u128; 11]) -> u128 {
    a2 * (135 * p[1] + 7 * p[5])
}

fn right(a2: u128, p: &[u128; 11]) -> u128 {
    a2 * (45 * UNIT + 92 * p[2] + 5 * p[8]) + 360 * p[2]
}

fn positive(a2: u128, p: &[u128; 11]) -> u128 {
    180 * p[4] + a2 * (45 * p[2] + 46 * p[4] + p[10])
}

fn negative(a2: u128, p: &[u128; 11]) -> u128 {
    a2 * (90 * p[3] + 2 * p[7])
}

#[derive(Clone, Copy, Debug)]
struct Cell {
    order: i16,
    lo: u64,
    hi: u64,
    floor: u64,
}

impl Cell {
    fn propose(order: i16) -> Self {
        let x = stationary(order);
        let a2 = u128::from(order.unsigned_abs()).pow(2);
        // One final Newton correction in grid units. Subtract the two
        // integers before conversion to retain the small residual.
        let k = (x * UNIT as f64) as u128;
        let p = powers(k);
        let residual = left(a2, &p) as i128 - right(a2, &p) as i128;
        let derivative =
            a2 as f64 * (135.0 + 35.0 * x.powi(4) - 184.0 * x - 40.0 * x.powi(7)) - 720.0 * x;
        let center = (k as i128 - (residual as f64 / derivative).round() as i128) as u64;
        // Estimate the energy bin from the rounded powers. Both edges
        // are checked independently over the entire proposed cell.
        let energy = (positive(a2, &p) - negative(a2, &p)) * u128::from(SCALE);
        Self {
            order,
            lo: center - 12,
            hi: center + 12,
            floor: (energy / (180 * UNIT)) as u64,
        }
    }

    fn check(self) -> bool {
        let (l, h) = (u128::from(self.lo), u128::from(self.hi));
        if !ORDERS.contains(&self.order)
            || l == 0
            || l >= h
            || 1000 * h > 555 * UNIT
            || self.floor > 17 * SCALE
        {
            return false;
        }
        // Products in powers are ≤ 2^126. With a² ≤ 1024 the energy
        // comparisons are below 2^121, including the threshold term.
        let a2 = u128::from(self.order.unsigned_abs()).pow(2);
        let low = powers(l);
        let high = powers(h);
        let low_up = std::array::from_fn(|i| low[i] + i as u128);
        let high_up = std::array::from_fn(|i| high[i] + i as u128);
        let n = u128::from(self.floor);
        let q = u128::from(SCALE);
        left(a2, &low_up) < right(a2, &low)
            && right(a2, &high_up) < left(a2, &high)
            && 180 * UNIT * n + q * negative(a2, &high_up) < q * positive(a2, &low)
            && q * positive(a2, &high_up) < 180 * UNIT * (n + 1) + q * negative(a2, &low)
    }
}

#[test]
fn fixed_point_checks_both_sides() {
    for order in ORDERS {
        let row = Cell::propose(order);
        assert_eq!(row.floor, propose(order).floor);
        assert!(row.check(), "{row:?}");
        assert!(
            !Cell {
                floor: row.floor + 1,
                ..row
            }
            .check()
        );
        assert!(
            !Cell {
                floor: row.floor - 1,
                ..row
            }
            .check()
        );
        assert!(
            !Cell {
                lo: row.hi,
                hi: row.hi + 32,
                ..row
            }
            .check()
        );
        assert!(
            !Cell {
                lo: row.lo - 32,
                hi: row.lo,
                ..row
            }
            .check()
        );
    }
}

#[test]
fn oversized_fields_are_rejected_before_multiplication() {
    let row = Cell::propose(12);
    assert!(
        !Cell {
            floor: u64::MAX,
            ..row
        }
        .check()
    );
    assert!(
        !Cell {
            hi: u64::MAX,
            ..row
        }
        .check()
    );
    assert!(
        !Cell {
            order: i16::MIN,
            ..row
        }
        .check()
    );
}

// Unit-amplitude adjoint. The two roll entries scale linearly with A,
// so one integration suffices for the entire parameter sweep.
type Row = [f64; 3];

fn rhs([u, v, w]: Row) -> Row {
    [-2.0 * u, -v - 0.5 * u, -5.0 * w - 0.5 * u]
}

fn rk4(row: Row, h: f64) -> Row {
    let shift = |k: Row, dt: f64| std::array::from_fn(|i| row[i] + dt * k[i]);
    let k1 = rhs(row);
    let k2 = rhs(shift(k1, h / 2.0));
    let k3 = rhs(shift(k2, h / 2.0));
    let k4 = rhs(shift(k3, h));
    std::array::from_fn(|i| row[i] + h / 6.0 * (k1[i] + 2.0 * (k2[i] + k3[i]) + k4[i]))
}

fn positive_slope(row: Row, a2: f64) -> bool {
    let r = rhs(row);
    row[0] * r[0] + a2 * (row[1] * r[1] + row[2] * r[2] / 5.0) > 0.0
}

const ORDERS: std::ops::RangeInclusive<i16> = 8..=32;

fn reference(steps: usize) -> Vec<(f64, f64)> {
    let h = 1.0 / steps as f64;
    let mut rows = Vec::with_capacity(3 * steps / 4 + 1);
    let mut row = [1.0, 0.0, 0.0];
    rows.push(row);
    for _ in 0..3 * steps / 4 {
        row = rk4(row, h);
        rows.push(row);
    }
    ORDERS
        .map(|a| {
            let a2 = f64::from(a).powi(2);
            // Bracket only the winning stationary point, after the early dip.
            let (mut l, mut r) = (19 * steps / 32, 3 * steps / 4);
            assert!(positive_slope(rows[l], a2) && !positive_slope(rows[r], a2));
            while r - l > 1 {
                let m = l + (r - l) / 2;
                if positive_slope(rows[m], a2) {
                    l = m;
                } else {
                    r = m;
                }
            }
            let (mut low, mut high) = (0.0, h);
            for _ in 0..32 {
                let mid = (low + high) / 2.0;
                if positive_slope(rk4(rows[l], mid), a2) {
                    low = mid;
                } else {
                    high = mid;
                }
            }
            let [u, v, w] = rk4(rows[l], low);
            (l as f64 * h + low, u * u + a2 * (v * v + w * w / 5.0))
        })
        .collect()
}

#[test]
fn independent_adjoint_converges_to_the_proposed_peaks() {
    for steps in [2048, 4096] {
        for (a, (time, energy)) in ORDERS.zip(reference(steps)) {
            let p = propose(a);
            let x = p.point.numerator as f64 / SCALE as f64;
            let midpoint = (p.floor as f64 + 0.5) / SCALE as f64;
            assert!(
                (time + x.ln()).abs() < 3e-12,
                "time at {a} with {steps} steps"
            );
            assert!(
                (energy - midpoint).abs() < 3e-12,
                "energy at {a} with {steps} steps"
            );
        }
    }
}

#[test]
#[ignore = "local release timings, no speed threshold"]
fn time_amplitude_sweep() {
    use std::{hint::black_box, time::Instant};

    fn median_us<T>(repeats: u32, f: impl Fn() -> T) -> f64 {
        black_box(f());
        let mut samples = [0.0; 5];
        for sample in &mut samples {
            let start = Instant::now();
            for _ in 0..repeats {
                black_box(f());
            }
            *sample = start.elapsed().as_secs_f64() * 1e6 / f64::from(repeats);
        }
        samples.sort_by(f64::total_cmp);
        samples[2]
    }

    let propose_all = || black_box(ORDERS).map(propose).collect::<Vec<_>>();
    let proposals = propose_all();
    let produce = || {
        black_box(&proposals)
            .iter()
            .map(|p| cover(&p.shear.margin(p.floor + 1)))
            .collect::<Vec<_>>()
    };
    let covers = produce();
    let replay = || {
        for (p, leaves) in black_box(&proposals).iter().zip(black_box(&covers)) {
            p.replay(leaves);
        }
    };
    println!("25 amplitudes, median microseconds per sweep");
    println!("closed row search {:.2}", median_us(500, propose_all));
    println!(
        "shared RK4 search {:.2}",
        median_us(200, || reference(black_box(2048)))
    );
    let cells = || black_box(ORDERS).map(Cell::propose).collect::<Vec<_>>();
    let rows = cells();
    for r in &rows {
        println!("⟨{}, {}, {}, {}⟩,", r.order, r.lo, r.hi, r.floor);
    }
    println!(
        "fixed point replay {:.2}",
        median_us(500, || {
            assert!(black_box(&rows).iter().all(|row| row.check()));
        })
    );
    println!(
        "fixed point search and replay {:.2}",
        median_us(200, || {
            let rows = cells();
            assert!(rows.iter().all(|row| row.check()));
            rows
        })
    );
    println!("Bernstein proposal {:.2}", median_us(1, produce));
    println!("Bernstein replay {:.2}", median_us(1, replay));
    println!(
        "{} leaves total",
        covers.iter().map(Vec::len).sum::<usize>()
    );
}

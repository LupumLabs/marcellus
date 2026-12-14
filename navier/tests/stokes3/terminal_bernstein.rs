//! Packed Bernstein reference built from the N4 Hermite curve on `[0, T]`,
//! elevated exactly to degree 6 and embedded in the physical support
//! `q <= 27`, the smallest integer ball holding every N4 frequency
//! (`max q = 26.965`).
//!
//! The producer ([`elevate`]) is untrusted: exact rational elevation, then
//! rounding onto the grid `2^-56/25` along integer transverse vectors, which
//! keeps every control exactly solenoidal and `v(0) = U` exact. The supplied
//! cell bounds are binary64 sums inflated by `10^-9`; the checker recomputes
//! everything outward. Every rounding move is below `10^4` units, about
//! `5 10^-18` in absolute terms.
#[path = "terminal_bernstein/elevate.rs"]
mod elevate;
#[cfg(any(unix, windows))]
#[path = "terminal_bernstein/produce.rs"]
mod produce;
#[path = "terminal_bernstein/sums.rs"]
mod sums;

#[cfg(unix)]
#[path = "terminal_bernstein/unix_publish.rs"]
mod publication;
#[cfg(windows)]
#[path = "terminal_bernstein/windows_publish.rs"]
pub(crate) mod publication;

use super::fixtures::reference as fixture;
use super::terminal_continuation::rational;
#[cfg(any(unix, windows))]
use super::terminal_record_input::read_record;
use super::terminal_verdict::{big, from_big, problem};
use elevate::{elevate, hermite_to_bernstein, pack};
use navier::cartesian::{
    BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinCodecDefect, BernsteinDefect, BernsteinReference,
    BernsteinReferenceData, CertificateRational, CertificateRefusal, ControlScale, ExactRational3,
    PHYSICAL_SUPPORT_RADIUS, PhysicalSupport, PhysicalSupportDefect, ReferenceCurve,
    SupplierEvidence, SupportLattice, TerminalProblem3, check_bernstein_defect,
};
use num_bigint::BigInt;
use num_rational::BigRational as R;
#[cfg(any(unix, windows))]
use publication::RecordDirectory;
use std::collections::BTreeMap;
use std::f64::consts::PI;
#[cfg(any(unix, windows))]
use std::ffi::{OsStr, OsString};
#[cfg(any(unix, windows))]
use std::fs::{self, File};
#[cfg(any(unix, windows))]
use std::io::{self, Write};
use std::num::NonZeroU64;
#[cfg(any(unix, windows))]
use std::path::Component;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
#[cfg(any(unix, windows))]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const RADIUS: u32 = 27;
const EXPONENT: i32 = -56;
const DENOMINATOR: u64 = 25;
const CELLS: usize = 20;

fn float(x: &R) -> f64 {
    x.numer().to_string().parse::<f64>().unwrap() / x.denom().to_string().parse::<f64>().unwrap()
}

/// `2^e/d`.
fn unit() -> R {
    R::new(
        BigInt::from(1),
        BigInt::from(DENOMINATOR) << EXPONENT.unsigned_abs(),
    )
}

/// `l = K m` of each N4 index mode.
fn frequencies(problem: &TerminalProblem3) -> Vec<[i64; 3]> {
    let k = problem
        .modes()
        .map(|mode| mode.sine().frequency().map(i64::from));
    fixture::curve()
        .modes
        .iter()
        .map(|m| std::array::from_fn(|a| (0..3).map(|j| i64::from(m[j]) * k[j][a]).sum()))
        .collect()
}

/// The row of `l` in the support and the sign `s` with `l = s rep`.
fn locate(support: &PhysicalSupport, l: [i64; 3]) -> Option<(usize, i64)> {
    let positive = l.iter().find(|x| **x != 0).is_some_and(|x| *x > 0);
    let (rep, sign) = if positive {
        (l, 1)
    } else {
        (l.map(|x| -x), -1)
    };
    support
        .frequencies()
        .iter()
        .position(|f| *f == rep)
        .map(|row| (row, sign))
}

/// `[e^(rho q), q e^(rho q), q]` per row, binary64.
fn float_weights(support: &PhysicalSupport, rho: f64) -> Vec<[f64; 3]> {
    support
        .waves()
        .iter()
        .map(|n| {
            let q = PI / 15.0 * (n.iter().map(|x| (x * x) as f64).sum::<f64>()).sqrt();
            let e = (rho * q).exp();
            [e, q * e, q]
        })
        .collect()
}

/// `2 sum_l w_l |b_l(s)|` per weight, from the packed controls of one cell.
fn sample(cell: &[[i64; 3]], weights: &[[f64; 3]], s: f64) -> [f64; 3] {
    let rows = weights.len();
    let unit = float(&unit());
    let binomial = [1.0, 6.0, 15.0, 20.0, 15.0, 6.0, 1.0];
    let mut out = [0.0; 3];
    for (row, w) in weights.iter().enumerate() {
        let mut value = [0.0_f64; 3];
        for (k, c) in binomial.iter().enumerate() {
            let basis = c * s.powi(k as i32) * (1.0 - s).powi(6 - k as i32);
            for (slot, m) in value.iter_mut().zip(cell[k * rows + row]) {
                *slot += basis * m as f64 * unit;
            }
        }
        let norm = value.iter().map(|x| x * x).sum::<f64>().sqrt();
        for (slot, w) in out.iter_mut().zip(w) {
            *slot += 2.0 * w * norm;
        }
    }
    out
}

/// The packed controls and the largest rounding move, in units.
fn produce(problem: &TerminalProblem3) -> (Vec<[i64; 3]>, f64) {
    let curve = fixture::curve();
    let support = PhysicalSupport::new(problem, RADIUS).unwrap();
    let rows = support.frequencies().len();
    let h = big(&curve.time) / R::from_integer(BigInt::from(curve.cells));
    assert_eq!(h, R::new(1.into(), 100.into()));
    let unit = unit();
    let mut controls = vec![[0_i64; 3]; (6 * CELLS + 1) * rows];
    let mut moved = 0.0_f64;
    for (mode, l) in frequencies(problem).into_iter().enumerate() {
        let (row, sign) = locate(&support, l).unwrap();
        let n = support.waves()[row];
        let sign = R::from_integer(sign.into());
        for cell in 0..CELLS {
            let polynomials: [[R; 7]; 3] = std::array::from_fn(|a| {
                let at = |table: &[Vec<[CertificateRational; 3]>], node: usize| {
                    big(&table[node][mode][a]) * &sign
                };
                let p = hermite_to_bernstein(
                    &at(&curve.nodes, cell),
                    &at(&curve.nodes, cell + 1),
                    &at(&curve.slopes, cell),
                    &at(&curve.slopes, cell + 1),
                    &h,
                );
                elevate(&p)
            });
            for k in 0..7 {
                let c: [R; 3] = std::array::from_fn(|a| polynomials[a][k].clone());
                let m = pack(&c, n, &unit);
                for (x, m) in c.iter().zip(m) {
                    let error = R::from_integer(m.into()) - x / &unit;
                    moved = moved.max(float(&error).abs());
                }
                let slot = &mut controls[(6 * cell + k) * rows + row];
                // The shared end control is produced twice and must agree.
                assert!(k != 0 || cell == 0 || *slot == m);
                *slot = m;
            }
        }
    }
    (controls, moved)
}

/// The N4 curve as a packed Bernstein reference, with binary64 supplier
/// bounds, built once.
pub fn n4_data() -> &'static BernsteinReferenceData {
    static DATA: OnceLock<BernsteinReferenceData> = OnceLock::new();
    DATA.get_or_init(|| {
        let problem = problem();
        let support = PhysicalSupport::new(&problem, RADIUS).unwrap();
        let (controls, moved) = produce(&problem);
        println!("largest rounding move: {moved:.3} units of 2^-56/25");
        assert!(moved < 1e4);
        let weights = float_weights(&support, 1.0 / 50.0);
        let rows = weights.len();
        let unit = float(&unit());
        let bounds = (0..CELLS)
            .map(|cell| {
                let mut largest = [0.0_f64; 3];
                for k in 0..7 {
                    let g = 6 * cell + k;
                    let mut sums = [0.0_f64; 3];
                    for (w, m) in weights.iter().zip(&controls[g * rows..(g + 1) * rows]) {
                        let norm = m.iter().map(|x| (*x as f64).powi(2)).sum::<f64>().sqrt();
                        for (sum, w) in sums.iter_mut().zip(w) {
                            *sum += w * norm * unit;
                        }
                    }
                    for (slot, sum) in largest.iter_mut().zip(sums) {
                        *slot = slot.max(sum);
                    }
                }
                let supply = |x: f64| {
                    CertificateRational::from_binary64((2.0 * x * (1.0 + 1e-9)).to_bits()).unwrap()
                };
                BernsteinBounds {
                    velocity: supply(largest[0]),
                    derivative: supply(largest[1]),
                    base: supply(largest[2]),
                }
            })
            .collect();
        let mut data = BernsteinReferenceData {
            schema: BERNSTEIN_SCHEMA.to_owned(),
            problem: problem.id().as_bytes().to_vec(),
            support: RADIUS,
            cells: CELLS as u32,
            width: rational("1/100"),
            horizon: rational("1/5"),
            analytic_radius: rational("1/50"),
            scale: ControlScale::new(EXPONENT, NonZeroU64::new(DENOMINATOR).unwrap()).unwrap(),
            modes: support.frequencies().to_vec(),
            controls,
            bounds,
            defects: vec![CertificateRational::zero(); CELLS],
            digest: [0; 32],
        };
        data.digest = data.record_digest().unwrap();
        data
    })
}

#[test]
fn the_n4_frequencies_need_the_ball_of_radius_27() {
    let problem = problem();
    let frequencies = frequencies(&problem);
    assert_eq!(frequencies.len(), 64);
    let at = |radius| PhysicalSupport::new(&problem, radius).unwrap();
    let (inside, below) = (at(27), at(26));
    assert_eq!((inside.signed_count(), below.signed_count()), (1420, 1282));
    assert!(frequencies.iter().all(|l| locate(&inside, *l).is_some()));
    let outside: Vec<_> = frequencies
        .iter()
        .filter(|l| locate(&below, **l).is_none())
        .collect();
    println!("N4 frequencies above q = 26: {outside:?}");
    assert!(!outside.is_empty());
}

#[test]
fn the_elevation_matches_the_hermite_cubic() {
    // Bernstein degree 6 at s against the Hermite cubic at t = t_c + s h.
    let (y, z, dy, dz) = (
        R::new(1.into(), 3.into()),
        R::new((-2).into(), 7.into()),
        R::new(5.into(), 1.into()),
        R::new((-1).into(), 2.into()),
    );
    let h = R::new(1.into(), 100.into());
    let q = elevate(&hermite_to_bernstein(&y, &z, &dy, &dz, &h));
    let one = R::from_integer(1.into());
    for s in [
        R::new(0.into(), 1.into()),
        R::new(1.into(), 3.into()),
        one.clone(),
    ] {
        let binomial = [1, 6, 15, 20, 15, 6, 1];
        let mut value = R::from_integer(0.into());
        for (k, c) in q.iter().enumerate() {
            let basis = R::from_integer(binomial[k].into())
                * R::pow(&s, k as i32)
                * R::pow(&(&one - &s), 6 - k as i32);
            value += basis * c;
        }
        let (h00, h10, h01, h11) = {
            let s2 = &s * &s;
            let s3 = &s2 * &s;
            let two = R::from_integer(2.into());
            let three = R::from_integer(3.into());
            (
                &two * &s3 - &three * &s2 + &one,
                &s3 - &two * &s2 + &s,
                -&two * &s3 + &three * &s2,
                &s3 - &s2,
            )
        };
        let hermite = h00 * &y + h10 * &h * &dy + h01 * &z + h11 * &h * &dz;
        assert_eq!(value, hermite);
    }
}

#[test]
fn the_elevated_n4_curve_is_admitted_and_bounded() {
    let problem = problem();
    let reference = BernsteinReference::new(&problem, n4_data().clone()).unwrap();
    assert_eq!(reference.cells(), CELLS);
    assert_eq!(reference.horizon(), &rational("1/5"));
    let certificate = reference.certify().unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.support().radius(), RADIUS);
    assert_eq!(certificate.digest(), &n4_data().record_digest().unwrap());
    let lattice = SupportLattice::new(&problem, 4).unwrap();
    let hermite = ReferenceCurve::new(&problem, &lattice, fixture::curve())
        .unwrap()
        .cell_bounds()
        .unwrap();
    let support = reference.support();
    let weights = float_weights(support, 1.0 / 50.0);
    let (mut low, mut high) = (f64::MAX, 0.0_f64);
    for (cell, (entry, hermite)) in certificate.cells().iter().zip(&hermite).enumerate() {
        let bounds = entry.bounds();
        let v = float(&big(&bounds.velocity));
        let d = float(&big(&bounds.derivative));
        let base = float(&big(&bounds.base));
        let rv = v / float(&big(hermite.velocity()));
        let rd = d / float(&big(hermite.derivative()));
        println!(
            "cell {cell:2}: V {v:.12} D {d:.12} H0 {base:.12} V/V_hermite {rv:.9} D/D_hermite {rd:.9}"
        );
        (low, high) = (low.min(rv.min(rd)), high.max(rv.max(rd)));
        let controls = reference.cell_controls(cell).unwrap();
        for j in 0..=64 {
            let [a, h, h0] = sample(controls, &weights, f64::from(j) / 64.0);
            assert!(a <= v * (1.0 + 1e-12), "cell {cell} s = {j}/64: {a} > {v}");
            assert!(h <= d * (1.0 + 1e-12));
            assert!(h0 <= base * (1.0 + 1e-12));
        }
    }
    println!("Bernstein/Hermite bound ratios in [{low:.9}, {high:.9}]");
    // Both are uppers of one curve; the convexity bound is never looser
    // here, and close.
    assert!(low > 0.9 && high <= 1.0 + 1e-9);
}

#[test]
fn a_support_other_than_the_ball_is_refused() {
    let problem = problem();
    let mut data = n4_data().clone();
    data.support = 26;
    let refused = BernsteinReference::new(&problem, data).unwrap_err();
    let CertificateRefusal::BernsteinSupport { frequency, defect } = refused else {
        panic!("{refused:?}");
    };
    assert_eq!(defect, PhysicalSupportDefect::Outside);
    assert!(locate(&PhysicalSupport::new(&problem, 26).unwrap(), frequency).is_none());
    let mut data = n4_data().clone();
    data.support = 28;
    assert!(matches!(
        BernsteinReference::new(&problem, data),
        Err(CertificateRefusal::BernsteinSupport {
            defect: PhysicalSupportDefect::Missing,
            ..
        })
    ));
}

/// The pinned `pi_lo = 314159265358979323846/10^20`, inside the checker's
/// enclosure of `pi`.
fn pi_lower() -> R {
    R::new(
        "314159265358979323846".parse().unwrap(),
        BigInt::from(10).pow(20),
    )
}

fn exact(x: ExactRational3) -> R {
    R::new(x.numerator().into(), x.denominator().into())
}

/// `||r(s)||_2^2` at `s = u/8` and `pi = pi_lo`, exactly, from the live rows
/// of one cell, written directly from the definition: `b_l(s)`, `d_s b_l`
/// by the degree-5 difference form, and the convolution
/// `sum_(p+q=l) (kappa_q · b_p) b_q` over ordered signed pairs.
#[allow(
    clippy::needless_range_loop,
    reason = "index loops mirror the formulas"
)]
fn sampled_square(
    reference: &BernsteinReference,
    problem: &TerminalProblem3,
    cell: usize,
    u: i64,
) -> R {
    const Q: i64 = 8;
    let support = reference.support();
    let rows = support.frequencies().len();
    let controls = reference.cell_controls(cell).unwrap();
    let datum = &reference.cell_controls(0).unwrap()[..rows];
    let (b6, b5) = ([1, 6, 15, 20, 15, 6, 1], [1, 5, 10, 10, 5, 1]);
    let basis = |c: i64, k: usize, n: usize| {
        BigInt::from(c * u.pow(k as u32) * (Q - u).pow((n - k) as u32))
    };
    let zero = || -> [BigInt; 3] { std::array::from_fn(|_| BigInt::from(0)) };
    // Per live row: (l, n, Q^6 b/sigma, Q^5 d_s b/sigma, U/sigma).
    let mut live = Vec::new();
    for row in 0..rows {
        let m = |k: usize| controls[k * rows + row];
        if (0..7).all(|k| m(k) == [0; 3]) && datum[row] == [0; 3] {
            continue;
        }
        let (mut value, mut slope) = (zero(), zero());
        for a in 0..3 {
            for k in 0..7 {
                value[a] += basis(b6[k], k, 6) * BigInt::from(m(k)[a]);
            }
            for k in 0..6 {
                slope[a] +=
                    basis(6 * b5[k], k, 5) * (BigInt::from(m(k + 1)[a]) - BigInt::from(m(k)[a]));
            }
        }
        let u = datum[row].map(BigInt::from);
        live.push((
            support.frequencies()[row],
            support.waves()[row],
            value,
            slope,
            u,
        ));
    }
    let mut signed = Vec::new();
    for (l, n, value, ..) in &live {
        signed.push((*l, *n, value.clone()));
        signed.push((l.map(|x| -x), n.map(|x| -x), value.clone().map(|x| -x)));
    }
    let mut outputs: BTreeMap<[i64; 3], ([i64; 3], [BigInt; 3])> = BTreeMap::new();
    for (lp, np, bp) in &signed {
        for (lq, nq, bq) in &signed {
            let l: [i64; 3] = std::array::from_fn(|a| lp[a] + lq[a]);
            if !l.iter().find(|x| **x != 0).is_some_and(|x| *x > 0) {
                continue;
            }
            let n = std::array::from_fn(|a| np[a] + nq[a]);
            let dot: BigInt = (0..3).map(|a| BigInt::from(nq[a]) * &bp[a]).sum();
            let entry = outputs.entry(l).or_insert((n, zero()));
            for a in 0..3 {
                entry.1[a] += &dot * &bq[a];
            }
        }
    }
    for (l, n, ..) in &live {
        outputs.entry(*l).or_insert((*n, zero()));
    }
    // W r_l is an integer for W = Q^12 h_n nu_d b^2 D^2 |n|^2 d^2 2^(-2e),
    // with sigma = 2^e/d, h = h_n/h_d, nu = nu_n/nu_d, pi_lo = a/b:
    // W r = d 2^(-e) [slope h_d Q^7 nu_d b^2 D^2 |n|^2
    //       + nu_n a^2 h_n Q^6 |n|^4 (value - Q^6 U)] + a b D h_n nu_d P.
    let scale = reference.scale();
    let lift = BigInt::from(scale.denominator().get()) << scale.exponent().unsigned_abs();
    let (h, nu, pi) = (
        big(reference.width()),
        exact(problem.viscosity()),
        pi_lower(),
    );
    let (h_n, h_d) = (h.numer().clone(), h.denom().clone());
    let (nu_n, nu_d) = (nu.numer().clone(), nu.denom().clone());
    let (a, b) = (pi.numer().clone(), pi.denom().clone());
    let d = BigInt::from(support.wave_denominator());
    let q = |power: u32| BigInt::from(Q).pow(power);
    let rate = &h_d * q(7) * &nu_d * &b * &b * &d * &d;
    let diffusion = &nu_n * &a * &a * &h_n * q(6);
    let convection = &a * &b * &d * &h_n * &nu_d;
    // Sum of (W r)^2 per |n|^2.
    let mut shells: BTreeMap<BigInt, BigInt> = BTreeMap::new();
    for (l, (n, z)) in &outputs {
        let norm: BigInt = n.iter().map(|x| BigInt::from(x * x)).sum();
        if norm == BigInt::from(0) {
            continue;
        }
        let along: BigInt = (0..3).map(|a| BigInt::from(n[a]) * &z[a]).sum();
        let row = live.iter().find(|row| row.0 == *l);
        let shell = shells
            .entry(norm.clone())
            .or_insert_with(|| BigInt::from(0));
        for c in 0..3 {
            let projected = &norm * &z[c] - BigInt::from(n[c]) * &along;
            let mut scaled = &convection * projected;
            if let Some((_, _, value, slope, datum)) = row {
                let level = &value[c] - q(6) * &datum[c];
                scaled += &lift * (&rate * &norm * &slope[c] + &diffusion * &norm * &norm * level);
            }
            *shell += &scaled * &scaled;
        }
    }
    let mut total = R::from_integer(0.into());
    for (norm, sum) in shells {
        total += R::new(sum, &norm * &norm);
    }
    let weight = q(12) * &h_n * &nu_d * &b * &b * &d * &d * &lift * &lift;
    let volume: R = problem.lengths().into_iter().map(exact).product();
    R::from_integer(2.into()) * volume * total / R::from_integer(&weight * &weight)
}

/// The Bernstein defect of the N4 reference against exact samples of the
/// true residual and against the Hermite path's analytic `eps` on the same
/// curve.
#[test]
fn the_n4_defect_bounds_dominate_exact_samples() {
    let problem = problem();
    let reference = BernsteinReference::new(&problem, n4_data().clone()).unwrap();
    let start = Instant::now();
    let defect = BernsteinDefect::new(&reference).unwrap();
    println!(
        "frame: {:?}, {} signed outputs, {} pairs",
        start.elapsed(),
        defect.signed_outputs(),
        defect.pairs()
    );
    assert_eq!(defect.residual_support(), 54);
    let lattice = SupportLattice::new(&problem, 4).unwrap();
    let curve = ReferenceCurve::new(&problem, &lattice, fixture::curve()).unwrap();
    let (mut low, mut high, mut tight) = (f64::MAX, 0.0_f64, 0.0_f64);
    let mut bounds = Vec::new();
    for cell in 0..CELLS {
        let start = Instant::now();
        let bound = defect.cell_bound(cell).unwrap();
        let elapsed = start.elapsed();
        let square = big(&bound).pow(2);
        let mut largest = R::from_integer(0.into());
        // Every eighth of the end cells, every quarter of the others.
        let step = if cell == 0 || cell == CELLS - 1 { 1 } else { 2 };
        for u in (0..=8).step_by(step) {
            let sample = sampled_square(&reference, &problem, cell, u);
            assert!(sample <= square, "cell {cell} s = {u}/8");
            largest = largest.max(sample);
        }
        let hermite = float(&big(curve.residual_bounds(cell).unwrap().total()));
        let eps = float(&big(&bound));
        let ratio = eps / hermite;
        let ratio_square =
            (largest * R::from_integer(BigInt::from(10).pow(18)) / &square).to_integer();
        let sampled = (float(&R::from_integer(ratio_square)) * 1e-18).sqrt();
        println!(
            "cell {cell:2}: eps_up {eps:.6e} hermite eps {hermite:.6e} ratio {ratio:.4} 1 - sampled/eps_up {:.3e} ({elapsed:?})",
            1.0 - sampled
        );
        (low, high, tight) = (low.min(ratio), high.max(ratio), tight.max(sampled));
        bounds.push(bound);
    }
    println!(
        "Bernstein L2 / Hermite analytic eps in [{low:.4}, {high:.4}]; largest sampled/eps_up {tight:.6}"
    );
    // The analytic norm dominates sqrt(|T|/2)^(-1) ||.||_2 = ||.||_2/sqrt(15).
    assert!(high <= 15_f64.sqrt());
    let supplied: Vec<_> = bounds
        .iter()
        .map(|b| {
            CertificateRational::from_binary64((float(&big(b)) * (1.0 + 1e-9)).to_bits()).unwrap()
        })
        .collect();
    let certificate = check_bernstein_defect(&reference, &supplied).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.residual_support(), 54);
    assert_eq!(certificate.signed_outputs(), defect.signed_outputs());
    assert_eq!(
        certificate.tail_allowance(68),
        Some(CertificateRational::zero())
    );
    assert_eq!(certificate.tail_allowance(53), None);
    for (cell, bound) in certificate.cells().iter().zip(&bounds) {
        assert_eq!(cell.bound(), bound);
    }
    let mut short = supplied.clone();
    short[7] = from_big(&(big(&bounds[7]) * R::new(999_999.into(), 1_000_000.into())));
    assert_eq!(
        check_bernstein_defect(&reference, &short),
        Err(CertificateRefusal::BernsteinDefectExceeded { cell: 7 })
    );
}

/// A random integer in `[-2^bits, 2^bits)` from a xorshift state.
fn random(state: &mut u64, bits: u32) -> i64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state >> (63 - bits)) as i64 - (1 << bits)
}

/// Gate input with one support-32 cell and random solenoidal controls
/// `n x w`, `|w_a| < 2^47`, after `v(0) = U`. Run in release:
/// `cargo test --release --test stokes3 bench_one_support_32 -- --ignored --nocapture`.
#[test]
#[ignore = "benchmark of one support-32 defect cell"]
fn bench_one_support_32_defect_cell() {
    let problem = problem();
    let support = PhysicalSupport::new(&problem, PHYSICAL_SUPPORT_RADIUS).unwrap();
    let rows = support.frequencies().len();
    let scale = ControlScale::new(EXPONENT, NonZeroU64::new(DENOMINATOR).unwrap()).unwrap();
    let mut controls = vec![[0_i64; 3]; 7 * rows];
    for mode in problem.modes() {
        let sine = mode.sine();
        let (row, sign) = locate(&support, sine.frequency().map(i64::from)).unwrap();
        for (slot, v) in controls[row].iter_mut().zip(sine.velocity()) {
            let half = CertificateRational::new(
                i128::from(sign) * v.numerator(),
                2 * v.denominator() as u128,
            )
            .unwrap();
            *slot = scale.pack(&half).unwrap();
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    for g in 1..7 {
        for (row, n) in support.waves().iter().enumerate() {
            let w: [i64; 3] = std::array::from_fn(|_| random(&mut state, 47));
            let m = [
                n[1] * w[2] - n[2] * w[1],
                n[2] * w[0] - n[0] * w[2],
                n[0] * w[1] - n[1] * w[0],
            ];
            controls[g * rows + row] = m;
        }
    }
    let zero = BernsteinBounds {
        velocity: CertificateRational::zero(),
        derivative: CertificateRational::zero(),
        base: CertificateRational::zero(),
    };
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: PHYSICAL_SUPPORT_RADIUS,
        cells: 1,
        width: rational("1/5"),
        horizon: rational("1/5"),
        analytic_radius: rational("1/50"),
        scale,
        modes: support.frequencies().to_vec(),
        controls,
        bounds: vec![zero],
        defects: vec![CertificateRational::zero()],
        digest: [0; 32],
    };
    data.digest = data.record_digest().unwrap();
    let reference = BernsteinReference::new(&problem, data).unwrap();
    let start = Instant::now();
    let defect = BernsteinDefect::new(&reference).unwrap();
    let frame = start.elapsed();
    let start = Instant::now();
    let bound = defect.cell_bound(0).unwrap();
    let seconds = start.elapsed().as_secs_f64();
    println!(
        "support 32: {} signed outputs, {} pairs, frame {frame:?}; one cell {seconds:.3} s against the 13.5 s gate; eps_up {:.3e}",
        defect.signed_outputs(),
        defect.pairs(),
        float(&big(&bound))
    );
    assert_eq!(defect.residual_support(), 64);
}

/// The committed smoke record: [`produce::produce`] at `N_v = 12`, 20
/// cells of `1/100` to `b = T = 1/5`.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
const SMOKE: &str = "tests/stokes3/fixtures/bernstein_support12_C20.bin";
const SMOKE_RADIUS: u32 = 12;
const SMOKE_CELLS: usize = 20;
/// The production record's path, relative to the repository, when
/// `NAVIER_BERNSTEIN_RECORD` is unset.
const RECORD: &str = "target/bernstein/support32.bin";
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
const PRODUCTION_CELLS: usize = 800;

pub fn record_path() -> PathBuf {
    std::env::var_os("NAVIER_BERNSTEIN_RECORD").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join(RECORD),
        Into::into,
    )
}

#[cfg(any(unix, windows))]
const RECORD_STAGING_DIRECTORY: &str = ".navier-bernstein-staging";
#[cfg(any(unix, windows))]
const RECORD_FILE_ATTEMPTS: usize = 32;

#[cfg(any(unix, windows))]
enum RecordInstall {
    Create,
    CreateOrReplace,
    Replace,
}

#[cfg(any(unix, windows))]
impl RecordInstall {
    fn prepare(exists: bool, protection: io::Result<()>) -> io::Result<Self> {
        if exists {
            protection?;
            Ok(Self::Replace)
        } else if protection.is_ok() {
            Ok(Self::CreateOrReplace)
        } else {
            Ok(Self::Create)
        }
    }

    fn install(&self, mut publish: impl FnMut(bool) -> io::Result<()>) -> io::Result<()> {
        if !matches!(self, Self::Replace) {
            match publish(false) {
                Err(error)
                    if matches!(self, Self::CreateOrReplace)
                        && error.kind() == io::ErrorKind::AlreadyExists => {}
                result => return result,
            }
        }
        // Only callers that established protection during preparation can
        // replace a record. The publisher checks that protection again here.
        publish(true)
    }
}

#[cfg(any(unix, windows))]
fn reserved_record_destination() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        format!("record destination must be outside {RECORD_STAGING_DIRECTORY}"),
    )
}

#[cfg(any(unix, windows))]
fn require_publishable_record_destination(destination: &Path) -> io::Result<()> {
    let kind = match fs::symlink_metadata(destination) {
        Ok(metadata) => metadata.file_type(),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error),
    };
    #[cfg(windows)]
    let replaceable_link = {
        use std::os::windows::fs::FileTypeExt;
        kind.is_symlink_file()
    };
    #[cfg(not(windows))]
    let replaceable_link = kind.is_symlink();
    if kind.is_file() || replaceable_link {
        Ok(())
    } else if kind.is_dir() {
        Err(io::Error::new(
            io::ErrorKind::IsADirectory,
            "record destination is a directory",
        ))
    } else {
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "record destination does not name a replaceable file entry",
        ))
    }
}

/// A read-only resolution of an output parent. The open directory preserves
/// the existing ancestor's identity while the physical path is checked.
#[cfg(any(unix, windows))]
struct ResolvedRecordParent {
    original: File,
    canonical: PathBuf,
    missing: Vec<OsString>,
}

#[cfg(any(unix, windows))]
impl ResolvedRecordParent {
    fn destination_parent(&self) -> PathBuf {
        let mut parent = self.canonical.clone();
        parent.extend(&self.missing);
        parent
    }
}

#[cfg(any(unix, windows))]
fn resolve_record_parent(requested: &Path) -> io::Result<ResolvedRecordParent> {
    let mut requested = requested.to_path_buf();
    loop {
        let mut existing = requested.as_path();
        let mut missing = Vec::new();
        let (original, canonical) = loop {
            let candidate = if existing.as_os_str().is_empty() {
                Path::new(".")
            } else {
                existing
            };
            match publication::snapshot_parent(candidate) {
                Ok(original) => break (original, fs::canonicalize(candidate)?),
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    match existing.components().next_back() {
                        Some(Component::Normal(name)) => missing.push(name.to_os_string()),
                        Some(Component::ParentDir) => missing.push(OsString::from("..")),
                        _ => return Err(error),
                    }
                    existing = existing.parent().ok_or(error)?;
                }
                Err(error) => return Err(error),
            }
        };
        missing.reverse();
        if let Some(backtrack) = missing.iter().position(|part| part == "..") {
            // A nonexistent directory followed by '..' need not be created.
            // Resolve again after this pair so a later symlink keeps its
            // filesystem meaning before any further '..' is interpreted.
            let previous = backtrack.checked_sub(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidInput, "unresolved record parent")
            })?;
            requested = canonical;
            requested.extend(missing[..previous].iter().chain(&missing[backtrack + 1..]));
            continue;
        }
        if missing
            .iter()
            .any(|name| name.eq_ignore_ascii_case(OsStr::new(RECORD_STAGING_DIRECTORY)))
        {
            return Err(reserved_record_destination());
        }
        return Ok(ResolvedRecordParent {
            original,
            canonical,
            missing,
        });
    }
}

#[cfg(any(unix, windows))]
struct PendingRecord {
    destination: PathBuf,
    temporary: PathBuf,
    directory: RecordDirectory,
    file: Option<File>,
}

#[cfg(any(unix, windows))]
impl PendingRecord {
    fn create(destination: &Path) -> io::Result<Self> {
        let destination_name = destination
            .file_name()
            .filter(|name| {
                destination
                    .as_os_str()
                    .as_encoded_bytes()
                    .ends_with(name.as_encoded_bytes())
            })
            .ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidInput, "record needs a file name")
            })?;
        if destination_name.eq_ignore_ascii_case(OsStr::new(RECORD_STAGING_DIRECTORY)) {
            return Err(reserved_record_destination());
        }
        #[cfg(windows)]
        publication::check_destination_name(destination_name)?;
        // Check the leaf without following links. Publishing over an ordinary
        // file link replaces the entry and leaves the link's target intact.
        require_publishable_record_destination(destination)?;
        let requested_parent = destination
            .parent()
            .filter(|path| !path.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let parent = resolve_record_parent(requested_parent)?;
        Self::reserve(&parent, destination_name)
    }

    fn reserve(parent: &ResolvedRecordParent, destination_name: &OsStr) -> io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);

        let directory = parent.destination_parent();
        let resolved_destination = directory.join(destination_name);
        if resolved_destination.parent() != Some(directory.as_path()) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "record file name must stay in its destination directory",
            ));
        }

        let directory = RecordDirectory::open(parent, destination_name)?;
        let (name, file) = Self::reserve_file(&directory, &NEXT)?;
        let temporary = directory.staging_path().join(name);
        Ok(Self {
            destination: resolved_destination,
            temporary,
            directory,
            file: Some(file),
        })
    }

    fn reserve_file(directory: &RecordDirectory, next: &AtomicUsize) -> io::Result<(String, File)> {
        for _ in 0..RECORD_FILE_ATTEMPTS {
            let sequence = next.fetch_add(1, Ordering::Relaxed);
            let name = format!("{}-{sequence}.partial", std::process::id());
            match directory.create(OsStr::new(&name)) {
                Ok(file) => return Ok((name, file)),
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            format!("cannot reserve a temporary record file after {RECORD_FILE_ATTEMPTS} attempts"),
        ))
    }

    fn publish(mut self, bytes: &[u8]) -> io::Result<()> {
        let file = self.file.as_mut().expect("pending record is open");
        file.write_all(bytes)?;
        file.sync_all()?;
        self.directory.install(
            file,
            self.temporary
                .file_name()
                .expect("temporary record has a name"),
            self.destination
                .file_name()
                .expect("destination record has a name"),
        )?;
        drop(self.file.take());
        Ok(())
    }

    fn publish_data(self, data: &BernsteinReferenceData) -> Result<usize, CertificateRefusal> {
        let bytes = data.encode()?;
        let destination = self.destination.clone();
        self.publish(&bytes)
            .unwrap_or_else(|error| panic!("cannot publish {} ({error})", destination.display()));
        Ok(bytes.len())
    }
}

#[cfg(any(unix, windows))]
impl Drop for PendingRecord {
    fn drop(&mut self) {
        if let Some(file) = self.file.take() {
            let name = self
                .temporary
                .file_name()
                .expect("temporary record has a name");
            self.directory.remove(&file, name);
        }
    }
}

#[cfg(any(unix, windows))]
fn produce_into(path: &Path, radius: u32, cells: usize) -> Result<(), CertificateRefusal> {
    // Validate and reserve the publication before starting the solve.
    let pending = PendingRecord::create(path).unwrap_or_else(|error| {
        panic!(
            "cannot prepare {} ({error}). Set NAVIER_BERNSTEIN_RECORD.",
            path.display()
        );
    });
    let start = Instant::now();
    let (data, report) = produce::produce(&problem(), radius, cells)?;
    let produced = start.elapsed();
    let bytes = pending.publish_data(&data)?;
    let largest = report.sampled.iter().cloned().fold(0.0, f64::max);
    println!(
        "N_v {radius}, {cells} cells: {} representatives, {} outputs, {} Galerkin pairs, {} pairs, {} threads",
        report.representatives, report.outputs, report.galerkin_pairs, report.pairs, report.threads
    );
    println!(
        "frame {:?}, integration {:?}, fit and rounding {:?}, sampled residual {:?}, total {produced:?}",
        report.frame, report.integration, report.fit, report.residual
    );
    println!(
        "largest sampled residual {largest:.4e}, largest rounding move {:.3} units; {} bytes to {}",
        report.moved,
        bytes,
        path.display()
    );
    Ok(())
}

#[cfg(any(unix, windows))]
fn record_test_directory(name: &str) -> PathBuf {
    let directory = crate::publication_directory::fixture_temp_dir().join(format!(
        "navier-bernstein-publication-{}-{name}",
        std::process::id()
    ));
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&directory)
            .unwrap();
    }
    #[cfg(not(unix))]
    fs::create_dir(&directory).unwrap();
    directory
}

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn staging_name_collisions_are_bounded() {
    let directory = record_test_directory("occupied-staging");
    let destination = OsStr::new("record.bin");
    let parent = resolve_record_parent(&directory).unwrap();
    let staging = RecordDirectory::open(&parent, destination).unwrap();
    let pid = std::process::id();
    let occupied: Vec<_> = (0..RECORD_FILE_ATTEMPTS)
        .map(|sequence| {
            staging
                .staging_path()
                .join(format!("{pid}-{sequence}.partial"))
        })
        .collect();
    for path in &occupied {
        fs::write(path, b"another writer's staged record").unwrap();
    }
    let first_free = staging
        .staging_path()
        .join(format!("{pid}-{RECORD_FILE_ATTEMPTS}.partial"));
    let sequence = AtomicUsize::new(0);
    let error = PendingRecord::reserve_file(&staging, &sequence).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
    assert!(!first_free.exists());
    let (name, file) = PendingRecord::reserve_file(&staging, &sequence).unwrap();
    assert_eq!(staging.staging_path().join(&name), first_free);
    staging.remove(&file, OsStr::new(&name));
    drop(file);
    for path in occupied {
        assert_eq!(fs::read(&path).unwrap(), b"another writer's staged record");
        fs::remove_file(path).unwrap();
    }
    drop(staging);
    drop(parent);
    fs::remove_dir_all(directory).unwrap();
}

// On Unix, successful publication always requires protected staging.
// Tests that stop during native preflight can also run on other Unix targets.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn two_prepared_creates_can_publish_in_a_protected_parent() {
    let directory = record_test_directory("cooperating-creators");
    let destination = directory.join("record.bin");
    let first = PendingRecord::create(&destination).unwrap();
    let second = PendingRecord::create(&destination).unwrap();
    assert!(!destination.exists());

    first.publish(b"first record").unwrap();
    assert_eq!(fs::read(&destination).unwrap(), b"first record");
    second.publish(b"second record").unwrap();
    assert_eq!(fs::read(&destination).unwrap(), b"second record");
    assert_eq!(
        fs::read_dir(directory.join(RECORD_STAGING_DIRECTORY))
            .unwrap()
            .count(),
        0
    );
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn concurrent_record_publishers_install_complete_records() {
    let directory = record_test_directory("concurrent");
    let path = directory.join("record.bin");
    fs::write(&path, b"previous complete record").unwrap();
    let first = PendingRecord::create(&path).unwrap();
    let second = PendingRecord::create(&path).unwrap();
    assert_ne!(first.temporary, second.temporary);
    assert_eq!(fs::read(&path).unwrap(), b"previous complete record");

    let first_bytes = vec![0x12; 250_003];
    let second_bytes = vec![0x8f; 375_007];
    let start = &std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let first_bytes = &first_bytes;
        let second_bytes = &second_bytes;
        let left = scope.spawn(move || {
            start.wait();
            first.publish(first_bytes).unwrap();
        });
        let right = scope.spawn(move || {
            start.wait();
            second.publish(second_bytes).unwrap();
        });
        left.join().unwrap();
        right.join().unwrap();
    });
    let installed = fs::read(&path).unwrap();
    assert!(installed == first_bytes || installed == second_bytes);
    assert_eq!(
        fs::read_dir(directory.join(RECORD_STAGING_DIRECTORY))
            .unwrap()
            .count(),
        0
    );
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn another_publishers_live_staging_path_is_reserved() {
    let directory = record_test_directory("reserved");
    let output = directory.join("record.bin");
    let owner = PendingRecord::create(&output).unwrap();

    for destination in [
        owner.temporary.clone(),
        directory.join(RECORD_STAGING_DIRECTORY),
        directory.join(RECORD_STAGING_DIRECTORY.to_ascii_uppercase()),
    ] {
        let Err(error) = PendingRecord::create(&destination) else {
            panic!("admitted reserved destination {}", destination.display());
        };
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
    // On a case-insensitive filesystem the alternate parent spelling reaches
    // the same live staging file.
    let case_alias = directory.join(RECORD_STAGING_DIRECTORY.to_ascii_uppercase());
    if case_alias.is_dir() {
        let staging = fs::canonicalize(directory.join(RECORD_STAGING_DIRECTORY)).unwrap();
        let suffix = owner.temporary.strip_prefix(staging).unwrap();
        assert!(PendingRecord::create(&case_alias.join(suffix)).is_err());
    }
    let nested = owner.temporary.parent().unwrap().join("attempted-parent");
    assert!(PendingRecord::create(&nested.join("record.bin")).is_err());
    assert!(!nested.exists());
    owner.publish(b"staged by the owner").unwrap();
    assert_eq!(fs::read(output).unwrap(), b"staged by the owner");
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn staging_directory_aliases_are_refused_and_ordinary_symlinks_are_replaceable() {
    use std::os::unix::{ffi::OsStrExt, fs::symlink};

    let directory = record_test_directory("aliases");
    let owner_path = directory.join("owner.bin");
    let owner = PendingRecord::create(&owner_path).unwrap();
    let alias = directory.join("staging-alias");
    symlink(owner.temporary.parent().unwrap(), &alias).unwrap();
    assert!(PendingRecord::create(&alias.join(owner.temporary.file_name().unwrap())).is_err());

    let view = directory.join("view");
    let regular_parent = directory.join("regular-parent");
    fs::create_dir(&view).unwrap();
    fs::create_dir(&regular_parent).unwrap();
    let ordinary_alias = view.join(RECORD_STAGING_DIRECTORY);
    symlink(&regular_parent, &ordinary_alias).unwrap();
    let name = "ordinary-link.bin";
    let regular_link = ordinary_alias.join(name);
    // The final symlink can be replaced without touching its target.
    symlink(&owner.temporary, &regular_link).unwrap();
    PendingRecord::create(&regular_link)
        .unwrap()
        .publish(b"replacement")
        .unwrap();
    assert_eq!(fs::read(regular_parent.join(name)).unwrap(), b"replacement");
    assert_eq!(fs::metadata(&owner.temporary).unwrap().len(), 0);

    let opaque = regular_parent.join(OsStr::from_bytes(b"ordinary-\xff.bin"));
    match File::create_new(&opaque) {
        Ok(file) => {
            drop(file);
            PendingRecord::create(&opaque)
                .unwrap()
                .publish(b"opaque name")
                .unwrap();
            assert_eq!(fs::read(opaque).unwrap(), b"opaque name");
        }
        Err(error) if error.raw_os_error() == Some(libc::EILSEQ) => {
            eprintln!("filesystem rejected the non-UTF-8 fixture name: {error}");
        }
        Err(error) => panic!("cannot create the opaque-name fixture: {error}"),
    }
    owner.publish(b"owner's intact bytes").unwrap();
    assert_eq!(fs::read(owner_path).unwrap(), b"owner's intact bytes");
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(unix)]
#[test]
fn a_replaced_record_parent_refuses_without_creating_missing_directories() {
    let directory = record_test_directory("replaced-parent");
    let original = directory.join("original");
    let other = directory.join("other");
    let moved = directory.join("moved");
    fs::create_dir_all(original.join("leaf")).unwrap();
    fs::create_dir_all(other.join("leaf")).unwrap();
    let requested = original.join("leaf").join("missing");
    let plan = resolve_record_parent(&requested).unwrap();

    fs::rename(&original, &moved).unwrap();
    fs::rename(&other, &original).unwrap();
    let Err(error) = PendingRecord::reserve(&plan, OsStr::new("record.bin")) else {
        panic!("admitted a different directory than the resolved parent");
    };
    assert!(
        error
            .to_string()
            .contains("parent changed during preparation"),
        "{error}"
    );
    assert!(!original.join("leaf").join("missing").exists());
    assert!(!moved.join("leaf").join("missing").exists());
    assert!(
        !original
            .join("leaf")
            .join(RECORD_STAGING_DIRECTORY)
            .exists()
    );
    assert!(!moved.join("leaf").join(RECORD_STAGING_DIRECTORY).exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn concurrent_publishers_can_bind_a_missing_parent_in_a_protected_directory() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("missing-parent-concurrent");
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o700)).unwrap();
    let parent = directory.join("new");
    let first = resolve_record_parent(&parent).unwrap();
    let second = resolve_record_parent(&parent).unwrap();
    assert!(!parent.exists());

    std::thread::scope(|scope| {
        for (plan, bytes) in [(&first, b"first record"), (&second, b"second value")] {
            scope.spawn(move || {
                PendingRecord::reserve(plan, OsStr::new("record.bin"))
                    .unwrap()
                    .publish(bytes)
                    .unwrap();
            });
        }
    });
    let completed = fs::read(parent.join("record.bin")).unwrap();
    assert!(completed == b"first record" || completed == b"second value");
    assert_eq!(
        fs::read_dir(parent.join(RECORD_STAGING_DIRECTORY))
            .unwrap()
            .count(),
        0
    );
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_shared_intermediate_parent_refuses_before_creating_its_child() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("missing-child-shared");
    let shared = directory.join("shared");
    let plan = resolve_record_parent(&shared.join("missing")).unwrap();

    // Accepting an intermediate directory under the protected parent still
    // requires checking protection where the next child would be created.
    fs::create_dir(&shared).unwrap();
    fs::set_permissions(&shared, fs::Permissions::from_mode(0o777)).unwrap();
    let error = PendingRecord::reserve(&plan, OsStr::new("record.bin")).err();
    let entries = fs::read_dir(&shared).unwrap().count();
    fs::remove_dir_all(directory).unwrap();

    assert_eq!(entries, 0, "created an entry in the shared parent");
    assert_eq!(error.unwrap().kind(), io::ErrorKind::PermissionDenied);
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_newly_occupied_shared_record_parent_refuses_without_staging() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("occupied-parent-shared");
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o777)).unwrap();
    let parent = directory.join("previously-missing");
    let plan = resolve_record_parent(&parent).unwrap();
    fs::create_dir(&parent).unwrap();

    let Err(error) = PendingRecord::reserve(&plan, OsStr::new("record.bin")) else {
        panic!("accepted an unexpected entry under the shared parent");
    };
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_new_intermediate_symlink_refuses_an_existing_resolution() {
    use std::os::unix::fs::symlink;

    let directory = record_test_directory("moved-parent-symlink");
    let original = directory.join("original");
    let moved = directory.join("moved");
    fs::create_dir_all(original.join("leaf")).unwrap();
    let requested = original.join("leaf");
    let plan = resolve_record_parent(&requested).unwrap();

    fs::rename(&original, &moved).unwrap();
    symlink("moved", &original).unwrap();
    // The new link reaches the same inode. Only a fresh resolution may follow it.
    assert!(PendingRecord::reserve(&plan, OsStr::new("record.bin")).is_err());
    assert!(!moved.join("leaf").join(RECORD_STAGING_DIRECTORY).exists());
    PendingRecord::create(&requested.join("record.bin"))
        .unwrap()
        .publish(b"published from a new resolution")
        .unwrap();
    assert_eq!(
        fs::read(moved.join("leaf").join("record.bin")).unwrap(),
        b"published from a new resolution"
    );
    drop(plan);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn missing_record_parents_preserve_dot_and_symlink_resolution() {
    use std::os::unix::fs::symlink;

    let directory = record_test_directory("missing-parent-dots");
    fs::create_dir_all(directory.join("physical").join("child")).unwrap();
    symlink("physical/child", directory.join("alias")).unwrap();
    let destination = directory.join("missing/../alias/../new/deep/record.bin");

    PendingRecord::create(&destination)
        .unwrap()
        .publish(b"ordinary record")
        .unwrap();
    assert_eq!(
        fs::read(directory.join("physical/new/deep/record.bin")).unwrap(),
        b"ordinary record"
    );
    assert!(!directory.join("missing").exists());
    assert!(!directory.join("new").exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(unix, windows))]
#[test]
fn the_bound_parent_checks_the_destination_before_creating_staging() {
    let directory = record_test_directory("bound-destination-kind");
    let plan = resolve_record_parent(&directory).unwrap();
    let destination = directory.join("record.bin");
    fs::create_dir(&destination).unwrap();

    let Err(error) = PendingRecord::reserve(&plan, OsStr::new("record.bin")) else {
        panic!("admitted a directory in the bound destination");
    };
    assert_eq!(error.kind(), io::ErrorKind::IsADirectory);
    assert!(destination.is_dir());
    assert!(!directory.join(RECORD_STAGING_DIRECTORY).exists());
    drop(plan);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(windows)]
#[test]
fn a_windows_stream_destination_is_refused_before_creating_staging() {
    let directory = record_test_directory("windows-record-stream");
    let destination = directory.join("record.bin:stream");
    let Err(error) = PendingRecord::create(&destination) else {
        panic!("admitted a Windows stream as a record destination");
    };
    assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    assert!(!directory.join(RECORD_STAGING_DIRECTORY).exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(windows)]
#[test]
fn replacement_refuses_a_windows_write_grant_added_after_preparation() {
    let directory = record_test_directory("late-parent-dacl");
    let destination = directory.join("record.bin");
    fs::write(&destination, b"existing record").unwrap();
    let pending = PendingRecord::create(&destination).unwrap();
    let temporary = pending.temporary.clone();
    let grant = std::process::Command::new("icacls.exe")
        .arg(&directory)
        .args(["/grant", "*S-1-1-0:(WD,AD,DC)"])
        .output()
        .unwrap();
    assert!(
        grant.status.success(),
        "{}",
        String::from_utf8_lossy(&grant.stderr)
    );

    let error = pending.publish(b"candidate record").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(fs::read(&destination).unwrap(), b"existing record");
    assert!(!temporary.exists());
    let Err(error) = PendingRecord::create(&destination) else {
        panic!("prepared a replacement after granting write access to everyone");
    };
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_writable_staging_directory_is_refused_before_the_solve() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};

    let directory = record_test_directory("writable-stage");
    let destination = directory.join("record.bin");
    let staging = directory.join(RECORD_STAGING_DIRECTORY);
    fs::create_dir(&staging).unwrap();
    fs::set_permissions(&staging, fs::Permissions::from_mode(0o770)).unwrap();
    fs::write(&destination, b"existing record").unwrap();

    let refusal =
        std::panic::catch_unwind(|| produce_into(&destination, PHYSICAL_SUPPORT_RADIUS + 1, 1))
            .expect_err("the producer should refuse the staging directory");
    let message = refusal.downcast_ref::<String>().unwrap();
    assert!(message.contains("cannot prepare"), "{message}");
    assert!(
        message.contains("group or other write permission"),
        "{message}"
    );
    assert_eq!(fs::read(&destination).unwrap(), b"existing record");
    assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);

    // A readable, owner-writable reservation remains usable. Its transaction
    // directory keeps the partial private while retaining the ordinary file mode.
    fs::set_permissions(&staging, fs::Permissions::from_mode(0o755)).unwrap();
    let ordinary = directory.join("ordinary.bin");
    File::create_new(&ordinary).unwrap();
    let ordinary_mode = fs::metadata(ordinary).unwrap().mode() & 0o777;
    let pending = PendingRecord::create(&destination).unwrap();
    let transaction = pending.temporary.parent().unwrap();
    assert_eq!(fs::metadata(transaction).unwrap().mode() & 0o077, 0);
    pending.publish(b"new complete record").unwrap();
    assert_eq!(
        fs::metadata(&destination).unwrap().mode() & 0o777,
        ordinary_mode
    );
    assert_eq!(fs::read(destination).unwrap(), b"new complete record");
    assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_private_stage_remains_bound_for_installation_and_cleanup() {
    use std::os::unix::fs::MetadataExt;

    let directory = record_test_directory("bound-stage");
    let destination = directory.join("record.bin");
    let published = PendingRecord::create(&destination).unwrap();
    let abandoned = PendingRecord::create(&destination).unwrap();
    let staging = directory.join(RECORD_STAGING_DIRECTORY);
    assert_eq!(fs::metadata(&staging).unwrap().mode() & 0o077, 0);
    let relocated = directory.join("relocated-stage");
    fs::rename(&staging, &relocated).unwrap();

    drop(abandoned);
    assert_eq!(fs::read_dir(&relocated).unwrap().count(), 1);
    published
        .publish(b"complete record from the same stage")
        .unwrap();
    assert_eq!(
        fs::read(destination).unwrap(),
        b"complete record from the same stage"
    );
    assert_eq!(fs::read_dir(&relocated).unwrap().count(), 0);
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(target_os = "linux", target_os = "android", target_vendor = "apple"))]
#[test]
fn a_searchable_shared_destination_parent_can_publish_without_listing_access() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("shared-parent");
    let destination = directory.join("record.bin");
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o333)).unwrap();
    PendingRecord::create(&destination)
        .unwrap()
        .publish(b"complete record without listing")
        .unwrap();
    assert_eq!(
        fs::read(destination).unwrap(),
        b"complete record without listing"
    );
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o700)).unwrap();
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn a_shared_record_create_refuses_an_entry_installed_after_preparation() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("shared-create-race");
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o777)).unwrap();
    let destination = directory.join("record.bin");
    let pending = PendingRecord::create(&destination).unwrap();
    let temporary = pending.temporary.clone();
    fs::write(&destination, b"another writer's record").unwrap();

    let error = pending.publish(b"candidate record").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::AlreadyExists);
    assert_eq!(fs::read(&destination).unwrap(), b"another writer's record");
    assert!(!temporary.exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn an_existing_record_in_a_shared_parent_is_refused_before_staging() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("shared-replacement");
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o770)).unwrap();
    let destination = directory.join("record.bin");
    fs::write(&destination, b"existing record").unwrap();

    let Err(error) = PendingRecord::create(&destination) else {
        panic!("prepared a replacement in a group-writable directory");
    };
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(fs::read(&destination).unwrap(), b"existing record");
    assert!(!directory.join(RECORD_STAGING_DIRECTORY).exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn replacement_refuses_a_parent_made_writable_after_preparation() {
    use std::os::unix::fs::PermissionsExt;

    let directory = record_test_directory("reopened-replacement-parent");
    let destination = directory.join("record.bin");
    fs::write(&destination, b"existing record").unwrap();
    let pending = PendingRecord::create(&destination).unwrap();
    let temporary = pending.temporary.clone();
    fs::set_permissions(&directory, fs::Permissions::from_mode(0o777)).unwrap();

    let error = pending.publish(b"candidate record").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert_eq!(fs::read(&destination).unwrap(), b"existing record");
    assert!(!temporary.exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn publication_preserves_a_fifo_installed_after_preparation() {
    use std::os::unix::fs::{FileTypeExt, MetadataExt, PermissionsExt};

    let directory = record_test_directory("late-fifo");
    for (name, mode, existed, refusal) in [
        ("shared.bin", 0o777, false, io::ErrorKind::AlreadyExists),
        ("new.bin", 0o700, false, io::ErrorKind::InvalidInput),
        ("existing.bin", 0o700, true, io::ErrorKind::InvalidInput),
    ] {
        fs::set_permissions(&directory, fs::Permissions::from_mode(mode)).unwrap();
        let destination = directory.join(name);
        if existed {
            fs::write(&destination, b"existing record").unwrap();
        }
        let pending = PendingRecord::create(&destination).unwrap();
        let temporary = pending.temporary.clone();
        if existed {
            fs::remove_file(&destination).unwrap();
        }
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&destination)
                .status()
                .unwrap()
                .success()
        );
        let identity = fs::symlink_metadata(&destination).unwrap().ino();

        let error = pending.publish(b"candidate record").unwrap_err();
        assert_eq!(error.kind(), refusal, "{name}");
        let entry = fs::symlink_metadata(&destination).unwrap();
        assert!(entry.file_type().is_fifo());
        assert_eq!(entry.ino(), identity);
        assert!(!temporary.exists());
    }
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(target_os = "macos")]
#[test]
fn replacement_refuses_an_extended_acl_added_after_preparation() {
    use std::os::unix::fs::MetadataExt;

    let directory = record_test_directory("late-parent-acl");
    let destination = directory.join("record.bin");
    fs::write(&destination, b"existing record").unwrap();
    let pending = PendingRecord::create(&destination).unwrap();
    let temporary = pending.temporary.clone();
    assert!(
        std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow add_file"])
            .arg(&directory)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::metadata(&directory).unwrap().mode() & 0o022, 0);

    let error = pending.publish(b"candidate record").unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::PermissionDenied);
    assert!(error.to_string().contains("extended ACL"), "{error}");
    assert_eq!(fs::read(&destination).unwrap(), b"existing record");
    assert!(!temporary.exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(target_os = "macos")]
#[test]
fn staging_refuses_inherited_acl_grants_even_at_owner_only_unix_mode() {
    use std::os::unix::fs::MetadataExt;

    let directory = record_test_directory("inherited-stage-acl");
    assert!(
        std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow add_file,directory_inherit"])
            .arg(&directory)
            .status()
            .unwrap()
            .success()
    );
    let destination = directory.join("record.bin");
    let refusal = match PendingRecord::create(&destination) {
        Ok(_) => panic!("admitted a staging directory with an extended ACL"),
        Err(error) => error,
    };
    assert_eq!(refusal.kind(), io::ErrorKind::PermissionDenied);
    assert!(refusal.to_string().contains("extended ACL"), "{refusal}");
    let staging = directory.join(RECORD_STAGING_DIRECTORY);
    assert_eq!(fs::metadata(&staging).unwrap().mode() & 0o077, 0);
    assert_eq!(fs::read_dir(&staging).unwrap().count(), 0);
    assert!(!destination.exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(unix, windows))]
#[test]
fn a_directory_destination_is_refused_before_running_the_producer() {
    let directory = record_test_directory("directory");
    let blocked = directory.join("directory.bin");
    fs::create_dir(&blocked).unwrap();
    let sentinel = blocked.join("sentinel");
    fs::write(&sentinel, b"existing contents").unwrap();

    // The solver would panic on this radius if reached before preparation.
    let refused =
        std::panic::catch_unwind(|| produce_into(&blocked, PHYSICAL_SUPPORT_RADIUS + 1, 1))
            .expect_err("the producer should refuse the directory");
    let message = refused.downcast_ref::<String>().unwrap();
    assert!(message.contains("cannot prepare"), "{message}");
    assert!(
        message.contains("record destination is a directory"),
        "{message}"
    );
    assert_eq!(fs::read(&sentinel).unwrap(), b"existing contents");
    #[cfg(unix)]
    {
        let fifo = directory.join("fifo");
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&fifo)
                .status()
                .unwrap()
                .success()
        );
        let Err(error) = PendingRecord::create(&fifo) else {
            panic!("admitted a FIFO as a record destination");
        };
        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }
    assert!(!directory.join(RECORD_STAGING_DIRECTORY).exists());
    fs::remove_dir_all(directory).unwrap();
}

#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
fn abandoned_and_failed_record_publications_only_remove_their_own_temporary_file() {
    let directory = record_test_directory("cleanup");
    let path = directory.join("record.bin");
    fs::write(&path, b"previous complete record").unwrap();
    let waiting = PendingRecord::create(&path).unwrap();
    let abandoned = PendingRecord::create(&path).unwrap();
    let abandoned_path = abandoned.temporary.clone();
    drop(abandoned);
    assert!(!abandoned_path.exists());
    assert!(waiting.temporary.is_file());
    assert_eq!(fs::read(&path).unwrap(), b"previous complete record");

    let mut malformed =
        BernsteinReferenceData::decode(include_bytes!("fixtures/bernstein_support12_C20.bin"))
            .unwrap();
    malformed.defects.pop();
    let refused = PendingRecord::create(&path).unwrap();
    let refused_path = refused.temporary.clone();
    assert_eq!(
        refused.publish_data(&malformed),
        Err(CertificateRefusal::BernsteinCodec {
            defect: BernsteinCodecDefect::Shape,
        })
    );
    assert!(!refused_path.exists());
    assert!(waiting.temporary.is_file());
    assert_eq!(fs::read(&path).unwrap(), b"previous complete record");

    let blocked = directory.join("existing-directory");
    let failed = PendingRecord::create(&blocked).unwrap();
    let failed_path = failed.temporary.clone();
    fs::create_dir(&blocked).unwrap();
    let sentinel = blocked.join("sentinel");
    fs::write(&sentinel, b"existing contents").unwrap();
    assert!(failed.publish(b"cannot replace a directory").is_err());
    assert!(!failed_path.exists());
    assert_eq!(fs::read(&sentinel).unwrap(), b"existing contents");
    assert!(waiting.temporary.is_file());
    assert_eq!(fs::read(&path).unwrap(), b"previous complete record");

    waiting.publish(b"complete replacement").unwrap();
    assert_eq!(fs::read(&path).unwrap(), b"complete replacement");
    fs::remove_dir_all(directory).unwrap();
}

/// Regenerates the committed smoke record:
/// `cargo test --release --test stokes3 produce_the_smoke -- --ignored --nocapture`.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
#[ignore = "rewrites the committed smoke record"]
fn produce_the_smoke_record() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(SMOKE);
    produce_into(&path, SMOKE_RADIUS, SMOKE_CELLS).unwrap();
}

#[test]
fn the_smoke_record_decodes_admits_and_certifies() {
    let bytes = include_bytes!("fixtures/bernstein_support12_C20.bin");
    assert!(bytes.len() < 200_000);
    let data = BernsteinReferenceData::decode(bytes).unwrap();
    assert_eq!(data.encode().unwrap(), bytes);
    let digest = fixture::sha256(&bytes[..bytes.len() - 32]);
    assert_eq!(data.digest, digest);
    let problem = problem();
    let reference = BernsteinReference::new(&problem, data).unwrap();
    assert_eq!(reference.digest(), &digest);
    assert_eq!(reference.support().radius(), SMOKE_RADIUS);
    assert_eq!(reference.cells(), SMOKE_CELLS);
    assert_eq!(reference.horizon(), &rational("1/5"));
    let certificate = check_bernstein_defect(&reference, reference.defects()).unwrap();
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.residual_support(), 2 * SMOKE_RADIUS);
    assert_eq!(certificate.reference().cells().len(), SMOKE_CELLS);
    for (cell, entry) in certificate.cells().iter().enumerate() {
        let (bound, eps) = (float(&big(entry.bound())), float(&big(entry.accepted())));
        println!("cell {cell:2}: eps_up {bound:.4e} eps {eps:.4e}");
        assert!(bound > 0.0 && bound <= eps);
    }
    let mut changed = bytes.to_vec();
    changed[bytes.len() / 2] ^= 1;
    assert_eq!(
        BernsteinReferenceData::decode(&changed),
        Err(CertificateRefusal::BernsteinCodec {
            defect: BernsteinCodecDefect::Digest
        })
    );
}

/// The support-32 production record, written to `NAVIER_BERNSTEIN_RECORD`:
/// `cargo test --release --test stokes3 produce_the_support_32 -- --ignored --nocapture`.
#[cfg(any(
    windows,
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[test]
#[ignore = "release producer of the support-32 record, minutes"]
fn produce_the_support_32_record() {
    produce_into(&record_path(), PHYSICAL_SUPPORT_RADIUS, PRODUCTION_CELLS).unwrap();
}

/// The position and value of the largest entry.
#[cfg(any(unix, windows))]
fn largest(values: &[f64]) -> (usize, f64) {
    values.iter().copied().enumerate().fold(
        (0, f64::MIN),
        |best, (i, x)| if x > best.1 { (i, x) } else { best },
    )
}

/// Decodes, admits and certifies the production record, every cell:
/// `cargo test --release --test stokes3 certify_the_support_32 -- --ignored --nocapture`.
#[cfg(any(unix, windows))]
#[test]
#[ignore = "release certification of the support-32 record, about 15 minutes"]
fn certify_the_support_32_record() {
    let start = Instant::now();
    let path = record_path();
    let bytes = read_record(&path).unwrap_or_else(|error| {
        panic!(
            "cannot read {}: {error}; produce it first or set NAVIER_BERNSTEIN_RECORD",
            path.display()
        )
    });
    let data = BernsteinReferenceData::decode(&bytes).unwrap();
    let decoded = start.elapsed();
    let problem = problem();
    let clock = Instant::now();
    let reference = BernsteinReference::new(&problem, data).unwrap();
    let admitted = clock.elapsed();
    let clock = Instant::now();
    let certificate = reference.certify().unwrap();
    let certified = clock.elapsed();
    let cells = reference.cells();
    println!(
        "{} bytes, digest {}; decode {decoded:?}, admission {admitted:?}, norm bounds {certified:?}",
        bytes.len(),
        reference
            .digest()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    );
    let bound = |pick: fn(&BernsteinBounds) -> &CertificateRational| -> Vec<f64> {
        certificate
            .cells()
            .iter()
            .map(|cell| float(&big(pick(cell.bounds()))))
            .collect()
    };
    for (name, values) in [
        ("V_c", bound(|b| &b.velocity)),
        ("D_c", bound(|b| &b.derivative)),
        ("H0_c", bound(|b| &b.base)),
    ] {
        let (cell, value) = largest(&values);
        println!(
            "max {name} {value:.6} at cell {cell} (t in [{:.2}, {:.2}] s)",
            cell as f64 / 100.0,
            (cell + 1) as f64 / 100.0
        );
    }

    // Every cell's bound, in parallel, so a refusal still leaves the numbers.
    let clock = Instant::now();
    let defect = BernsteinDefect::new(&reference).unwrap();
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let mut eps_up = vec![0.0_f64; cells];
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                let defect = &defect;
                scope.spawn(move || {
                    (t..cells)
                        .step_by(threads)
                        .map(|cell| (cell, float(&big(&defect.cell_bound(cell).unwrap()))))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        for handle in handles {
            for (cell, value) in handle.join().unwrap() {
                eps_up[cell] = value;
            }
        }
    });
    let parallel = clock.elapsed();
    let supplied: Vec<f64> = reference.defects().iter().map(|x| float(&big(x))).collect();
    let mut sorted = eps_up.clone();
    sorted.sort_by(f64::total_cmp);
    let (worst, maximum) = largest(&eps_up);
    println!(
        "eps_up: max {maximum:.4e} at cell {worst}, median {:.4e}, first {:.4e}, last {:.4e}, min {:.4e} ({threads} threads, {parallel:?})",
        sorted[cells / 2],
        eps_up[0],
        eps_up[cells - 1],
        sorted[0]
    );
    for target in [2e-5, 1e-5] {
        let over: Vec<_> = (0..cells).filter(|c| eps_up[*c] > target).collect();
        println!(
            "cells with eps_up > {target:e}: {} {:?}",
            over.len(),
            &over[..over.len().min(40)]
        );
    }
    let short: Vec<_> = (0..cells).filter(|c| eps_up[*c] > supplied[*c]).collect();
    let ratio = (0..cells)
        .map(|c| eps_up[c] / supplied[c])
        .fold(0.0, f64::max);
    println!(
        "cells with eps_up above the supplied eps: {} {:?}; max eps_up/eps {ratio:.4}",
        short.len(),
        &short[..short.len().min(40)]
    );
    for cell in [0, 1, 147, 400, cells - 1] {
        println!(
            "cell {cell}: eps_up {:.4e} eps {:.4e}",
            eps_up[cell], supplied[cell]
        );
    }

    let clock = Instant::now();
    let checked = check_bernstein_defect(&reference, reference.defects());
    println!(
        "check_bernstein_defect: {:?} in {:?}; total {:?}",
        checked.as_ref().map(|c| c.cells().len()),
        clock.elapsed(),
        start.elapsed()
    );
    // The numbers above are printed first; the certificate is required.
    let certificate = checked.expect("the production record fails its defect check");
    assert_eq!(certificate.evidence(), SupplierEvidence::Conditional);
    assert_eq!(certificate.cells().len(), cells);
    for (cell, entry) in certificate.cells().iter().enumerate() {
        assert_eq!(float(&big(entry.bound())), eps_up[cell]);
    }
}

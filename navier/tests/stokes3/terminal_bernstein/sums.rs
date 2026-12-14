//! The exact defect sums of the smoke record, an oracle for external
//! checkers: `bernstein_support12_C20.sums.txt` holds, per cell `c` and
//! coefficient `j`, the six rationals of [`BernsteinDefect::cell_sums`].
//! Regenerate it after a change to the record or the kernel with
//! `cargo test --test stokes3 produce_the_smoke_sums -- --ignored`.
use super::super::terminal_verdict::{big, problem};
use navier::cartesian::{BernsteinDefect, BernsteinReference, BernsteinReferenceData};
use num_bigint::BigInt;
use num_rational::BigRational as R;
use std::fmt::Write;

const SUMS: &str = "tests/stokes3/fixtures/bernstein_support12_C20.sums.txt";
const SCHEMA: &str = "navier.stokes3.bernstein-defect-sums.v1";

fn reference() -> BernsteinReference {
    let bytes = include_bytes!("../fixtures/bernstein_support12_C20.bin");
    let data = BernsteinReferenceData::decode(bytes).unwrap();
    BernsteinReference::new(&problem(), data).unwrap()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// `num/den`, lowest terms, the sign on the numerator.
fn spell(x: &R) -> String {
    format!("{}/{}", x.numer(), x.denom())
}

/// The whole oracle file of `reference`.
fn render(reference: &BernsteinReference) -> String {
    let defect = BernsteinDefect::new(reference).unwrap();
    let mut out = String::new();
    writeln!(
        out,
        "# {SCHEMA} record={} rows={} cells={} outputs={}",
        hex(reference.digest()),
        reference.support().frequencies().len(),
        reference.cells(),
        defect.signed_outputs() / 2
    )
    .unwrap();
    for cell in 0..reference.cells() {
        let sums = defect.cell_sums(cell).unwrap();
        for (j, term) in sums.terms().iter().enumerate() {
            write!(out, "{cell} {j}").unwrap();
            for x in term {
                write!(out, " {}", spell(x)).unwrap();
            }
            out.push('\n');
        }
    }
    out
}

/// Writes the oracle file; see the module documentation.
#[test]
#[ignore = "rewrites the committed defect sums"]
fn produce_the_smoke_sums() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(SUMS);
    std::fs::write(&path, render(&reference())).unwrap();
}

#[test]
fn the_smoke_sums_match_the_committed_oracle() {
    let saved = include_str!("../fixtures/bernstein_support12_C20.sums.txt");
    let computed = render(&reference());
    assert_eq!(saved.lines().count(), 1 + 20 * 13);
    for (number, (saved, computed)) in saved.lines().zip(computed.lines()).enumerate() {
        assert_eq!(saved, computed, "line {}", number + 1);
    }
    assert_eq!(saved, computed);
}

fn q(n: i64, d: i64) -> R {
    R::new(BigInt::from(n), BigInt::from(d))
}

/// The pinned `pi_lo < pi < pi_hi = pi_lo + 10^-20` of the checker.
fn pinned_pi() -> (R, R) {
    let denominator = BigInt::from(10).pow(20);
    let lower: BigInt = "314159265358979323846".parse().unwrap();
    (
        R::new(lower.clone(), denominator.clone()),
        R::new(lower + 1, denominator),
    )
}

/// `sum_k c_k pi^k = sum_(o, a) x^2` on the terminal fixture torus, with `alpha = a pi`
/// and `gamma = g pi^2`.
fn coefficients(term: &[R; 6], d: &R) -> [R; 5] {
    let a = sigma() / d;
    let (b, g) = (q(600, 1), q(1, 20) / (d * d));
    let two = q(2, 1);
    let [zz, zt, ze, tt, te, ee] = term;
    [
        &b * &b * tt,
        &two * &a * &b * zt,
        &a * &a * zz + &two * &b * &g * te,
        &two * &a * &g * ze,
        &g * &g * ee,
    ]
}

/// `sum_k c_k pi^k`, exact.
fn evaluate(c: &[R; 5], pi: &R) -> R {
    c.iter().rev().fold(q(0, 1), |acc, c| acc * pi + c)
}

/// `[lo, hi]` of `sum_k c_k pi^k` for `pi` in `[pi_lo, pi_hi]`: each
/// increasing monomial takes its end by the sign of `c_k`.
fn range(c: &[R; 5], (pi_lo, pi_hi): (&R, &R)) -> (R, R) {
    let (mut lo, mut hi) = (q(0, 1), q(0, 1));
    let (mut power_lo, mut power_hi) = (q(1, 1), q(1, 1));
    for c in c {
        if *c >= q(0, 1) {
            lo += c * &power_lo;
            hi += c * &power_hi;
        } else {
            lo += c * &power_hi;
            hi += c * &power_lo;
        }
        power_lo *= pi_lo;
        power_hi *= pi_hi;
    }
    (lo, hi)
}

fn sigma() -> R {
    R::new(BigInt::from(1), BigInt::from(25) << 56)
}

/// `eps_up^2` of cell 0 against the oracle polynomial with the pinned `pi`:
/// above the rigorous lower end of the interval evaluation, at least the
/// exact value at both ends of the pinned interval, and within `10^-24` of
/// the larger (measured `4.6 10^-28`, the outward rounding).
#[test]
fn the_sums_bracket_the_cell_zero_bound() {
    let reference = reference();
    let problem = problem();
    // The constants `coefficients` and the factor below assume.
    assert_eq!(big(reference.width()), q(1, 100));
    assert_eq!(reference.scale().exponent(), -56);
    assert_eq!(reference.scale().denominator().get(), 25);
    let nu = problem.viscosity();
    assert_eq!((nu.numerator(), nu.denominator()), (1, 20));
    let volume: i128 = problem
        .lengths()
        .iter()
        .map(|l| {
            assert_eq!(l.denominator(), 1);
            l.numerator()
        })
        .product();
    assert_eq!(volume, 30);
    let defect = BernsteinDefect::new(&reference).unwrap();
    let d = q(reference.support().wave_denominator(), 1);
    let (pi_lo, pi_hi) = pinned_pi();
    let binomial = [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1];
    let (mut low, mut exact) = (q(0, 1), q(0, 1));
    for (term, c) in defect.cell_sums(0).unwrap().terms().iter().zip(binomial) {
        // `2 |T| sigma^2/C(12, j)^2`, `|T| = 30`.
        let factor = q(60, c * c) * sigma() * sigma();
        let polynomial = coefficients(term, &d);
        low = low.max(&factor * range(&polynomial, (&pi_lo, &pi_hi)).0);
        for pi in [&pi_lo, &pi_hi] {
            exact = exact.max(&factor * evaluate(&polynomial, pi));
        }
    }
    let bound = big(&defect.cell_bound(0).unwrap());
    let squared = &bound * &bound;
    let slack = (&squared - &exact) / &exact;
    println!(
        "cell 0: eps_up {:.6e}, (eps_up^2 - exact)/exact = {:.3e}, (exact - lo)/exact = {:.3e}",
        float(&bound),
        float(&slack),
        float(&((&exact - &low) / &exact))
    );
    assert!(low <= squared);
    assert!(slack >= q(0, 1));
    assert!(slack <= R::new(BigInt::from(1), BigInt::from(10).pow(24)));
}

/// `x` to about 60 bits, for printing.
fn float(x: &R) -> f64 {
    let (n, d) = (x.numer(), x.denom());
    let (sn, sd) = (n.bits().saturating_sub(60), d.bits().saturating_sub(60));
    let top: f64 = (n >> sn).to_string().parse().unwrap();
    let bottom: f64 = (d >> sd).to_string().parse().unwrap();
    top / bottom * 2_f64.powi(sn as i32 - sd as i32)
}

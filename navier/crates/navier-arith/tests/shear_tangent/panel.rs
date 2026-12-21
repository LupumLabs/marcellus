//! Exact endpoint replay of the independent 64-panel proposal.
//! The fixture stores the first detector panel, then the two real
//! (1,1) and (−1,−1) coefficients of the final scalar for each degree.
use super::{HomStatus, Margin, check_u512_product_lt_shifted};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

const SIDE: usize = 25;
const MODES: usize = SIDE * SIDE;
const DEGREES: usize = 7;
const DETECTOR: usize = DEGREES * MODES * 2;
const INPUT: &[u8; (DETECTOR + 2 * DEGREES) * 8] =
    include_bytes!("../fixtures/shear_panel_endpoints.bin");

fn coefficient(i: usize) -> Q {
    let bits = INPUT[8 * i..8 * i + 8].try_into().unwrap();
    Q::from_float(f64::from_le_bytes(bits)).expect("finite dyadic coefficient")
}

fn endpoints() -> (Q, Q) {
    // Symmetrize before evaluating T_n(-1). Each conjugate pair
    // contributes once in the half-average norm. Omit the mean.
    let component = |k: usize, imag: usize| {
        let mut sum = Q::default();
        for n in 0..DEGREES {
            let offset = 2 * n * MODES + imag;
            let pos = coefficient(offset + 2 * k);
            let neg = coefficient(offset + 2 * (MODES - 1 - k));
            let pair = if imag == 0 { pos + neg } else { pos - neg };
            if n % 2 == 0 {
                sum += pair;
            } else {
                sum -= pair;
            }
        }
        sum / BigInt::from(2)
    };
    let mass = (MODES / 2 + 1..MODES)
        .map(|k| component(k, 0).pow(2) + component(k, 1).pow(2))
        .sum();
    let reading = (0..2 * DEGREES)
        .map(|i| coefficient(DETECTOR + i))
        .sum::<Q>()
        / BigInt::from(2);
    (mass, reading)
}

fn limbs(x: &BigInt) -> [u64; 4] {
    let (sign, digits) = x.to_u64_digits();
    assert!(sign != Sign::Minus && digits.len() <= 4);
    let mut word = [0; 4];
    word[..digits.len()].copy_from_slice(&digits);
    word
}

fn strict(a: &Q, b: &Q) -> String {
    assert!(a < b);
    let (n, d, u, s) = (a.numer(), a.denom(), b.numer(), b.denom());
    assert_eq!(
        check_u512_product_lt_shifted(limbs(n), limbs(s), 0, limbs(u), limbs(d), 0, true),
        HomStatus::Ok
    );
    format!("{n} {d} {u} {s}")
}

fn comparisons() -> [String; 3] {
    let (mass, reading) = endpoints();
    assert_eq!(mass.denom(), &BigInt::from(2).pow(252));
    assert_eq!(reading.denom(), &BigInt::from(2).pow(105));
    let threshold = |ticks: u128| {
        let endpoint = Q::new(ticks.into(), BigInt::from(10).pow(19));
        (&reading - Q::new(6_536_688.into(), 10_000_000.into()) - endpoint)
            * Q::new(96.into(), 125.into())
    };
    // A larger detector mass reduces the frozen trial price.
    [
        format!("panel.trace {} {}", mass.numer(), reading.numer()),
        strict(&mass, &threshold(16_769_299_013_024_158_575)),
        strict(&threshold(16_769_299_013_024_158_576), &mass),
    ]
}

#[test]
fn frozen_price_straddles_adjacent_decimal_ticks() {
    comparisons();
}

// These are exact finite decimals, not binary64 estimates. Refuse
// unrepresentable precision instead of rounding a cap down.
fn ticks(text: &str) -> u128 {
    let (whole, fraction) = text.split_once('.').unwrap();
    assert!(
        whole
            .bytes()
            .chain(fraction.bytes())
            .all(|b| b.is_ascii_digit())
    );
    assert!(!whole.is_empty() && (1..=32).contains(&fraction.len()));
    let n: u128 = format!("{whole}{fraction}").parse().unwrap();
    n.checked_mul(10_u128.pow(32 - fraction.len() as u32))
        .unwrap()
}

fn panel_rows() -> impl Iterator<Item = String> {
    // Strain, detector and scalar gradients, then velocity, detector
    // and scalar residuals, in increasing physical time.
    const LIMITS: [(u128, u128); 6] = [
        (51, 10),
        (3, 1),
        (28, 1),
        (1, 125_000_000),
        (67, 125_000_000),
        (7, 5_000_000),
    ];
    let rows = include_str!("../fixtures/shear_panel_caps.txt");
    assert_eq!(rows.lines().count(), 64);
    rows.lines().enumerate().map(|(i, line)| {
        use std::fmt::Write;
        let mut expected = format!("panel {i}");
        let mut cols = line.split_ascii_whitespace();
        for (units, scale) in LIMITS {
            let num = ticks(cols.next().expect("panel entry"));
            let den = 10_u128.pow(32);
            let cap = Margin {
                num,
                den,
                units,
                scale,
            };
            assert_eq!(cap.check(), HomStatus::Ok, "panel {i} at {units}/{scale}");
            write!(&mut expected, " {num} {den} {units} {scale}").unwrap();
        }
        assert_eq!(cols.next(), None);
        expected
    })
}

#[test]
fn all_panels_pass_the_strict_caps() {
    assert_eq!(panel_rows().count(), 64);
}

pub(super) fn compare_export<'a>(lines: &mut impl Iterator<Item = &'a str>) {
    for expected in comparisons().into_iter().chain(panel_rows()) {
        assert_eq!(lines.next(), Some(expected.as_str()));
    }
}

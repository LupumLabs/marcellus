//!. Rebuild the spatial fractions consumed by Meaning.ShearChain.

use navier_arith::hom_poly::{HomStatus, check_u512_product_lt_shifted};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use proptest::prelude::*;

type Word = [u64; 4];

fn encode(n: &BigInt) -> Option<Word> {
    let (sign, limbs) = n.to_u64_digits();
    if sign == Sign::Minus || limbs.len() > 4 {
        return None;
    }
    let mut word = [0; 4];
    word[..limbs.len()].copy_from_slice(&limbs);
    Some(word)
}

fn below(error: &BigRational, units: u64, scale: u64) -> Option<HomStatus> {
    assert_ne!(scale, 0);
    Some(check_u512_product_lt_shifted(
        encode(error.numer())?,
        [scale, 0, 0, 0],
        0,
        [units, 0, 0, 0],
        encode(error.denom())?,
        0,
        true,
    ))
}

fn ratio(n: u32) -> BigRational {
    BigRational::new(40.into(), BigInt::from(n).pow(2) + 2)
}

fn spatial(cut: u32, t: BigRational) -> BigRational {
    assert!((5..=28).contains(&cut));
    let boundary: BigRational = (6..=cut).map(ratio).product();
    let outer = &boundary * ratio(cut + 1);
    let one = BigRational::from_integer(1.into());
    let cross = &t * boundary * &outer * BigInt::from(4 * 20 * 35_u64.pow(3));
    let retained = (&t * &outer).pow(2) * BigInt::from(2 * 20 * 20 * 35_u64.pow(4));
    let omitted = outer.pow(2) * BigInt::from(2 * 35 * 35) / (one - ratio(cut + 2).pow(2));
    cross + retained + omitted
}

fn bracket_end() -> BigRational {
    BigRational::new(130_126_079_520_u64.into(), 10_u64.pow(12).into())
}

fn budgets() -> [(BigRational, u64, u64); 3] {
    [
        (bracket_end(), 834, 10_u64.pow(15)),
        (BigRational::new(7.into(), 50.into()), 952, 10_u64.pow(15)),
        (BigRational::from_integer(4.into()), 639, 10_u64.pow(12)),
    ]
}

#[test]
fn the_same_cut_pays_for_the_probes_curvature_and_outer_cells() {
    for (time, units, scale) in budgets() {
        let error = spatial(20, time);
        assert_eq!(below(&error, units, scale), Some(HomStatus::Ok));
        assert_eq!(
            below(&error, units - 1, scale),
            Some(HomStatus::BracketFailed)
        );
    }
}

#[test]
fn cutoff_18_fits_but_misses_the_probe_budget() {
    assert_eq!(
        below(&spatial(18, bracket_end()), 834, 10_u64.pow(15)),
        Some(HomStatus::BracketFailed)
    );
}

#[test]
fn a_smaller_error_can_outgrow_either_operand() {
    let at_22 = spatial(22, bracket_end());
    let at_28 = spatial(28, bracket_end());
    assert!(at_28 < at_22 && at_22 < spatial(20, bracket_end()));

    // At 22 only the denominator exceeds four limbs. At 28 both do.
    assert!(encode(at_22.numer()).is_some());
    assert!(encode(at_22.denom()).is_none());
    assert_eq!(below(&at_22, 834, 10_u64.pow(15)), None);
    assert!(encode(at_28.numer()).is_none());
    assert!(encode(at_28.denom()).is_none());
    assert_eq!(below(&at_28, 834, 10_u64.pow(15)), None);
}

#[test]
fn a_small_exterior_gain_is_not_an_amplitude_bound() {
    // True row (1, ε), retained row (1, 0). The exterior unit input sees ε.
    let epsilon = BigRational::new(1.into(), 1_000_000.into());
    let gain_error = epsilon.pow(2);
    assert_eq!(below(&gain_error, 1, 1_000_000_000), Some(HomStatus::Ok));
    assert_eq!(
        below(&epsilon, 1, 1_000_000_000),
        Some(HomStatus::BracketFailed)
    );
    assert_eq!(
        below(&gain_error, 1, 10_u64.pow(12)),
        Some(HomStatus::BracketFailed)
    );
}

proptest! {
    #[test]
    fn encoding_preserves_the_strict_cut(n in 5..=20_u32, tick in 0..=4_000_000_u64) {
        let error = spatial(n, BigRational::new(tick.into(), 1_000_000.into()));
        let scale = 10_u64.pow(15);
        let scaled = error.clone() * BigInt::from(scale);
        if let Ok(floor) = u64::try_from(scaled.to_integer()) {
            prop_assert_eq!(below(&error, floor, scale), Some(HomStatus::BracketFailed));
            if let Some(next) = floor.checked_add(1) {
                prop_assert_eq!(below(&error, next, scale), Some(HomStatus::Ok));
            }
        } else {
            prop_assert_eq!(below(&error, u64::MAX, scale), Some(HomStatus::BracketFailed));
        }
    }
}

#[test]
#[ignore = "run under lake env after building Navier.HomPolyCapture.Meaning.ShearChain"]
fn lean_and_rust_use_identical_reduced_operands() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let export = std::process::Command::new("lean")
        .current_dir(root.join("../../proofs"))
        .arg("--run")
        .arg(root.join("tests/fixtures/shear_chain.lean"))
        .output()
        .expect("run the Lean spatial operand exporter");
    assert!(
        export.status.success(),
        "{}",
        String::from_utf8_lossy(&export.stderr)
    );
    let text = std::str::from_utf8(&export.stdout).expect("decimal operands");
    let mut rows = text.lines();
    let primary = budgets().map(|(time, units, scale)| (20, time, units, scale));
    let short = (18, bracket_end(), 834, 10_u64.pow(15));
    for (cut, time, units, scale) in primary.into_iter().chain([short]) {
        let e = spatial(cut, time);
        let expected = format!("{} {} {units} {scale}", e.numer(), e.denom());
        assert_eq!(rows.next(), Some(expected.as_str()));
    }
    assert_eq!(rows.next(), None);
}

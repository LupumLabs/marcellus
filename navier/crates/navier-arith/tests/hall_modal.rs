//! common-gain and two-block Hall comparisons.

use navier_arith::hom_poly::{HomStatus, check_u512_product_lt_shifted};
use num_bigint::BigUint;
use num_rational::BigRational;
use proptest::prelude::*;

// Inputs h and g are in units of 1/2000. A separate rate denominator
// also admits the exact tie at 875/212.
const GRID: u16 = 2_000;
const CAP: u16 = 7 * GRID / 5;
const BITS: u32 = 80;

#[derive(Clone, Copy, Debug)]
struct Sample {
    h: u16,
    gain: u16,
    rate_num: u16,
    rate_den: u16,
}

#[derive(Debug, PartialEq, Eq)]
struct Operands {
    gain_sq: u128,
    load: u128,
    lower_margin: u128,
    upper_margin: u128,
}

impl Sample {
    fn enclose(self, bits: u32) -> Option<Operands> {
        assert!(bits <= BITS);
        if !(1..=GRID).contains(&self.h)
            || !(GRID..=CAP).contains(&self.gain)
            || self.rate_num == 0
            || self.rate_den == 0
        {
            return None;
        }
        let grid = u128::from(GRID);
        let h = u128::from(self.h);
        let g = u128::from(self.gain);
        let alpha = g - grid;
        let gamma = u128::from(CAP) - g;
        let rate = u128::from(self.rate_num);
        let denominator = u128::from(self.rate_den) * grid * grid;

        // g < 2^12, h < 2^11, both margins < 2^10 and rate < 2^16.
        // Each unscaled numerator is below 2^37, so 80 more bits fit u128.
        Some(Operands {
            gain_sq: ((15 * g * g) << bits).div_ceil(grid * grid),
            load: ((4 * grid * gamma + h * alpha) << bits).div_ceil(grid * grid),
            lower_margin: ((rate * h * alpha) << bits) / denominator,
            upper_margin: ((rate * h * gamma) << bits) / denominator,
        })
    }

    // Evaluate (7.6) directly, independently of clearing denominators.
    fn exact_cost_passes(self) -> bool {
        let ratio = |num: u16, den: u16| BigRational::new(num.into(), den.into());
        let h = ratio(self.h, GRID);
        let g = ratio(self.gain, GRID);
        let rate = ratio(self.rate_num, self.rate_den);
        let cost = ratio(15, 16) * g.pow(2) / h.pow(2)
            * ((&g - ratio(1, 1)).recip() + h / (ratio(4, 1) * (ratio(7, 5) - g)));
        cost < rate.pow(2)
    }
}

fn word(n: u128) -> [u64; 4] {
    [n as u64, (n >> 64) as u64, 0, 0]
}

impl Operands {
    fn check(&self) -> HomStatus {
        check_u512_product_lt_shifted(
            word(self.gain_sq),
            word(self.load),
            0,
            word(self.lower_margin),
            word(self.upper_margin),
            6,
            true,
        )
    }
}

#[test]
fn m4_common_rate_straddles_the_sharp_threshold() {
    // The two consecutive grid rates bracket 9 sqrt(6) / 4.
    let modes = |rate_num| {
        [GRID / 2, GRID].map(|h| {
            Sample {
                h,
                gain: 6 * GRID / 5,
                rate_num,
                rate_den: GRID,
            }
            .enclose(BITS)
            .unwrap()
            .check()
        })
    };
    assert_eq!(modes(11_022), [HomStatus::BracketFailed, HomStatus::Ok]);
    assert_eq!(modes(11_023), [HomStatus::Ok, HomStatus::Ok]);
}

#[test]
fn exactly_representable_tie_fails_the_strict_gate() {
    // h = 53/80, g = 5/4 and rate * h = 175/64. All four factors
    // are exact on this grid and 6000 * 196 = 64 * 175 * 105.
    let sample = Sample {
        h: 1_325,
        gain: 2_500,
        rate_num: 875,
        rate_den: 212,
    };
    let operands = sample.enclose(8).unwrap();
    assert_eq!(
        operands,
        Operands {
            gain_sq: 6_000,
            load: 196,
            lower_margin: 175,
            upper_margin: 105,
        }
    );
    assert_eq!(operands.check(), HomStatus::BracketFailed);
    assert!(!sample.exact_cost_passes());
}

#[test]
fn coarse_enclosure_can_lose_a_strict_mode() {
    // h = 3/4, g = 5/4. At scale eight the exact factors are
    // 375/2, 63/10, 51/8 and 153/40. All four need rounding.
    let sample = Sample {
        h: 1_500,
        gain: 2_500,
        rate_num: 17,
        rate_den: 4,
    };
    let coarse = sample.enclose(3).unwrap();
    assert_eq!(
        coarse,
        Operands {
            gain_sq: 188,
            load: 7,
            lower_margin: 6,
            upper_margin: 3,
        }
    );
    assert!(sample.exact_cost_passes());
    assert_eq!(coarse.check(), HomStatus::BracketFailed);
    assert_eq!(sample.enclose(BITS).unwrap().check(), HomStatus::Ok);
}

#[test]
fn zero_margins_reject_both_gain_endpoints() {
    let sample = Sample {
        h: GRID,
        gain: 6 * GRID / 5,
        rate_num: 5,
        rate_den: 1,
    };
    let operands = sample.enclose(0).unwrap();
    assert_eq!(operands.gain_sq, 22);
    assert_eq!(operands.check(), HomStatus::Ok);
    for gain in [GRID, CAP] {
        let boundary = Sample { gain, ..sample }.enclose(BITS).unwrap();
        assert_eq!(boundary.check(), HomStatus::BracketFailed);
    }
    // Beyond the endpoints a negative margin cannot bound an unsigned operand.
    for gain in [GRID - 1, CAP + 1] {
        assert_eq!(Sample { gain, ..sample }.enclose(BITS), None);
    }
}

// Both diagonals round down and the absolute cross term rounds up.
// Unlike the common-gain comparison, neither product has a shift.
fn block(first: u128, second: u128, cross: u128) -> HomStatus {
    check_u512_product_lt_shifted(
        word(cross),
        word(cross),
        0,
        word(first),
        word(second),
        0,
        true,
    )
}

#[test]
fn radius_442_tightest_blocks_pass_at_96_fractional_bits() {
    // Blocks (1,4) at j=300 and (2,3) at j=299 for the 1200-site witness.
    for (a, b, r) in [
        (
            564_569_751_158_287_889_835_989_043,
            55_824_716_980_459_357_096_590_151,
            85_962_273_429_751_144_821_791_535,
        ),
        (
            206_359_357_834_903_529_686_311_819,
            813_345_049_529_042_307_890_442_001,
            61_401_267_232_994_231_185_994_972,
        ),
    ] {
        assert_eq!(block(a, b, r), HomStatus::Ok);
    }
}

#[test]
fn singular_block_rejects_even_with_positive_diagonals() {
    let scale = 1_u128 << 96;
    assert_eq!(block(scale, 4 * scale, 2 * scale - 1), HomStatus::Ok);
    assert_eq!(block(scale, 4 * scale, 2 * scale), HomStatus::BracketFailed);
    assert_eq!(block(0, scale, 0), HomStatus::BracketFailed);
}

proptest! {
    #[test]
    fn block_threshold_matches_integer_square_root(a in 1..=u128::MAX, b in 1..=u128::MAX) {
        // The last admissible cross term is floor(sqrt(ab - 1)).
        let limit = (BigUint::from(a) * b - 1_u8).sqrt();
        let r = u128::try_from(limit).unwrap();
        prop_assert_eq!(block(a, b, r), HomStatus::Ok);
        prop_assert_eq!(block(a, b, r + 1), HomStatus::BracketFailed);
    }

    #[test]
    fn outward_comparison_matches_the_rational_cost(
        h in 1..=GRID,
        gain in GRID + 1..CAP,
        rate_num in 1..=32 * GRID,
    ) {
        // With this common input grid the exact product gap is a multiple
        // of GRID^-6. The left factors are below 30 and 2, the right ones
        // below 13 each. Outward rounding changes the gap by less than
        // (30 + 2 + 1 + 64 * 26) / 2^80 < GRID^-6, and preserves rejection
        // at equality. This equivalence is specific to the sampled range.
        let sample = Sample { h, gain, rate_num, rate_den: GRID };
        let status = sample.enclose(BITS).unwrap().check();
        let expected = if sample.exact_cost_passes() {
            HomStatus::Ok
        } else {
            HomStatus::BracketFailed
        };
        prop_assert_eq!(status, expected);
    }
}

#[test]
#[ignore = "run under lake env in proofs after building Navier.Hall.Replay"]
fn compiled_checker_accepts_all_proved_hall_rows() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let output = std::process::Command::new("lean")
        .current_dir(root.join("../../proofs"))
        .arg("--run")
        .arg(root.join("tests/fixtures/hall_rows.lean"))
        .output()
        .expect("run the Lean Hall operand exporter");
    assert!(
        output.status.success(),
        "Hall export failed\n{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let table = std::str::from_utf8(&output.stdout).expect("ASCII Hall operands");
    let mut rows = table.lines();
    for j in 1..=300 {
        let mut fields = rows.next().expect("missing Hall row").split_whitespace();
        let [index, x, y, r, u, v, s] = std::array::from_fn(|_| {
            fields
                .next()
                .expect("missing Hall operand")
                .parse::<u64>()
                .expect("operand must fit the first limb")
        });
        assert_eq!(index, j);
        assert_eq!(fields.next(), None, "extra operand in row {j}");
        for (name, a, b, c) in [("14", x, y, r), ("23", u, v, s)] {
            let status = block(a.into(), b.into(), c.into());
            assert_eq!(status, HomStatus::Ok, "row {j}, block {name}");
        }
    }
    assert_eq!(rows.next(), None, "unexpected Hall row");
}

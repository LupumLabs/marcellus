//! Compare the reconstructed polynomial and the strict margins with Lean.

use super::{Polynomial, crossover, quartic_numerator};
use navier_arith::hom_poly::{HomStatus, check_u512_product_lt_shifted};
use num_bigint::{BigInt, BigUint, Sign};
use proptest::prelude::*;
use std::process::Command;

mod branch;
#[path = "ensemble.rs"]
mod ensemble;
#[path = "galerkin.rs"]
mod galerkin;
#[path = "launch_work.rs"]
mod launch_work;
#[path = "panel.rs"]
mod panel;
#[path = "reachable.rs"]
mod reachable;

#[derive(Clone, Copy)]
struct Margin {
    num: u128,
    den: u128,
    units: u128,
    scale: u128,
}

impl Margin {
    fn check(self) -> HomStatus {
        fn word(x: u128) -> [u64; 4] {
            [x as u64, (x >> 64) as u64, 0, 0]
        }
        check_u512_product_lt_shifted(
            word(self.num),
            word(self.scale),
            0,
            word(self.units),
            word(self.den),
            0,
            true,
        )
    }
}

/// Signed value endpoints in units of 10⁻¹⁰.
pub(super) struct PeakBox {
    pub(super) lo: i64,
    pub(super) hi: i64,
}

struct PeakGrid {
    scale: u64,
    decay: [u64; 2],
    time: [u64; 2],
}

const COARSE: PeakGrid = PeakGrid {
    scale: 10_u64.pow(9),
    decay: [522_936_638, 522_936_639],
    time: [648_294_972, 648_294_973],
};

const FINE: PeakGrid = PeakGrid {
    scale: 10_u64.pow(14),
    decay: [52_293_663_821_004, 52_293_663_821_005],
    time: [64_829_497_290_000, 64_829_497_291_000],
};

#[derive(Clone, Copy)]
enum Reading {
    Value,
    NegativeSlope,
}

impl PeakGrid {
    fn enclose(&self, poly: &Polynomial, reading: Reading) -> PeakBox {
        let grid = BigInt::from(self.scale);
        let mut lo = BigInt::default();
        let mut hi = BigInt::default();
        for (&(i, j), c) in poly {
            let mut charge = |degree: u32, factor: u32, sign: Sign| {
                let floor = |side: usize| {
                    let x = BigInt::from(self.decay[side]);
                    let t = BigInt::from(self.time[side]);
                    let n = c.numer().magnitude() * factor * 10_u64.pow(10);
                    BigInt::from(n) * x.pow(i) * t.pow(degree) / (c.denom() * grid.pow(i + degree))
                };
                // Lean charges one unit per list entry, even for a zero power derivative.
                if sign == Sign::Minus {
                    lo -= floor(1) + 1;
                    hi -= floor(0);
                } else {
                    lo += floor(0);
                    hi += floor(1) + 1;
                }
            };
            let sign = c.numer().sign();
            match reading {
                Reading::Value => charge(j, 1, sign),
                Reading::NegativeSlope => {
                    charge(j, i, sign);
                    charge(j.saturating_sub(1), j, -sign);
                }
            }
        }
        PeakBox {
            lo: lo.try_into().unwrap(),
            hi: hi.try_into().unwrap(),
        }
    }
}

pub(super) fn peak_box(poly: &Polynomial) -> PeakBox {
    COARSE.enclose(poly, Reading::Value)
}

// At the linear peak G' vanishes exactly, so -K' = -N'/G.
fn slope_margins(slope: PeakBox) -> [Margin; 2] {
    [
        Margin {
            num: 74_845_239,
            den: 100_000_000,
            units: slope.lo.try_into().expect("negative derivative"),
            scale: 23_592_606_130,
        },
        Margin {
            num: slope.hi.try_into().expect("negative derivative"),
            den: 23_592_606_129,
            units: 74_845_241,
            scale: 100_000_000,
        },
    ]
}

#[test]
fn nine_place_peak_box_loses_both_retiming_margins() {
    let poly = quartic_numerator();
    for (grid, expected) in [(&COARSE, HomStatus::BracketFailed), (&FINE, HomStatus::Ok)] {
        let slope = grid.enclose(&poly, Reading::NegativeSlope);
        for row in slope_margins(slope) {
            assert_eq!(row.check(), expected);
        }
    }
}

// At slope 0.192 the passive allowance is 0.768 (1.68 + 0.192 s - f).
// The small-roll endpoint uses s ≥ b² and f ≤ 4.07 b. The other uses f ≤ 6.
fn column_margins(roll_milli: u16, spend_milli: u16) -> [Margin; 2] {
    let b = u128::from(roll_milli);
    let s = u128::from(spend_milli);
    let row = |units, scale| Margin {
        num: u128::from(FINE.decay[1]).pow(2),
        den: u128::from(FINE.scale).pow(2),
        units,
        scale,
    };
    // A nonpositive allowance always fails the strict squared comparison.
    let small = (1_680_000_000 + 192 * b * b).saturating_sub(4_070_000 * b);
    let large = (192 * s).saturating_sub(4_320_000);
    [
        row(768 * small, 10_u128.pow(12)),
        row(768 * large, 10_u128.pow(9)),
    ]
}

#[test]
fn column_cutoffs_lose_their_passive_margin_one_tick_inward() {
    use HomStatus::{BracketFailed, Ok};
    assert_eq!(
        column_margins(1000, 0).map(Margin::check),
        [BracketFailed; 2]
    );
    assert_eq!(column_margins(330, 24_355).map(Margin::check), [Ok; 2]);
    assert_eq!(
        column_margins(331, 24_355).map(Margin::check),
        [BracketFailed, Ok]
    );
    assert_eq!(
        column_margins(330, 24_354).map(Margin::check),
        [Ok, BracketFailed]
    );
}

// At amplitude n / 10^9, compare the two Duhamel terms and the two
// weighted Lipschitz rows with their remaining allowances. The fixed
// contributions are 206 * 0.4 in the first equation and 206 / 250 in
// the first row. The adjoint norm bound is 62 / 5.
fn branch_margins(n: u32) -> [Margin; 4] {
    let n = u128::from(n);
    let grid = 10_u128.pow(9);
    [
        Margin {
            num: n * 50 * 250_u128.pow(2),
            den: grid,
            units: 88,
            scale: 5,
        },
        Margin {
            num: n * 100 * 250 * 62,
            den: 5 * grid,
            units: 2,
            scale: 5,
        },
        Margin {
            num: n * 50 * 500,
            den: grid,
            units: 9,
            scale: 250,
        },
        Margin {
            num: n * 100 * (250 + 250 * 62 / 5),
            den: grid,
            units: 43,
            scale: 50,
        },
    ]
}

#[test]
fn real_branch_passes_at_1290_nanounits_and_loses_only_the_backward_bound_at_1291() {
    use HomStatus::{BracketFailed, Ok};
    assert_eq!(branch_margins(1290).map(Margin::check), [Ok; 4]);
    assert_eq!(
        branch_margins(1291).map(Margin::check),
        [Ok, BracketFailed, Ok, Ok]
    );
}

#[test]
fn one_percent_exceeds_all_four_real_branch_allowances() {
    assert_eq!(
        branch_margins(10_000_000).map(Margin::check),
        [HomStatus::BracketFailed; 4]
    );
}

fn stationary(poly: &Polynomial) -> [Margin; 3] {
    let coefficient = Margin {
        num: 3,
        den: 10,
        units: u128::try_from(-i128::from(peak_box(poly).hi)).expect("negative numerator"),
        scale: 236 * 10_u128.pow(8),
    };
    let remainder = |tick: u128| Margin {
        num: 54 * 10_u128.pow(35) * tick.pow(2),
        den: 10_u128.pow(38),
        units: coefficient.num,
        scale: coefficient.den,
    };
    [coefficient, remainder(2), remainder(3)]
}

fn jet_margins(coefficient: Margin) -> [Margin; 3] {
    let absorption = |tick: u128| Margin {
        num: 16 * 12 * 404_u128.pow(2) * tick,
        den: 10_u128.pow(8),
        units: 4,
        scale: 5,
    };
    let jet = Margin {
        num: 26 * 10_u128.pow(11) * 2_u128.pow(2),
        den: 10_u128.pow(16),
        units: coefficient.num,
        scale: coefficient.den,
    };
    [absorption(2), absorption(3), jet]
}

fn residual_margins(coefficient: Margin) -> [Margin; 5] {
    let peak_loss = Margin {
        num: 30_954,
        den: 100_000,
        units: coefficient.units,
        scale: 23_592_606_130,
    };
    let cost = |allowance: u128, tick: u128| Margin {
        num: allowance * tick.pow(2),
        den: 10_u128.pow(8),
        units: peak_loss.num,
        scale: peak_loss.den,
    };
    [
        peak_loss,
        cost(241_200, 11),
        cost(241_200, 12),
        cost(109_040, 16),
        cost(109_040, 17),
    ]
}

#[test]
fn sixth_order_allowance_resolves_two_ticks_but_not_three() {
    let [coefficient, two, three] = stationary(&quartic_numerator());
    assert_eq!(coefficient.units, 7_302_860_031);
    assert_eq!(coefficient.check(), HomStatus::Ok);
    assert_eq!(two.check(), HomStatus::Ok);
    assert_eq!(three.check(), HomStatus::BracketFailed);
    assert_eq!(
        Margin {
            num: 3,
            den: 10,
            ..two
        }
        .check(),
        HomStatus::BracketFailed
    );
}

#[test]
fn trial_absorption_limits_the_radius_before_the_remainder_does() {
    let [coefficient, ..] = stationary(&quartic_numerator());
    let [two, three, jet] = jet_margins(coefficient);
    assert_eq!(two.check(), HomStatus::Ok);
    assert_eq!(three.check(), HomStatus::BracketFailed);
    assert_eq!(jet.check(), HomStatus::Ok);
    assert_eq!(
        Margin {
            num: jet.num / 4 * 9,
            ..jet
        }
        .check(),
        HomStatus::Ok
    );
}

#[test]
fn normalized_residual_budget_includes_eleven_ticks() {
    let [coarse, ..] = stationary(&quartic_numerator());
    let [loss, eleven, twelve, ..] = residual_margins(coarse);
    assert_eq!(loss.check(), HomStatus::Ok);
    assert_eq!(eleven.check(), HomStatus::Ok);
    assert_eq!(twelve.check(), HomStatus::BracketFailed);
    // Rounding the peak height up to 2.36 loses the claimed loss floor.
    assert_eq!(
        Margin {
            scale: coarse.scale,
            ..loss
        }
        .check(),
        HomStatus::BracketFailed
    );
}

#[test]
fn solenoidal_budget_resolves_sixteen_ticks_but_not_seventeen() {
    let [coarse, ..] = stationary(&quartic_numerator());
    let [loss, .., sixteen, seventeen] = residual_margins(coarse);
    assert_eq!(loss.check(), HomStatus::Ok);
    assert_eq!(sixteen.check(), HomStatus::Ok);
    assert_eq!(seventeen.check(), HomStatus::BracketFailed);
}

fn threshold_margins(loss: PeakBox, mismatch: PeakBox, gain: PeakBox) -> [Margin; 2] {
    // The threshold is (-N) B / ((-N) B + M²). Both scales cancel.
    assert!(loss.hi < 0 && mismatch.lo > 0 && gain.lo > 0);
    let magnitude = |x: i64| u128::from(x.unsigned_abs());
    let lo = magnitude(loss.hi) * magnitude(gain.lo);
    let hi = magnitude(loss.lo) * magnitude(gain.hi);
    [
        Margin {
            num: 272_338,
            den: 1_000_000,
            units: lo,
            scale: lo + magnitude(mismatch.hi).pow(2),
        },
        Margin {
            num: hi,
            den: hi + magnitude(mismatch.lo).pow(2),
            units: 272_342,
            scale: 1_000_000,
        },
    ]
}

#[test]
fn outward_rounding_is_needed_on_both_sides_of_the_sign_change() {
    let [lower, upper] = threshold_margins(
        peak_box(&quartic_numerator()),
        peak_box(&crossover::mismatch()),
        peak_box(&crossover::second_gain()),
    );
    assert_eq!(lower.check(), HomStatus::Ok);
    assert_eq!(upper.check(), HomStatus::Ok);
    assert_eq!(
        Margin {
            num: lower.num + 1,
            ..lower
        }
        .check(),
        HomStatus::BracketFailed
    );
    assert_eq!(
        Margin {
            units: upper.units - 1,
            ..upper
        }
        .check(),
        HomStatus::BracketFailed
    );
}

// Work is in thousandths and the missed gradient in millionths.
// Include the passive reoptimization fee before comparing to half the price.
fn tail_margins(work: u64, gradient: u64) -> [Margin; 2] {
    [
        Margin {
            num: u128::from(work) * 768 + 2_000_000,
            den: 1000 * 768 * 625,
            units: 96,
            scale: 1000,
        },
        Margin {
            num: u128::from(gradient).pow(2),
            den: 1_000_000_000_000,
            units: 4 * 96 * 5,
            scale: 1_000_000,
        },
    ]
}

#[test]
fn launch_tail_margins_are_sharp_to_one_tick() {
    for row in tail_margins(57_395, 43_817) {
        assert_eq!(row.check(), HomStatus::Ok);
    }
    for row in tail_margins(57_396, 43_818) {
        assert_eq!(row.check(), HomStatus::BracketFailed);
    }
}

// The weights are calibrated by the squared linear gains. Each operand
// uses the endpoint least favorable to the requested strict inequality.
fn transverse_margins(second: PeakBox, mixed: PeakBox, gain: PeakBox) -> [Margin; 4] {
    assert!(second.hi < 0 && mixed.lo > 0 && gain.lo > 0);
    let mag = |x: i64| u128::from(x.unsigned_abs());
    let grid = 10_u128.pow(10);
    let compare = |num, den, units, scale| Margin {
        num,
        den,
        units,
        scale,
    };
    [
        compare(
            11_401,
            1_000_000,
            mag(second.hi) * grid,
            mag(gain.hi).pow(2),
        ),
        compare(
            mag(second.lo) * grid,
            mag(gain.lo).pow(2),
            11_406,
            1_000_000,
        ),
        compare(
            136_022,
            100_000,
            mag(mixed.lo) * grid,
            23_592_606_130 * mag(gain.hi),
        ),
        compare(
            mag(mixed.hi) * grid,
            23_592_606_129 * mag(gain.lo),
            136_024,
            100_000,
        ),
    ]
}

#[test]
fn both_transverse_coefficients_have_strict_enclosures() {
    let (second, mixed) = crossover::transverse_forms();
    let gain = crossover::second_gain();
    for row in transverse_margins(peak_box(&second), peak_box(&mixed), peak_box(&gain)) {
        assert_eq!(row.check(), HomStatus::Ok);
    }
}

proptest! {
    #[test]
    fn column_endpoints_match_signed_rational_allowances(b: u16, s: u16) {
        use super::{Q, ratio};
        let decay = Q::new(FINE.decay[1].into(), FINE.scale.into());
        let roll = ratio(b.into(), 1000);
        let spend = ratio(s.into(), 1000);
        let beta = ratio(24, 125);
        let accepts = |energy: Q, forced: Q| {
            &decay * &decay < ratio(4, 1) * &beta * (ratio(42, 25) + &beta * energy - forced)
        };
        let expected = [
            accepts(&roll * &roll, ratio(407, 100) * roll),
            accepts(spend, ratio(6, 1)),
        ];
        prop_assert_eq!(column_margins(b, s).map(|row| row.check() == HomStatus::Ok), expected);
    }

    #[test]
    fn branch_rows_match_unreduced_rational_bounds(
        n in prop_oneof![0_u32..=6000, any::<u32>()],
    ) {
        use super::ratio;
        let amplitude = super::Q::new(n.into(), 1_000_000_000.into());
        let adjoint_radius = ratio(4, 10);
        let adjoint = ratio(12, 1) + &adjoint_radius;
        let q = ratio(86, 100);
        let expected = [
            ratio(206, 1) * &adjoint_radius + &amplitude * ratio(50 * 250 * 250, 1) < ratio(100, 1),
            &amplitude * ratio(100 * 250, 1) * &adjoint < adjoint_radius,
            ratio(206, 250) + &amplitude * ratio(50 * 500, 1) < q,
            amplitude * ratio(100, 1) * (ratio(250, 1) + ratio(250, 1) * adjoint) < q,
        ];
        prop_assert_eq!(branch_margins(n).map(|row| row.check() == HomStatus::Ok), expected);
    }

    #[test]
    fn signed_slope_box_contains_interior_derivative(
        i in 0_u32..=12, j in 0_u32..=4, n in -1000..=1000, d in 1..=1000,
        x in 522_936_638_000_i64..=522_936_639_000,
        t in 648_294_972_000_i64..=648_294_973_000,
    ) {
        let c = super::ratio(n, d);
        let poly = Polynomial::from([((i, j), c.clone())]);
        let bounds = COARSE.enclose(&poly, Reading::NegativeSlope);
        let coordinate = |z: i64| super::Q::new(z.into(), 10_i64.pow(12).into());
        let t = coordinate(t);
        // -d/dt [c exp(-it) t^j] = c exp(-it) t^j (i - j/t).
        let value = c * coordinate(x).pow(i as i32) * t.pow(j as i32);
        let slope = value * (&t * BigInt::from(i) - BigInt::from(j)) / t
            * BigInt::from(10_u64.pow(10));
        prop_assert!(super::Q::from_integer(bounds.lo.into()) <= slope);
        prop_assert!(slope <= super::Q::from_integer(bounds.hi.into()));
    }

    #[test]
    fn two_limb_margins_match_unbounded_products(
        num: u128, den in 1..=u128::MAX, units: u128, scale in 1..=u128::MAX,
    ) {
        let m = Margin { num, den, units, scale };
        prop_assert_eq!(m.check() == HomStatus::Ok,
            BigUint::from(num) * scale < BigUint::from(units) * den);
    }
}

#[test]
#[ignore = "run under lake env after building the shear_quartic exporter imports"]
fn lean_uses_the_reconstructed_terms_and_gate_operands() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let export = Command::new("lean")
        .current_dir(root.join("../../proofs"))
        .arg("--run")
        .arg(root.join("tests/fixtures/shear_quartic.lean"))
        .output()
        .expect("run Lean polynomial exporter");
    assert!(
        export.status.success(),
        "Lean exporter exited with {}\n{}{}",
        export.status,
        String::from_utf8_lossy(&export.stdout),
        String::from_utf8_lossy(&export.stderr)
    );
    let text = std::str::from_utf8(&export.stdout).expect("decimal operands");
    let mut lines = text.lines();
    let poly = quartic_numerator();
    let mismatch = crossover::mismatch();
    let gain = crossover::second_gain();
    let (second, mixed) = crossover::transverse_forms();
    for terms in [&poly, &mismatch, &gain, &second, &mixed] {
        for sign in [Sign::Plus, Sign::Minus] {
            for (&(i, j), c) in terms.iter().filter(|(_, c)| c.numer().sign() == sign) {
                let row = format!("{i} {j} {} {}", c.numer(), c.denom());
                assert_eq!(lines.next(), Some(row.as_str()));
            }
        }
    }
    let threshold = threshold_margins(peak_box(&poly), peak_box(&mismatch), peak_box(&gain));
    let rows = stationary(&poly);
    let [coefficient, ..] = rows;
    for Margin {
        num,
        den,
        units,
        scale,
    } in rows
        .into_iter()
        .chain(jet_margins(coefficient))
        .chain(residual_margins(coefficient))
        .chain(threshold)
        .chain(slope_margins(FINE.enclose(&poly, Reading::NegativeSlope)))
        .chain(transverse_margins(
            peak_box(&second),
            peak_box(&mixed),
            peak_box(&gain),
        ))
        .chain(column_margins(330, 24_355))
        .chain(galerkin::margins())
        .chain(galerkin::modulus::margins())
        .chain(tail_margins(57_395, 43_817))
        .chain(launch_work::margins())
        .chain(galerkin::neighborhood::margins())
        .chain(
            [1290, 1291, 10_000_000]
                .into_iter()
                .flat_map(branch_margins),
        )
    {
        let row = format!("{num} {den} {units} {scale}");
        assert_eq!(lines.next(), Some(row.as_str()));
    }
    branch::compare_export(&mut lines);
    panel::compare_export(&mut lines);
    branch::ellipse::compare_export(&mut lines);
    ensemble::compare_export(&mut lines);
    reachable::compare_export(&mut lines);
    assert_eq!(lines.next(), None);
}

// Coefficients i^(j-k) times the perpendicular wavevector on a rectangular
// packet and their conjugates. Only differences of carriers can feed (1,z).
// Return N² times the quadratic velocity reading per unit launch energy.
fn packet_return(
    origin: super::Wave,
    width: i32,
    height: i32,
    cutoff: i32,
) -> [(super::Q, super::Q); 2] {
    use super::{Q, Wave, dot, ratio};
    use navier_arith::hom_poly::jet::plane_symbol;

    // Bound both components before taking i32 dot products and heat rates.
    assert!(origin.0 > 1 && origin.1 >= 0 && (3..=16_384).contains(&cutoff));
    assert!((1..=16_384 - origin.0).contains(&width));
    assert!((1..=16_384 - origin.1).contains(&height));
    let waves = (0..width).flat_map(|j| (0..height).map(move |k| (j, k)));
    let mass: i64 = waves
        .clone()
        .map(|(j, k)| {
            let rate = origin.plus(Wave(j, k)).rate();
            assert!(rate > cutoff.pow(2));
            i64::from(rate)
        })
        .sum();
    let scale = Q::new(cutoff.pow(2).into(), mass.into());
    let [lo, hi] = FINE.decay.map(|x| Q::new(x.into(), FINE.scale.into()));
    // H(2,R) = (q² - q^R)/(R-2), R > 2N², q = exp(-T).
    let transient = &hi * &hi / ratio(2 * cutoff.pow(2) - 2, 1);

    [0_i16, 2].map(|z| {
        let receiver = plane_symbol(1, z);
        // The relative phases are i and -i in the two channels.
        let phase = 1 - i64::from(z);
        let dz = i32::from(z);
        let mut lower = 0_i128;
        let mut upper = 0_i128;
        // Round each positive weight outwards to avoid accumulating the
        // product of thousands of unrelated heat denominators.
        const GRID: i128 = 1_000_000_000_000;
        for (j, k) in waves.clone().filter(|&(j, k)| j >= 1 && k >= dz) {
            let p = origin.plus(Wave(j, k));
            let prev = origin.plus(Wave(j - 1, k - dz));
            let a = p.transverse();
            let b = prev.transverse();
            let convection = |axis: usize| {
                i64::from(dot(a, prev.vector())) * i64::from(b[axis])
                    - i64::from(dot(b, p.vector())) * i64::from(a[axis])
            };
            let vertical = phase * (receiver.yz * convection(1) + receiver.zz * convection(2));
            let rate = i64::from(p.rate()) + i64::from(prev.rate());
            assert!(vertical > 0);
            let numerator = 6 * i128::from(vertical) * GRID;
            let denominator = i128::from(receiver.rate * (rate - receiver.rate));
            lower += numerator / denominator;
            upper += (numerator + denominator - 1) / denominator;
        }
        let (min_heat, max_heat) = if z == 0 {
            (&lo - &hi * &hi, &hi - &lo * &lo)
        } else {
            (
                (&lo * &lo - hi.pow(5)) / ratio(3, 1),
                (&hi * &hi - lo.pow(5)) / ratio(3, 1),
            )
        };
        let weight = |n: i128| Q::new(n.into(), GRID.into()) * &scale;
        assert!(min_heat > transient);
        (
            weight(lower) * (min_heat - &transient),
            weight(upper) * max_heat,
        )
    })
}

#[test]
fn launch_tail_packet_beats_the_pair_at_equal_energy() {
    use super::{Wave, ratio};
    let packet = |length| packet_return(Wave(985, 985), length, 1, 1392);
    let [pair, _] = packet(2);
    let [many, _] = packet(32);
    assert!(pair.0 > ratio(37, 100) && pair.1 < ratio(38, 100));
    assert!(many.0 > ratio(71, 100) && many.1 < ratio(72, 100));
}

#[test]
fn coherent_packet_exceeds_the_single_channel_ceiling() {
    use super::{Wave, ratio};
    let cutoff = 12_806;
    let [first, second] = packet_return(Wave(10_000, 8000), 96, 96, cutoff);
    // q - q² ≤ 1/4 for the (1,0) detector heat kernel.
    let n2 = cutoff.pow(2);
    let single_channel = ratio(6 * n2, 4 * (2 * n2 - 1));
    assert!(single_channel < ratio(886, 1000));
    assert!(first.0 > ratio(715, 1000) && first.1 < ratio(716, 1000));
    assert!(second.0 > ratio(170, 1000) && second.1 < ratio(171, 1000));
    assert!(first.0 + second.0 > ratio(886, 1000));
    assert!(first.1 + second.1 < ratio(887, 1000));
}

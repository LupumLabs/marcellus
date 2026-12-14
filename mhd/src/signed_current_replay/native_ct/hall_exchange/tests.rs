use std::num::{NonZeroU8, NonZeroU16};

use super::super::helicity::{self, Duration, Grid, GuideHistory, MidpointReceipt};
use super::{Checkpoint, CheckpointError, native_ode_record_fits};

fn scale(value: u16) -> NonZeroU16 {
    NonZeroU16::new(value).unwrap()
}

#[test]
fn six_layer_endpoint_exchange_keeps_both_signs_and_time_rules() {
    for (u, sign) in [([1, 0, 0], 1), ([0, 0, 1], -1)] {
        for (x, y) in [(u, [0; 3]), ([0; 3], u)] {
            let checkpoint = Checkpoint::new(scale(1), x, y).unwrap();
            let ode = checkpoint.replay_native_ode();
            let midpoint = checkpoint.replay_accepted_midpoint();
            assert_eq!(ode.checkpoint().mantissas(), [x, y]);
            assert_eq!(midpoint.checkpoint(), checkpoint);
            assert_eq!(ode.exchange_denominator(), 2_000_000);
            assert_eq!(
                ode.exchange_numerators(),
                if sign > 0 {
                    [479_425, 479_426]
                } else {
                    [-479_426, -479_425]
                }
            );
            assert_eq!(midpoint.exchange_denominator(), 12_994);
            assert_eq!(midpoint.exchange_numerator(), sign * 2528);
        }
    }
}

#[test]
fn opposite_skew_moments_with_the_same_initial_rate_change_the_endpoint() {
    for (v, expected_interval, expected_midpoint) in [
        (4, [-6_294_014, -6_293_983], -29_984),
        (-4, [-417_974, -417_943], -5_408),
    ] {
        let checkpoint = Checkpoint::new(scale(5), [3, 0, 0], [0, 0, v]).unwrap();
        let ode = checkpoint.replay_native_ode();
        let midpoint = checkpoint.replay_accepted_midpoint();
        assert_eq!(ode.exchange_denominator(), 50_000_000);
        assert_eq!(ode.exchange_numerators(), expected_interval);
        assert_eq!(midpoint.exchange_denominator(), 324_850);
        assert_eq!(midpoint.exchange_numerator(), expected_midpoint);
    }
}

#[test]
fn full_record_decision_is_sharp_at_the_closed_tolerance_tick() {
    assert!(!native_ode_record_fits(0, 420_000));
    assert!(native_ode_record_fits(0, 430_000));
    for bias in [-25_000, 0, 25_000, i32::MIN, i32::MAX] {
        let tolerance = bias.unsigned_abs() + 428_517;
        assert!(!native_ode_record_fits(bias, tolerance - 1));
        assert!(native_ode_record_fits(bias, tolerance));
    }
    assert!(!native_ode_record_fits(i32::MIN, 0));
    assert!(native_ode_record_fits(i32::MIN, u32::MAX));
}

#[test]
fn mass_admission_and_decoding_use_the_full_coordinate_word_range() {
    assert_eq!(
        Checkpoint::new(scale(u16::MAX), [i16::MIN; 3], [i16::MIN; 3]),
        Err(CheckpointError {
            squared_length: 6_442_450_944,
            required_squared_length: 4_294_836_225,
        })
    );
    let m = i16::MAX;
    let checkpoint = Checkpoint::new(scale(65_534), [m, 0, m], [m, 0, -m]).unwrap();
    let ode = checkpoint.replay_native_ode();
    let midpoint = checkpoint.replay_accepted_midpoint();
    let squared_scale = i128::from(65_534).pow(2);
    assert_eq!(ode.exchange_denominator(), 8_589_410_312_000_000);
    assert_eq!(
        ode.exchange_numerators(),
        [122_417 * squared_scale, 122_418 * squared_scale]
    );
    assert_eq!(midpoint.exchange_numerator(), 512 * squared_scale);
}

#[test]
fn vanishing_signed_moments_give_a_zero_width_zero_enclosure() {
    let checkpoint = Checkpoint::new(scale(2), [1, 0, 1], [1, 0, 1]).unwrap();
    assert_eq!(checkpoint.replay_native_ode().exchange_numerators(), [0; 2]);
    assert_eq!(
        checkpoint.replay_accepted_midpoint().exchange_numerator(),
        0
    );
}

#[test]
fn unit_midpoint_matches_a_native_faraday_and_helicity_receipt() {
    const D: i16 = 6497;
    let before_flux = [
        [D, 0, D],
        [-D, 0, D],
        [0, 0, D],
        [0, 0, D],
        [0, 0, D],
        [0, 0, D],
    ];
    let after_flux = [
        [5429, 2848, D],
        [-4405, -3632, D],
        [534, -1424, D],
        [-1558, 2208, D],
        [534, -1424, D],
        [-534, 1424, D],
    ];
    let before_potential = [[0; 3], [0, -D, 0], [0; 3], [0; 3], [0; 3], [0; 3]];
    let after_potential = [
        [0, 0, 0],
        [2848, -5429, 0],
        [-784, -1024, 0],
        [-2208, -1558, 0],
        [0, 0, 0],
        [-1424, -534, 0],
    ];
    let emf = [
        [1_703_149_568, -1_303_973_888, 9_367_322_624],
        [-36_191_928_320, -15_514_628_096, -8_409_300_992],
        [12_134_940_672, 12_321_222_656, 16_818_601_984],
        [31_082_479_616, 19_426_549_760, 0],
        [1_703_149_568, -1_303_973_888, 106_446_848],
        [20_650_688_512, 5_801_353_216, -9_473_769_472],
    ];
    // Scale B and its guide by D to store integral fluxes, and use time 1/D
    // because the Hall EMF is quadratic in B. Helicity then scales by D².
    let grid = Grid::new([1, 1, 6], [NonZeroU8::MIN; 3], 6).unwrap();
    let ledger = helicity::verify_midpoint(
        grid,
        [0, 0, D],
        &[1, 1, 2, 2, 1, 1],
        Duration::new(NonZeroU16::MIN, scale(D as u16)),
        MidpointReceipt {
            before: helicity::Checkpoint {
                flux: &before_flux,
                potential: &before_potential,
                history: GuideHistory::from_sixteenths(0),
            },
            after: helicity::Checkpoint {
                flux: &after_flux,
                potential: &after_potential,
                history: GuideHistory::from_sixteenths(-65_697_664),
            },
            emf_numerators: &emf,
        },
    )
    .unwrap();
    let phase = Checkpoint::new(scale(1), [1, 0, 0], [0; 3])
        .unwrap()
        .replay_accepted_midpoint();
    assert_eq!(ledger.before.helicity_eighths, 0);
    assert_eq!(ledger.after.helicity_eighths, ledger.guide_exchange_eighths);
    assert_eq!(
        i128::from(phase.exchange_denominator()) * ledger.guide_exchange_eighths,
        8 * i128::from(D).pow(2) * phase.exchange_numerator()
    );
}

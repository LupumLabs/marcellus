use crate::cartesian::{
    HangingFaceFluxEnclosure, HangingFaceFluxSign, HangingFacePressureAverages,
    HangingFacePressureInterval, enclose_hanging_face_flux,
};
use std::num::NonZeroU64;

fn readout(words: [(i64, i64); 5], denominator: u64) -> HangingFaceFluxEnclosure {
    let [coarse, fine_lower, fine_upper, far_lower, far_upper] =
        words.map(|(lo, hi)| HangingFacePressureInterval::new(lo, hi).unwrap());
    enclose_hanging_face_flux(
        HangingFacePressureAverages {
            coarse,
            fine_lower,
            fine_upper,
            far_lower,
            far_upper,
        },
        NonZeroU64::new(denominator).unwrap(),
    )
}

fn exact_readout(words: [i64; 5], denominator: u64) -> HangingFaceFluxEnclosure {
    readout(words.map(|word| (word, word)), denominator)
}

#[test]
fn rejects_reversed_pressure_intervals() {
    assert_eq!(HangingFacePressureInterval::new(1, 0), None);
    assert_eq!(
        HangingFacePressureInterval::new(i64::MIN, i64::MAX)
            .unwrap()
            .endpoints(),
        (i64::MIN, i64::MAX)
    );
    assert_eq!(
        HangingFacePressureInterval::exact(i64::MIN).endpoints(),
        (i64::MIN, i64::MIN)
    );
}

#[test]
fn a_common_pressure_gauge_cancels_even_near_both_word_limits() {
    for word in [i64::MIN, -1, 0, 1, i64::MAX] {
        let flux = exact_readout([word; 5], 1);
        assert_eq!(flux.lower().numerators(), (0, 0));
        assert_eq!(flux.upper().numerators(), (0, 0));
        assert_eq!(flux.lower().sign(), HangingFaceFluxSign::ExactZero);
        assert_eq!(flux.upper().sign(), HangingFaceFluxSign::ExactZero);
    }

    let words = [(-9, 2), (1, 8), (-3, 5), (-4, -2), (0, 11)];
    let original = readout(words, 7);
    for offset in [i64::MIN + 16, i64::MAX - 16] {
        assert_eq!(
            readout(words.map(|(lo, hi)| (lo + offset, hi + offset)), 7),
            original,
        );
    }
}

#[test]
fn accepts_extreme_endpoints_and_a_maximal_positive_denominator() {
    let flux = readout([(i64::MIN, i64::MAX); 5], u64::MAX);
    // Each row has total positive weight 10 and total negative weight -10.
    let magnitude = 10 * i128::from(u64::MAX);
    assert_eq!(flux.lower().numerators(), (-magnitude, magnitude));
    assert_eq!(flux.upper().numerators(), (-magnitude, magnitude));
    assert_eq!(flux.denominator(), 8 * u128::from(u64::MAX));
    assert_eq!(flux.lower().denominator(), flux.denominator());
    assert_eq!(flux.upper().denominator(), flux.denominator());
    assert_eq!(flux.lower().sign(), HangingFaceFluxSign::Unresolved);
    assert_eq!(flux.upper().sign(), HangingFaceFluxSign::Unresolved);
}

#[test]
fn a_subface_interval_keeps_its_pressure_scale_when_taken_on_its_own() {
    let unit = exact_readout([4, 0, 0, 0, 0], 1);
    let half = exact_readout([4, 0, 0, 0, 0], 2);
    for (first, second) in [(unit.lower(), half.lower()), (unit.upper(), half.upper())] {
        assert_eq!(first.numerators(), (16, 16));
        assert_eq!(first.numerators(), second.numerators());
        assert_eq!(first.denominator(), 8);
        assert_eq!(second.denominator(), 16);
        assert_ne!(first, second);
    }
}

#[test]
fn both_bounds_are_the_extrema_over_all_32_input_corners() {
    let words = [(-9, 2), (1, 8), (-3, 5), (-4, -2), (0, 11)];
    let flux = readout(words, 17);
    let weights = [[4, 3, -5, -5, 3], [4, -5, 3, 3, -5]];
    for (row, interval) in weights.into_iter().zip([flux.lower(), flux.upper()]) {
        let mut lo = i128::MAX;
        let mut hi = i128::MIN;
        for mask in 0..32 {
            let numerator = words
                .into_iter()
                .zip(row)
                .enumerate()
                .map(|(i, ((lower, upper), weight))| {
                    let corner = if mask & (1 << i) == 0 { lower } else { upper };
                    weight * i128::from(corner)
                })
                .sum();
            lo = lo.min(numerator);
            hi = hi.max(numerator);
        }
        assert_eq!(interval.numerators(), (lo, hi));
    }
    assert_eq!(flux.denominator(), 136);
}

#[test]
fn transverse_reflection_exchanges_the_two_subfaces() {
    let [c, fm, fp, gm, gp] = [(2, 4), (-2, 1), (7, 9), (-1, 2), (10, 15)];
    let flux = readout([c, fm, fp, gm, gp], 3);
    let reflected = readout([c, fp, fm, gp, gm], 3);
    assert_eq!(reflected.lower(), flux.upper());
    assert_eq!(reflected.upper(), flux.lower());
    assert_eq!(reflected.denominator(), flux.denominator());
}

#[test]
fn reversing_pressure_negates_and_reorders_the_flux_endpoints() {
    let words = [(1, 2), (0, 1), (3, 4), (4, 5), (0, 1)];
    let flux = readout(words, 1);
    let reversed = readout(words.map(|(lo, hi)| (-hi, -lo)), 1);
    for (before, after) in [flux.lower(), flux.upper()]
        .into_iter()
        .zip([reversed.lower(), reversed.upper()])
    {
        let (lo, hi) = before.numerators();
        assert_eq!(after.numerators(), (-hi, -lo));
    }
    assert_eq!(flux.lower().sign(), HangingFaceFluxSign::Negative);
    assert_eq!(flux.upper().sign(), HangingFaceFluxSign::Positive);
    assert_eq!(reversed.lower().sign(), HangingFaceFluxSign::Positive);
    assert_eq!(reversed.upper().sign(), HangingFaceFluxSign::Negative);
}

#[test]
fn nondegenerate_intervals_touching_zero_remain_unresolved() {
    for (words, sign) in [
        ((-3, -1), HangingFaceFluxSign::Negative),
        ((1, 3), HangingFaceFluxSign::Positive),
        ((0, 0), HangingFaceFluxSign::ExactZero),
        ((-3, 0), HangingFaceFluxSign::Unresolved),
        ((0, 3), HangingFaceFluxSign::Unresolved),
        ((-1, 1), HangingFaceFluxSign::Unresolved),
    ] {
        let flux = readout([words, (0, 0), (0, 0), (0, 0), (0, 0)], 1);
        assert_eq!(flux.lower().sign(), sign);
        assert_eq!(flux.upper().sign(), sign);
    }
}

const CELLS: [[i128; 4]; 5] = [
    [-2, 0, -1, 1],
    [0, 1, -1, 0],
    [0, 1, 0, 1],
    [1, 2, -1, 0],
    [1, 2, 0, 1],
];
const SCALE: u64 = 192;

/// Coefficient numerator, coefficient denominator, X power, Y power.
type Term = (i128, i128, u32, u32);

fn mean_power(lo: i128, hi: i128, power: u32) -> (i128, i128) {
    (
        hi.pow(power + 1) - lo.pow(power + 1),
        (hi - lo) * i128::from(power + 1),
    )
}

fn pressure_words(polynomial: &[Term]) -> [i64; 5] {
    CELLS.map(|[xlo, xhi, ylo, yhi]| {
        let mut average = 0;
        for &(cn, cd, xp, yp) in polynomial {
            let (xn, xd) = mean_power(xlo, xhi, xp);
            let (yn, yd) = mean_power(ylo, yhi, yp);
            let numerator = i128::from(SCALE) * cn * xn * yn;
            let denominator = cd * xd * yd;
            assert_eq!(numerator % denominator, 0);
            average += numerator / denominator;
        }
        i64::try_from(average).unwrap()
    })
}

fn normal_flux_words(polynomial: &[Term]) -> [i128; 2] {
    [(-1, 0), (0, 1)].map(|(lo, hi)| {
        let mut flux = 0;
        for &(cn, cd, xp, yp) in polynomial {
            if xp == 1 {
                let (yn, yd) = mean_power(lo, hi, yp);
                let numerator = -i128::from(SCALE) * cn * yn;
                let denominator = cd * yd;
                assert_eq!(numerator % denominator, 0);
                flux += numerator / denominator;
            }
        }
        flux
    })
}

#[test]
fn reproduces_normal_fluxes_of_all_degree_two_cell_average_monomials() {
    for xp in 0..=2 {
        for yp in 0..=2 - xp {
            let monomial = [(1, 1, xp, yp)];
            let flux = exact_readout(pressure_words(&monomial), SCALE);
            let ideal = normal_flux_words(&monomial);
            for (interval, expected) in [flux.lower(), flux.upper()].into_iter().zip(ideal) {
                let expected_numerator = expected * 8;
                assert_eq!(
                    interval.numerators(),
                    (expected_numerator, expected_numerator),
                    "X^{xp} Y^{yp}",
                );
            }
            assert_eq!(flux.denominator(), 8 * u128::from(SCALE));
        }
    }
}

#[test]
fn replacing_averages_with_centre_samples_changes_the_quadratic_readout() {
    let quadratic = [(1, 1, 2, 0)];
    let averages = exact_readout(pressure_words(&quadratic), SCALE);
    assert_eq!(averages.lower().numerators(), (0, 0));
    assert_eq!(averages.upper().numerators(), (0, 0));
    // X^2 at the centres, in units of 1/4.
    let samples = exact_readout([4, 1, 1, 9, 9], 4);
    assert_eq!(samples.lower().numerators(), (-4, -4));
    assert_eq!(samples.upper().numerators(), (-4, -4));
    assert_eq!(samples.denominator(), 32);
}

#[test]
fn harmonic_cubics_can_hide_normal_flux_at_zero_cell_averages() {
    let common = [
        (1, 1, 3, 0),
        (-3, 1, 1, 2),
        (3, 4, 0, 0),
        (-1, 1, 1, 0),
        (-3, 4, 2, 0),
        (3, 4, 0, 2),
    ];
    let difference = [(3, 1, 2, 1), (-1, 1, 0, 3), (5, 2, 0, 1), (-6, 1, 1, 1)];
    for (polynomial, actual) in [
        (common.as_slice(), [2, 2]),
        (difference.as_slice(), [-3, 3]),
    ] {
        let words = pressure_words(polynomial);
        assert_eq!(words, [0; 5]);
        let flux = exact_readout(words, SCALE);
        assert_eq!(flux.lower().sign(), HangingFaceFluxSign::ExactZero);
        assert_eq!(flux.upper().sign(), HangingFaceFluxSign::ExactZero);
        assert_eq!(
            normal_flux_words(polynomial),
            actual.map(|value| value * i128::from(SCALE)),
        );
    }
}

#[test]
fn a_harmonic_cubic_can_reverse_both_physical_signs() {
    let cubic = [(1, 1, 3, 0), (-3, 1, 1, 2)];
    let flux = exact_readout(pressure_words(&cubic), SCALE);
    let reconstructed = -8 * i128::from(SCALE);
    assert_eq!(flux.lower().numerators(), (reconstructed, reconstructed));
    assert_eq!(flux.upper().numerators(), (reconstructed, reconstructed));
    assert_eq!(normal_flux_words(&cubic), [i128::from(SCALE); 2]);
}

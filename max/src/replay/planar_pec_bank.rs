//! Exact acceptance and refusal controls for the fixed PEC square bank.

use std::num::NonZeroU64;

use crate::replay::curl::RationalValue;
use crate::replay::whitney::{
    PlanarPecSquareBankError, PlanarPecSquareBankForm, PlanarPecSquareBankWitness,
    PlanarPecSquareField, PlanarPecSquareRead, VerifiedPlanarPecSquareBank,
};

const fn rational(numerator: i64, denominator: u64) -> RationalValue {
    RationalValue {
        numerator,
        denominator: NonZeroU64::new(denominator).unwrap(),
    }
}

const ZERO: RationalValue = rational(0, 1);
const ONE: RationalValue = rational(1, 1);
const TOLERANCE: RationalValue = rational(3, 5);
const EMPTY_FIELD: [RationalValue; 8] = [ZERO; 8];
const SAMPLE_ELECTRIC: [RationalValue; 8] = [
    rational(-5, 16),
    rational(1, 8),
    ZERO,
    ZERO,
    ZERO,
    ZERO,
    ZERO,
    ZERO,
];

fn witness() -> PlanarPecSquareBankWitness {
    // The PEC two-coordinate witness in the original chart order.
    let mut encoder = [[ZERO; 14]; 2];
    encoder[0][..7].copy_from_slice(&[
        rational(-69_876_531, 268_435_456),
        rational(27_397_079, 134_217_728),
        rational(-69_876_531, 268_435_456),
        rational(27_397_079, 134_217_728),
        rational(204_094_259, 268_435_456),
        rational(204_094_259, 268_435_456),
        rational(27_397_079, 67_108_864),
    ]);
    encoder[1][7..].copy_from_slice(&[
        rational(650_484_493, 1_073_741_824),
        rational(-180_895_255, 134_217_728),
        rational(-796_677_547, 1_073_741_824),
        rational(180_895_255, 134_217_728),
        rational(1_048_823_267, 536_870_912),
        ZERO,
        rational(650_484_493, 1_073_741_824),
    ]);
    PlanarPecSquareBankWitness {
        encoder,
        rate: rational(3, 1),
        reconstruction: [
            [rational(447_900_303, 268_435_456), ZERO],
            [ZERO, rational(-27_693_817, 67_108_864)],
            [ZERO, rational(27_693_817, 67_108_864)],
        ],
        covariance: [rational(1, 784), ZERO, rational(1, 784)],
        reconstruction_bound: rational(1, 2),
        defect_bound: rational(1, 16),
    }
}

fn sample() -> PlanarPecSquareField<'static> {
    PlanarPecSquareField {
        electric: &SAMPLE_ELECTRIC,
        magnetic: &EMPTY_FIELD,
    }
}

fn parts(read: PlanarPecSquareRead) -> [(i128, u128); 3] {
    [
        read.diagonal.parts(),
        read.lower_right_flux.parts(),
        read.upper_left_flux.parts(),
    ]
}

#[test]
fn interior_edges_pair_opposite_triangle_orientations() {
    use std::collections::BTreeMap;
    let mut uses = BTreeMap::new();
    for [a, b, c] in VerifiedPlanarPecSquareBank::TRIANGLES {
        for [i, j] in [[a, b], [b, c], [c, a]] {
            let (count, sign) = uses.entry([i.min(j), i.max(j)]).or_insert((0, 0));
            *count += 1;
            *sign += if i < j { 1 } else { -1 };
        }
    }
    for edge in VerifiedPlanarPecSquareBank::ELECTRIC_EDGES {
        assert_eq!(uses.remove(&edge), Some((2, 0)));
    }
    assert_eq!(uses.len(), 8);
    assert!(uses.values().all(|&(count, _)| count == 1));
}

#[test]
fn chronological_bank_reads_use_one_exact_original_capture() {
    let bank = VerifiedPlanarPecSquareBank::verify(&witness()).unwrap();
    let captured = bank.capture(sample(), ONE).unwrap();
    assert_eq!(parts(captured.coarse()), [(-7, 64), (0, 1), (0, 1)]);
    let durations = [
        rational(1, 7),
        rational(2, 7),
        rational(1, 14),
        rational(1, 2),
    ];
    let estimates = captured.replay(&durations, TOLERANCE).unwrap();
    // Exact rational Python replay from the archived encoder and full fine chart.
    let expected = [
        (
            (1, 7),
            (57, 112),
            (-5_852_673_529_200_422_991, 118_174_454_222_201_815_040),
            (-40_638_105_104_285_367, 7_385_903_388_887_613_440),
        ),
        (
            (3, 7),
            (59, 112),
            (-7_730_536_693_649_756_571, 428_382_396_555_481_579_520),
            (-10_850_374_062_844_192_989, 856_764_793_110_963_159_040),
        ),
        (
            (1, 2),
            (17, 32),
            (
                -1_152_976_685_252_483_329_227,
                169_853_620_234_248_446_279_680,
            ),
            (-148_384_378_101_521_190_951, 11_137_942_310_442_521_067_520),
        ),
        (
            (1, 1),
            (9, 16),
            (
                423_033_527_424_123_320_478_669,
                8_492_681_011_712_422_313_984_000,
            ),
            (
                -1_487_460_191_684_667_974_289,
                278_448_557_761_063_026_688_000,
            ),
        ),
    ];
    assert_eq!(estimates.len(), expected.len());
    for (prefix, (time, bound, diagonal, lower)) in estimates.iter().zip(expected) {
        assert_eq!(prefix.elapsed.parts(), time);
        assert_eq!(prefix.error_bound.parts(), bound);
        assert_eq!(parts(prefix.read), [diagonal, lower, (-lower.0, lower.1)]);
    }

    let extended = captured
        .replay(&[rational(1, 2), rational(3, 5)], TOLERANCE)
        .unwrap();
    assert_eq!(extended[1].elapsed.parts(), (11, 10));
    assert_eq!(extended[1].error_bound.parts(), (91, 160));
    assert_eq!(
        extended[1].read.diagonal.parts(),
        (131_043_551_159_155_994_991, 2_608_484_904_172_991_283_200)
    );
    assert!(captured.replay(&[], ZERO).unwrap().is_empty());
}

#[test]
fn magnetic_capture_bounds_joint_error_against_the_original_midpoint() {
    let bank = VerifiedPlanarPecSquareBank::verify(&witness()).unwrap();
    let positive = rational(1, 8);
    let negative = rational(-1, 8);
    let magnetic = [
        positive, negative, positive, positive, negative, negative, positive, negative,
    ];
    let captured = bank
        .capture(
            PlanarPecSquareField {
                electric: &EMPTY_FIELD,
                magnetic: &magnetic,
            },
            ONE,
        )
        .unwrap();
    assert_eq!(parts(captured.coarse()), [(0, 1), (1, 2), (-1, 2)]);
    let estimates = captured.replay(&[rational(1, 16)], TOLERANCE).unwrap();
    let [prefix] = estimates.as_slice() else {
        panic!("one completed step")
    };
    let bound = prefix.error_bound.parts();
    assert_eq!(bound, (129, 256));

    // Exact Fraction solve on the full 16-state reference, followed by its signed projection.
    let truth = [(-110_112, 300_361), (286_903, 600_722), (-286_903, 600_722)];
    // Dyadic error enclosures keep the norm-square comparison within i128.
    let scale = 16_i128;
    let error_ticks = [2_i128, 3, 3];
    for (((numerator, denominator), (exact, exact_denominator)), ticks) in
        parts(prefix.read).into_iter().zip(truth).zip(error_ticks)
    {
        let denominator = i128::try_from(denominator).unwrap();
        let difference = (numerator * exact_denominator - exact * denominator).abs();
        assert!(scale * difference <= ticks * denominator * exact_denominator);
    }
    let squared_ticks = error_ticks
        .into_iter()
        .map(|ticks| ticks.pow(2))
        .sum::<i128>();
    let bound_denominator = i128::try_from(bound.1).unwrap();
    assert!(squared_ticks * bound_denominator.pow(2) <= bound.0.pow(2) * scale.pow(2));
}

#[test]
fn positive_forms_require_commutation_and_joint_defect_and_output_slacks() {
    let mut bad = witness();
    // Doubling one variance preserves PSD and all three slack inequalities.
    bad.covariance[2] = rational(1, 392);
    assert_eq!(
        VerifiedPlanarPecSquareBank::verify(&bad).unwrap_err(),
        PlanarPecSquareBankError::NoncommutingCovariance
    );

    bad = witness();
    bad.covariance = [rational(-1, 784), ZERO, rational(-1, 784)];
    assert_eq!(
        VerifiedPlanarPecSquareBank::verify(&bad).unwrap_err(),
        PlanarPecSquareBankError::Form(PlanarPecSquareBankForm::Covariance)
    );

    bad = witness();
    // The omitted flux pair gives zero diagonal slacks and an eigenvalue -1/4.
    bad.reconstruction[1..].fill([ZERO; 2]);
    assert_eq!(
        VerifiedPlanarPecSquareBank::verify(&bad).unwrap_err(),
        PlanarPecSquareBankError::Form(PlanarPecSquareBankForm::Reconstruction)
    );

    bad = witness();
    // A 1/16 encoder change passes the reconstruction test and fails intertwining.
    bad.encoder[0][0] = rational(-53_099_315, 268_435_456);
    assert_eq!(
        VerifiedPlanarPecSquareBank::verify(&bad).unwrap_err(),
        PlanarPecSquareBankError::Form(PlanarPecSquareBankForm::Intertwining)
    );

    bad = witness();
    bad.defect_bound = ZERO;
    assert_eq!(
        VerifiedPlanarPecSquareBank::verify(&bad).unwrap_err(),
        PlanarPecSquareBankError::Form(PlanarPecSquareBankForm::ObservedDefect)
    );
}

#[test]
fn capture_uses_original_energy_and_signed_physical_constraints() {
    let bank = VerifiedPlanarPecSquareBank::verify(&witness()).unwrap();
    let bad_gauss = PlanarPecSquareField {
        electric: &[ZERO, rational(1, 8), ZERO, ZERO, ZERO, ZERO, ZERO, ZERO],
        magnetic: &EMPTY_FIELD,
    };
    assert_eq!(
        bank.capture(bad_gauss, ONE).unwrap_err(),
        PlanarPecSquareBankError::Gauss
    );

    let magnetic = [
        rational(-1, 4),
        rational(1, 4),
        ZERO,
        ZERO,
        ZERO,
        ZERO,
        ZERO,
        ZERO,
    ];
    let bad_flux = PlanarPecSquareField {
        electric: &EMPTY_FIELD,
        magnetic: &[ZERO, magnetic[1], ZERO, ZERO, ZERO, ZERO, ZERO, ZERO],
    };
    assert_eq!(
        bank.capture(bad_flux, ONE).unwrap_err(),
        PlanarPecSquareBankError::TotalFlux
    );

    let unit_energy = PlanarPecSquareField {
        electric: &EMPTY_FIELD,
        magnetic: &magnetic,
    };
    assert_eq!(
        bank.capture(unit_energy, rational(255, 256)).unwrap_err(),
        PlanarPecSquareBankError::EnergyBudget
    );
    assert_eq!(
        parts(bank.capture(unit_energy, ONE).unwrap().coarse()),
        [(0, 1), (-1, 4), (1, 4)]
    );
}

#[test]
fn capture_checks_every_column_of_the_signed_physical_projection() {
    let bank = VerifiedPlanarPecSquareBank::verify(&witness()).unwrap();
    // The electric chart pivot and projected diagonal on each unit direction.
    let electric_columns = [(-5, -7), (0, 2), (-5, -7), (0, 2), (5, 13), (5, 13), (2, 8)];
    let quarter = rational(1, 4);
    for (i, (pivot_twice, diagonal_eighths)) in electric_columns.into_iter().enumerate() {
        let mut electric = EMPTY_FIELD;
        electric[0] = rational(pivot_twice, 8);
        electric[i + 1] = quarter;
        let captured = bank
            .capture(
                PlanarPecSquareField {
                    electric: &electric,
                    magnetic: &EMPTY_FIELD,
                },
                ONE,
            )
            .unwrap();
        let [diagonal, lower, upper] = parts(captured.coarse());
        assert_eq!(
            32 * diagonal.0,
            diagonal_eighths * i128::try_from(diagonal.1).unwrap(),
            "electric chart column {i}"
        );
        assert_eq!([lower, upper], [(0, 1), (0, 1)]);
    }

    let lower_quarters = [-1, 0, 0, -1, -1, 0, -1];
    for (i, expected) in lower_quarters.into_iter().enumerate() {
        let mut magnetic = EMPTY_FIELD;
        magnetic[0] = rational(-1, 4);
        magnetic[i + 1] = quarter;
        let captured = bank
            .capture(
                PlanarPecSquareField {
                    electric: &EMPTY_FIELD,
                    magnetic: &magnetic,
                },
                ONE,
            )
            .unwrap();
        let [diagonal, lower, upper] = parts(captured.coarse());
        assert_eq!(diagonal, (0, 1));
        assert_eq!(
            4 * lower.0,
            expected * i128::try_from(lower.1).unwrap(),
            "magnetic chart column {i}"
        );
        assert_eq!(
            4 * upper.0,
            -expected * i128::try_from(upper.1).unwrap(),
            "magnetic chart column {i}"
        );
    }
}

#[test]
fn actual_elapsed_time_controls_replay_admission() {
    let bank = VerifiedPlanarPecSquareBank::verify(&witness()).unwrap();
    let captured = bank.capture(sample(), ONE).unwrap();
    let admissible = captured.replay(&[rational(8, 5)], TOLERANCE).unwrap();
    assert_eq!(admissible[0].error_bound.parts(), (3, 5));
    assert_eq!(
        captured
            .replay(&[rational(161, 100)], TOLERANCE)
            .unwrap_err(),
        PlanarPecSquareBankError::Tolerance
    );
    assert_eq!(
        captured.replay(&[rational(2, 1)], TOLERANCE).unwrap_err(),
        PlanarPecSquareBankError::Tolerance
    );
    assert_eq!(
        captured.replay(&[ONE], rational(1, 2)).unwrap_err(),
        PlanarPecSquareBankError::Tolerance
    );
    assert_eq!(
        captured.replay(&[ONE, ZERO], ONE).unwrap_err(),
        PlanarPecSquareBankError::NonPositiveDuration { step: 2 }
    );
    assert_eq!(
        captured.replay(&[ONE; 65], ONE).unwrap_err(),
        PlanarPecSquareBankError::WordLength { steps: 65 }
    );
}

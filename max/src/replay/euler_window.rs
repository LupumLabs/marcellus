//! Replay bounded window evidence against exact admitted Euler words.

use crate::replay::euler::euler_word::window::{
    DeadlineVerdict, Error, GroupedCertificate, MAX_GROUPED_NODES, MAX_TAYLOR_ORDER, Ratio,
    SpectralFrame, TwoRateCertificate, verify_grouped, verify_two_rate,
};
use crate::replay::euler::euler_word::{Admitted, Duration, State, StepHeader, Word, verify};

const fn q(numerator: u128, denominator: u128) -> Ratio {
    Ratio {
        numerator,
        denominator,
    }
}

const fn step(numerator: u32, denominator: u32, generator_denominator: u32) -> StepHeader {
    StepHeader {
        generator_denominator,
        duration: Duration {
            numerator,
            denominator,
        },
        next_denominator: 1,
    }
}

const UNIT_STEP: [StepHeader; 1] = [step(1, 1, 1)];
const UNIT_STEP_DEN_TWO: [StepHeader; 1] = [step(1, 1, 2)];

fn zero_word<'a>(
    initial: &'a [i64],
    steps: &'a [StepHeader],
    generators: &'a [i64],
    endpoints: &'a [i64],
) -> Admitted<'a> {
    verify(Word {
        initial: State {
            numerators: initial,
            denominator: 1,
        },
        steps,
        generators,
        endpoints,
    })
    .unwrap()
}

const TWO_RATES: SpectralFrame<'static> = SpectralFrame {
    spacing: q(1, 1),
    degrees: &[1, 2],
    vectors: &[1, 1, 1, -1],
};

const fn two_rate(taylor_order: u32) -> TwoRateCertificate {
    TwoRateCertificate {
        lower_degree: 1,
        upper_degree: 2,
        taylor_order,
    }
}

#[test]
fn deadline_refinement_binds_the_dense_generator_and_duration_of_the_indexed_step() {
    let steps = [step(1, 1, 2), step(2, 1, 2), step(1, 1, 1)];
    let admitted = zero_word(
        &[0; 2],
        &steps,
        &[3, -1, -1, 3, 3, -1, -1, 3, 1, 0, 0, 3],
        &[0; 6],
    );
    let deadline = q(6, 5);
    let coarse = verify_two_rate(admitted, 0, deadline, TWO_RATES, two_rate(2)).unwrap();
    assert_eq!(coarse.verdict(), DeadlineVerdict::UnresolvedSign);
    let resolved = verify_two_rate(admitted, 0, deadline, TWO_RATES, two_rate(3)).unwrap();
    assert_eq!(resolved.verdict(), DeadlineVerdict::Admitted);
    let window = resolved.window();
    assert_eq!(window.word().word(), admitted.word());
    assert_eq!(window.step_index(), 0);
    assert_eq!(window.deadline(), deadline);
    assert_eq!(window.spacing(), TWO_RATES.spacing);
    assert_eq!(resolved.certificate(), two_rate(3));

    let slower = verify_two_rate(admitted, 1, deadline, TWO_RATES, two_rate(3)).unwrap();
    assert_eq!(slower.verdict(), DeadlineVerdict::Excluded);
    assert_eq!(slower.window().step_index(), 1);
    assert_eq!(
        verify_two_rate(admitted, 2, deadline, TWO_RATES, two_rate(3)).unwrap_err(),
        Error::InvalidSpectrum
    );
}

#[test]
fn nonunit_spacing_scales_both_deadline_and_duration() {
    let admitted = zero_word(&[0; 2], &UNIT_STEP_DEN_TWO, &[3, -1, -1, 3], &[0; 2]);
    let frame = SpectralFrame {
        spacing: q(1, 2),
        degrees: &[2, 4],
        ..TWO_RATES
    };
    let certificate = TwoRateCertificate {
        lower_degree: 2,
        upper_degree: 4,
        taylor_order: 3,
    };
    for (deadline, verdict) in [
        (q(6, 5), DeadlineVerdict::Admitted),
        (q(1, 1), DeadlineVerdict::Excluded),
    ] {
        let result = verify_two_rate(admitted, 0, deadline, frame, certificate).unwrap();
        assert_eq!(result.verdict(), verdict);
        assert_eq!(result.window().spacing(), q(1, 2));
    }
}

#[test]
fn exclusion_requires_presence_and_accepts_a_null_mode() {
    let admitted = zero_word(&[0; 3], &UNIT_STEP, &[1, 0, 0, 0, 2, 0, 0, 0, 0], &[0; 3]);
    let frame = SpectralFrame {
        degrees: &[1, 2, 0],
        vectors: &[1, 0, 0, 0, 1, 0, 0, 0, 1],
        ..TWO_RATES
    };
    assert_eq!(
        verify_two_rate(admitted, 0, q(1, 1), frame, two_rate(2))
            .unwrap()
            .verdict(),
        DeadlineVerdict::Excluded
    );
    let unit = zero_word(&[0], &UNIT_STEP, &[1], &[0]);
    let cover = SpectralFrame {
        degrees: &[1],
        vectors: &[1],
        ..TWO_RATES
    };
    assert_eq!(
        verify_two_rate(unit, 0, q(1, 1), cover, two_rate(2))
            .unwrap()
            .verdict(),
        DeadlineVerdict::UnresolvedSpectrum
    );
    assert_eq!(
        verify_two_rate(unit, 0, q(6, 5), cover, two_rate(3))
            .unwrap()
            .verdict(),
        DeadlineVerdict::Admitted
    );
    let upper_only = zero_word(&[0], &UNIT_STEP, &[2], &[0]);
    let upper_cover = SpectralFrame {
        degrees: &[2],
        ..cover
    };
    assert_eq!(
        verify_two_rate(upper_only, 0, q(1, 1), upper_cover, two_rate(2))
            .unwrap()
            .verdict(),
        DeadlineVerdict::UnresolvedSpectrum
    );
}

#[test]
fn a_zero_lower_bound_admits_but_a_zero_upper_bound_cannot_exclude() {
    // At order two, A is enclosed by [3/2, 31/18] and B by [3/5, 31/49].
    // The two step durations make (1 + v) B meet the corresponding endpoints.
    let steps = [step(85, 124, 2), step(101, 108, 2)];
    let admitted = zero_word(&[0; 2], &steps, &[3, -1, -1, 3, 3, -1, -1, 3], &[0; 4]);
    assert_eq!(
        verify_two_rate(admitted, 0, q(1, 1), TWO_RATES, two_rate(2))
            .unwrap()
            .verdict(),
        DeadlineVerdict::Admitted
    );
    assert_eq!(
        verify_two_rate(admitted, 1, q(1, 1), TWO_RATES, two_rate(2))
            .unwrap()
            .verdict(),
        DeadlineVerdict::UnresolvedSign
    );
}

#[test]
fn compressed_large_degree_needs_no_large_power_or_exponential() {
    const DEGREE: u64 = (1 << 61) - 2;
    let generator = [1, 0, 0, DEGREE as i64];
    let admitted = zero_word(&[0; 2], &UNIT_STEP, &generator, &[0; 2]);
    let frame = SpectralFrame {
        degrees: &[1, DEGREE],
        vectors: &[1, 0, 0, 1],
        ..TWO_RATES
    };
    let certificate = TwoRateCertificate {
        upper_degree: DEGREE,
        ..two_rate(2)
    };
    assert_eq!(
        verify_two_rate(admitted, 0, q(1, 1), frame, certificate)
            .unwrap()
            .verdict(),
        DeadlineVerdict::Admitted
    );
}

#[test]
fn malformed_frame_and_signed_eigenvalue_cannot_supply_spectral_evidence() {
    let admitted = zero_word(&[0; 2], &UNIT_STEP_DEN_TWO, &[3, -1, -1, 3], &[0; 2]);
    for vectors in [&[1, 1, 0, 0], &[1, 1, 1, 1], &[1, 1, -1, -1]] {
        let invalid = SpectralFrame {
            vectors,
            ..TWO_RATES
        };
        assert_eq!(
            verify_two_rate(admitted, 0, q(1, 1), invalid, two_rate(2)).unwrap_err(),
            Error::InvalidSpectrum
        );
    }
    let negative = zero_word(&[0; 2], &UNIT_STEP, &[-1, 0, 0, 2], &[0; 2]);
    let forged_positive = SpectralFrame {
        vectors: &[1, 0, 0, 1],
        ..TWO_RATES
    };
    assert_eq!(
        verify_two_rate(negative, 0, q(1, 1), forged_positive, two_rate(2)).unwrap_err(),
        Error::InvalidSpectrum
    );
    let missing_storage = SpectralFrame {
        vectors: &[1, 1, 1],
        ..TWO_RATES
    };
    assert_eq!(
        verify_two_rate(admitted, 0, q(1, 1), missing_storage, two_rate(2)).unwrap_err(),
        Error::SpectralShape
    );
}

#[test]
fn individually_correct_eigenvectors_cannot_hide_an_omitted_rate() {
    let certificate = TwoRateCertificate {
        lower_degree: 2,
        upper_degree: 3,
        taylor_order: 3,
    };
    let restricted = zero_word(&[0; 2], &UNIT_STEP, &[2, 0, 0, 3], &[0; 2]);
    let restricted_frame = SpectralFrame {
        spacing: q(1, 1),
        degrees: &[2, 3],
        vectors: &[1, 0, 0, 1],
    };
    assert_eq!(
        verify_two_rate(restricted, 0, q(1, 1), restricted_frame, certificate)
            .unwrap()
            .verdict(),
        DeadlineVerdict::Admitted
    );

    // Both copies of e₂ and the one copy of e₃ satisfy their eigenvector equations.
    let duplicate_columns = SpectralFrame {
        degrees: &[2, 2, 3],
        vectors: &[0, 1, 0, 0, 1, 0, 0, 0, 1],
        ..THREE_RATES
    };
    assert_eq!(
        verify_two_rate(grouped_word(), 0, q(1, 1), duplicate_columns, certificate).unwrap_err(),
        Error::InvalidSpectrum
    );
    assert_eq!(
        verify_two_rate(grouped_word(), 0, q(1, 1), THREE_RATES, certificate).unwrap_err(),
        Error::UncoveredSpectrum
    );
}

#[test]
fn refusal_and_resource_exhaustion_are_distinct_from_exclusion() {
    let admitted = zero_word(&[0; 2], &UNIT_STEP_DEN_TWO, &[3, -1, -1, 3], &[0; 2]);
    assert_eq!(
        verify_two_rate(admitted, 1, q(1, 1), TWO_RATES, two_rate(2)).unwrap_err(),
        Error::StepOutOfBounds
    );
    assert_eq!(
        verify_two_rate(admitted, 0, q(1, 0), TWO_RATES, two_rate(2)).unwrap_err(),
        Error::InvalidTime
    );
    assert_eq!(
        verify_two_rate(
            admitted,
            0,
            q(1, 1),
            TWO_RATES,
            two_rate(MAX_TAYLOR_ORDER + 1),
        )
        .unwrap_err(),
        Error::ProfileLimit
    );
    assert_eq!(
        verify_two_rate(admitted, 0, q(u128::MAX, 1), TWO_RATES, two_rate(3)).unwrap_err(),
        Error::ArithmeticLimit
    );
}

const PILOT_NODES: [Ratio; 4] = [q(1, 16), q(3, 8), q(3, 4), q(1, 1)];
const fn w(numerator: u128) -> Ratio {
    q(numerator, 4_194_304)
}

const PILOT_WEIGHTS: [Ratio; 16] = [
    w(764_930),
    w(1_637_817),
    w(1_441_957),
    w(349_600),
    w(730_613),
    w(1_688_498),
    w(1_411_175),
    w(364_018),
    w(802_425),
    w(1_539_076),
    w(1_531_821),
    w(320_982),
    w(738_875),
    w(1_696_362),
    w(1_376_917),
    w(382_150),
];

const GROUPED: GroupedCertificate<'static> = GroupedCertificate {
    degrees: &[1, 2, 3],
    nodes: &PILOT_NODES,
    local_weights: &PILOT_WEIGHTS,
    corrected_weights: &[
        q(24_043_625_169_308, 96_077_423_375_505),
        q(240_168_690_642_407, 960_774_233_755_050),
        q(120_050_254_784_843, 480_387_116_877_525),
        q(240_068_781_849_877, 960_774_233_755_050),
    ],
    scale: q(1, 1024),
    tolerance: q(1, 393216),
    taylor_order: 4,
};

const THREE_RATES: SpectralFrame<'static> = SpectralFrame {
    spacing: q(1, 1),
    degrees: &[1, 2, 3],
    vectors: &[1, 0, 0, 0, 1, 0, 0, 0, 1],
};

fn grouped_word() -> Admitted<'static> {
    zero_word(&[0; 3], &UNIT_STEP, &[1, 0, 0, 0, 2, 0, 0, 0, 3], &[0; 3])
}

#[test]
fn grouped_replay_checks_the_exact_correction_on_the_borrowed_step() {
    let admitted = grouped_word();
    let result = verify_grouped(admitted, 0, q(4, 1), THREE_RATES, GROUPED).unwrap();
    assert_eq!(result.window().word().word(), admitted.word());
    assert_eq!(result.window().step_index(), 0);
    assert_eq!(result.window().deadline(), q(4, 1));
    assert_eq!(result.certificate(), GROUPED);

    let uniform = GroupedCertificate {
        corrected_weights: &[q(1, 4); 4],
        ..GROUPED
    };
    assert_eq!(
        verify_grouped(admitted, 0, q(4, 1), THREE_RATES, uniform).unwrap_err(),
        Error::InvalidCertificate
    );
    assert_eq!(
        verify_grouped(admitted, 0, q(2, 1), THREE_RATES, GROUPED).unwrap_err(),
        Error::InvalidCertificate
    );
}

#[test]
fn grouped_replay_checks_physical_time_with_nonunit_spacing() {
    let steps = [step(1, 2, 1)];
    let admitted = zero_word(&[0; 3], &steps, &[2, 0, 0, 0, 4, 0, 0, 0, 6], &[0; 3]);
    let frame = SpectralFrame {
        spacing: q(2, 1),
        ..THREE_RATES
    };
    let result = verify_grouped(admitted, 0, q(2, 1), frame, GROUPED).unwrap();
    assert_eq!(result.window().deadline(), q(2, 1));
    assert_eq!(result.window().spacing(), q(2, 1));
    assert_eq!(
        verify_grouped(admitted, 0, q(1, 1), frame, GROUPED).unwrap_err(),
        Error::InvalidCertificate
    );
}

const NULL_AND_UNIT_RATES: SpectralFrame<'static> = SpectralFrame {
    spacing: q(1, 1),
    degrees: &[0, 1],
    vectors: &[1, 0, 0, 1],
};

fn nonzero_null_state_word() -> Admitted<'static> {
    verify(Word {
        initial: State {
            numerators: &[1, 0],
            denominator: 1,
        },
        steps: &UNIT_STEP,
        generators: &[0, 0, 0, 1],
        endpoints: &[1, 0],
    })
    .unwrap()
}

const ONE_MOMENT_GROUPS: GroupedCertificate<'static> = GroupedCertificate {
    degrees: &[1],
    nodes: &[q(1, 4), q(3, 4)],
    local_weights: &[q(1, 1), q(0, 1), q(0, 1), q(1, 1)],
    corrected_weights: &[q(1, 2), q(1, 2)],
    scale: q(1, 4),
    tolerance: q(0, 1),
    taylor_order: 2,
};

#[test]
fn grouped_pilots_must_be_probabilities_even_when_their_moments_match() {
    // At node one the raw group sums are 1/4 and 3/4. Their average is
    // the required positive-rate moment 1/2, but the mixed mass is 1/2.
    let unnormalized_pilots = GroupedCertificate {
        nodes: &[q(1, 1)],
        local_weights: &[q(1, 4), q(3, 4)],
        ..ONE_MOMENT_GROUPS
    };
    assert_eq!(
        verify_grouped(
            nonzero_null_state_word(),
            0,
            q(2, 1),
            NULL_AND_UNIT_RATES,
            unnormalized_pilots,
        )
        .unwrap_err(),
        Error::InvalidCertificate
    );
}

#[test]
fn grouped_correction_must_preserve_the_null_mode_by_preserving_mass() {
    let admitted = nonzero_null_state_word();
    verify_grouped(admitted, 0, q(2, 1), NULL_AND_UNIT_RATES, ONE_MOMENT_GROUPS).unwrap();
    // The local laws are normalized and 1/4 * 1/4 + (7/12) * (3/4) = 1/2.
    // These group weights sum to 5/6 and would disturb the null mode.
    let unnormalized_correction = GroupedCertificate {
        corrected_weights: &[q(1, 4), q(7, 12)],
        ..ONE_MOMENT_GROUPS
    };
    assert_eq!(
        verify_grouped(
            admitted,
            0,
            q(2, 1),
            NULL_AND_UNIT_RATES,
            unnormalized_correction,
        )
        .unwrap_err(),
        Error::InvalidCertificate
    );
}

#[test]
fn an_exact_one_rate_grouped_law_cannot_omit_another_rate() {
    let law = GroupedCertificate {
        nodes: &[q(3, 8), q(5, 8)],
        scale: q(1, 8),
        taylor_order: 3,
        ..ONE_MOMENT_GROUPS
    };
    verify_grouped(
        nonzero_null_state_word(),
        0,
        q(1, 1),
        NULL_AND_UNIT_RATES,
        law,
    )
    .unwrap();
    assert_eq!(
        verify_grouped(
            zero_word(&[0; 2], &UNIT_STEP_DEN_TWO, &[3, -1, -1, 3], &[0; 2]),
            0,
            q(1, 1),
            TWO_RATES,
            law,
        )
        .unwrap_err(),
        Error::UncoveredSpectrum
    );
}

#[test]
fn grouped_replay_checks_each_pilot_box_and_the_declared_spectrum() {
    let admitted = grouped_word();
    let mut swapped_weights = PILOT_WEIGHTS;
    for i in 0..4 {
        swapped_weights.swap(i, i + 4);
    }
    let swapped = GroupedCertificate {
        local_weights: &swapped_weights,
        ..GROUPED
    };
    assert_eq!(
        verify_grouped(admitted, 0, q(4, 1), THREE_RATES, swapped).unwrap_err(),
        Error::InvalidCertificate
    );
    for (evidence, error) in [
        (
            GroupedCertificate {
                tolerance: q(1, 1024),
                ..GROUPED
            },
            Error::InvalidCertificate,
        ),
        (
            GroupedCertificate {
                degrees: &[1, 2, 4],
                ..GROUPED
            },
            Error::UncoveredSpectrum,
        ),
        (
            GroupedCertificate {
                nodes: &[q(1, 1); MAX_GROUPED_NODES + 1],
                ..GROUPED
            },
            Error::ProfileLimit,
        ),
    ] {
        assert_eq!(
            verify_grouped(admitted, 0, q(4, 1), THREE_RATES, evidence).unwrap_err(),
            error
        );
    }
}

//! Acceptance and arithmetic refusal controls for bounded backward Euler replay.

use crate::replay::euler::euler_word::{
    Duration, Error, MAX_DIMENSION, MAX_STEPS, State, StepHeader, Word, verify,
};

const fn state(numerators: &[i64], denominator: u32) -> State<'_> {
    State {
        numerators,
        denominator,
    }
}

const fn header(
    numerator: u32,
    denominator: u32,
    generator_denominator: u32,
    next_denominator: u32,
) -> StepHeader {
    StepHeader {
        generator_denominator,
        duration: Duration {
            numerator,
            denominator,
        },
        next_denominator,
    }
}

#[test]
fn noncommuting_rank_three_generators_replay_in_order() {
    const DIAGONAL: [i64; 9] = [1, 0, 0, 0, 2, 0, 0, 0, 3];
    const COUPLED_TWICE: [i64; 9] = [4, 2, 0, 2, 4, 0, 0, 0, 2];
    let generators = [DIAGONAL, DIAGONAL, COUPLED_TWICE].concat();
    let endpoints = [24, 24, 24, 6, 4, 3, 7, 3, 6];
    let steps = [
        header(0, u32::MAX, 1, 2),
        header(2, 2, 1, 1),
        header(1, 1, 2, 4),
    ];
    let submitted = Word {
        initial: state(&[12, 12, 12], 1),
        steps: &steps,
        generators: &generators,
        endpoints: &endpoints,
    };
    let admitted = verify(submitted).unwrap();
    assert_eq!(admitted.word(), submitted);
    assert!(std::ptr::eq(
        admitted.word().generators,
        submitted.generators
    ));
    assert_eq!(admitted.terminal(), state(&[7, 3, 6], 4));
    assert!(std::ptr::eq(
        admitted.terminal().numerators,
        &endpoints[6..]
    ));

    let mut bad_generators = generators.clone();
    bad_generators[19] -= 1;
    assert_eq!(
        verify(Word {
            generators: &bad_generators,
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 2, row: 0 },
    );
    assert_eq!(
        verify(Word {
            initial: state(&[12, 13, 12], 1),
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 0, row: 1 },
    );
}

#[test]
fn a_nonsymmetric_generator_can_satisfy_the_row_major_equations() {
    let submitted = Word {
        initial: state(&[6, 4], 1),
        steps: &[header(1, 1, 1, 1)],
        generators: &[1, 2, 0, 1],
        endpoints: &[1, 2],
    };
    assert_eq!(verify(submitted).unwrap().terminal(), state(&[1, 2], 1));
}

#[test]
fn full_dimension_and_full_word_length_are_supported() {
    let mut steps = [header(0, 1, 1, 1); MAX_STEPS];
    steps[0] = header(1, 1, 1, 1);
    let mut generators = vec![0; MAX_STEPS * MAX_DIMENSION * MAX_DIMENSION];
    for matrix in generators
        .as_chunks_mut::<{ MAX_DIMENSION * MAX_DIMENSION }>()
        .0
    {
        for row in 0..MAX_DIMENSION {
            matrix[row * MAX_DIMENSION + row] = 1;
        }
    }
    let endpoints = [1; MAX_STEPS * MAX_DIMENSION];
    let admitted = verify(Word {
        initial: state(&[2; MAX_DIMENSION], 1),
        steps: &steps,
        generators: &generators,
        endpoints: &endpoints,
    })
    .unwrap();
    assert_eq!(admitted.terminal(), state(&[1; MAX_DIMENSION], 1));
}

#[test]
fn shape_refusals_precede_indexing_and_empty_words_keep_the_initial_state() {
    let empty = Word {
        initial: state(&[2, -1], 3),
        steps: &[],
        generators: &[],
        endpoints: &[],
    };
    assert_eq!(verify(empty).unwrap().terminal(), empty.initial);
    assert!(std::ptr::eq(
        verify(empty).unwrap().terminal().numerators,
        empty.initial.numerators,
    ));
    assert_eq!(
        verify(Word {
            initial: state(&[], 1),
            ..empty
        })
        .unwrap_err(),
        Error::Dimension,
    );
    assert_eq!(
        verify(Word {
            initial: state(&[0; MAX_DIMENSION + 1], 1),
            ..empty
        })
        .unwrap_err(),
        Error::Dimension,
    );
    assert_eq!(
        verify(Word {
            steps: &[header(1, 1, 1, 1); MAX_STEPS + 1],
            ..empty
        })
        .unwrap_err(),
        Error::TooManySteps,
    );
    assert_eq!(
        verify(Word {
            initial: state(&[1], 0),
            ..empty
        })
        .unwrap_err(),
        Error::InitialDenominator,
    );
    assert_eq!(
        verify(Word {
            generators: &[1],
            ..empty
        })
        .unwrap_err(),
        Error::GeneratorShape,
    );
    assert_eq!(
        verify(Word {
            endpoints: &[1],
            ..empty
        })
        .unwrap_err(),
        Error::EndpointShape,
    );
    let one_step = Word {
        steps: &[header(1, 1, 1, 1)],
        ..empty
    };
    assert_eq!(
        verify(Word {
            generators: &[1, 0, 0],
            ..one_step
        })
        .unwrap_err(),
        Error::GeneratorShape,
    );
    assert_eq!(
        verify(Word {
            generators: &[1, 0, 0, 1],
            endpoints: &[1],
            ..one_step
        })
        .unwrap_err(),
        Error::EndpointShape,
    );
}

#[test]
fn each_step_denominator_is_checked_at_its_step() {
    let unit = header(0, 1, 1, 1);
    let submitted = Word {
        initial: state(&[5], 1),
        steps: &[unit, unit],
        generators: &[1, 1],
        endpoints: &[5, 5],
    };
    assert!(verify(submitted).is_ok());
    for (bad, expected) in [
        (header(0, 1, 1, 0), Error::StateDenominator(1)),
        (header(0, 1, 0, 1), Error::GeneratorDenominator(1)),
        (header(0, 0, 1, 1), Error::DurationDenominator(1)),
    ] {
        assert_eq!(
            verify(Word {
                steps: &[unit, bad],
                ..submitted
            })
            .unwrap_err(),
            expected,
        );
    }
}

#[test]
fn an_exact_stationary_word_replays_past_a_cleared_product_overflow() {
    let denominator = u32::MAX;
    let steps = [
        header(1, 1, denominator, denominator),
        header(denominator, denominator, denominator, denominator),
    ];
    let submitted = Word {
        initial: state(&[i64::MAX], denominator),
        steps: &steps,
        generators: &[0, 0],
        endpoints: &[i64::MAX, i64::MAX],
    };
    assert!(
        verify(Word {
            steps: &steps[..1],
            generators: &submitted.generators[..1],
            endpoints: &submitted.endpoints[..1],
            ..submitted
        })
        .is_ok()
    );
    let admitted = verify(submitted).unwrap();
    assert_eq!(admitted.word(), submitted);
    assert_eq!(admitted.terminal(), state(&[i64::MAX], denominator));
    assert_eq!(
        verify(Word {
            endpoints: &[i64::MAX, i64::MAX - 1],
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 1, row: 0 },
    );
}

#[test]
fn stationary_dot_product_cancels_an_out_of_range_partial_sum() {
    let lo = i64::MIN;
    let hi = i64::MAX;
    let grouped = [lo, lo, lo, hi, hi, hi, 3];
    let alternating = [lo, hi, lo, hi, lo, hi, 3];
    // The constant matrix annihilates both vectors. The alternating order
    // keeps every dot product prefix in range.
    let submitted = Word {
        initial: state(&grouped, 1),
        steps: &[header(1, 1, 1, 1)],
        generators: &[lo; 49],
        endpoints: &grouped,
    };
    assert_eq!(verify(submitted).unwrap().terminal(), state(&grouped, 1));
    assert!(
        verify(Word {
            initial: state(&alternating, 1),
            endpoints: &alternating,
            ..submitted
        })
        .is_ok()
    );
    assert_eq!(
        verify(Word {
            endpoints: &[lo, lo, lo, hi, hi, hi, 2],
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 0, row: 0 },
    );
}

#[test]
fn a_mismatch_remains_a_mismatch_when_equation_assembly_overflows() {
    let submitted = Word {
        initial: state(&[0], 1),
        steps: &[header(3, 1, 1, 1)],
        generators: &[i64::MAX],
        endpoints: &[i64::MAX],
    };
    assert_eq!(
        verify(submitted).unwrap_err(),
        Error::StepIdentity { step: 0, row: 0 },
    );
    assert_eq!(
        verify(Word {
            steps: &[header(1, u32::MAX, u32::MAX, 1)],
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 0, row: 0 },
    );
    assert_eq!(
        verify(Word {
            initial: state(&[0], u32::MAX),
            steps: &[header(1, 2, u32::MAX, 1)],
            generators: &[0],
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 0, row: 0 },
    );
}

#[test]
fn a_difference_divisible_by_the_first_three_moduli_is_refused() {
    // The stationary terms cancel. The remaining product is divisible by
    // each of 2^50, 2^50 - 1 and 2^50 - 3, and exceeds i128.
    let values = [(1 << 50) - 3];
    let factor = 1 << 25;
    let submitted = Word {
        initial: state(&values, factor),
        steps: &[header(factor, 1, 1, factor)],
        generators: &[(1 << 50) - 1],
        endpoints: &values,
    };
    assert_eq!(
        verify(submitted).unwrap_err(),
        Error::StepIdentity { step: 0, row: 0 },
    );
}

#[test]
fn overflowing_second_row_replays_a_negative_nonzero_drift() {
    let denominator = u32::MAX;
    let duration_denominator = denominator - 1;
    let endpoint = i64::MAX - 1;
    let initial = [7, endpoint / 2];
    // The first row is stationary. On the second the generator and duration
    // contribute minus half the endpoint, giving the submitted initial value.
    let submitted = Word {
        initial: state(&initial, denominator),
        steps: &[header(
            duration_denominator / 2,
            duration_denominator,
            denominator,
            denominator,
        )],
        generators: &[0, 0, 0, -i64::from(denominator)],
        endpoints: &[7, endpoint],
    };
    assert_eq!(
        verify(submitted).unwrap().terminal(),
        state(&[7, endpoint], denominator)
    );
    assert_eq!(
        verify(Word {
            endpoints: &[7, endpoint - 2],
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity { step: 0, row: 1 },
    );
}

//! Exact admission and refusal controls for the fixed guard-face Euler trace.

use crate::replay::euler::guard_face_envelope_replay::Mode;
use crate::replay::euler::guard_face_euler_word::{
    Error, MAX_STEPS, Ratio, State, Step, Word, verify,
};

const fn state(numerators: [i64; 3], denominator: u32) -> State {
    State {
        numerators,
        denominator,
    }
}

const fn ratio(numerator: u32, denominator: u32) -> Ratio {
    Ratio {
        numerator,
        denominator,
    }
}

fn word(initial: State, steps: &[Step]) -> Word<'_> {
    Word {
        initial,
        steps,
        max_duration: ratio(1, 1),
        read_multiplier: ratio(1, 1),
    }
}

#[test]
fn nonzero_stationary_direction_admits_zero_loss_and_zero_read_cap() {
    let steps = [
        Step {
            mode: Mode::Second,
            duration: ratio(1, 2),
            next: state([6, 8, 0], 2),
        },
        Step {
            mode: Mode::First,
            duration: ratio(0, u32::MAX),
            next: state([9, 12, 0], 3),
        },
    ];
    let submitted = Word {
        max_duration: ratio(2, 4),
        read_multiplier: ratio(0, 5),
        ..word(state([3, 4, 0], 1), &steps)
    };
    let admitted = verify(submitted).unwrap();
    assert_eq!(admitted.word(), submitted);
    assert!(std::ptr::eq(admitted.word().steps, submitted.steps));
}

#[test]
fn noncommuting_steps_check_the_order_last_coordinate_and_read_cap() {
    let initial = state([0, 25, -12], 1);
    let steps = [
        Step {
            mode: Mode::First,
            duration: ratio(2, 4),
            next: state([0, 50, -24], 3),
        },
        Step {
            mode: Mode::Second,
            duration: ratio(1, 2),
            next: state([8, 44, -12], 3),
        },
    ];
    let submitted = Word {
        max_duration: ratio(1, 2),
        // The squared gain is 576/4777 for the whole word and 36/233 for its last step alone.
        read_multiplier: ratio(3, 8),
        ..word(initial, &steps)
    };
    assert_eq!(verify(submitted).unwrap().word(), submitted);
    assert_eq!(
        verify(Word {
            read_multiplier: ratio(1, 4),
            ..submitted
        })
        .unwrap_err(),
        Error::ReadBound,
    );

    let mut altered = steps;
    altered[1].next.numerators[2] -= 1;
    assert_eq!(
        verify(Word {
            steps: &altered,
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity {
            step: 1,
            coordinate: 2,
        },
    );

    let reversed = [steps[1], steps[0]];
    assert_eq!(
        verify(Word {
            steps: &reversed,
            ..submitted
        })
        .unwrap_err(),
        Error::StepIdentity {
            step: 0,
            coordinate: 1,
        },
    );
}

#[test]
fn exact_equality_passes_the_terminal_read_bound() {
    let steps = [Step {
        mode: Mode::First,
        duration: ratio(2, 3),
        next: state([0, 0, 3], 1),
    }];
    // The squared read displacement is 4 and the energy loss is 16.
    let submitted = Word {
        read_multiplier: ratio(1, 2),
        ..word(state([0, 0, 5], 1), &steps)
    };
    assert!(verify(submitted).is_ok());
}

#[test]
fn each_coordinate_must_satisfy_its_step_identity() {
    let initial = state([4, 6, 10], 1);
    for coordinate in 0..3 {
        let mut next = state([4, 3, 5], 1);
        next.numerators[coordinate] += 1;
        let steps = [Step {
            mode: Mode::First,
            duration: ratio(1, 1),
            next,
        }];
        assert_eq!(
            verify(word(initial, &steps)).unwrap_err(),
            Error::StepIdentity {
                step: 0,
                coordinate,
            },
        );
    }
}

#[test]
fn a_valid_stationary_step_can_overflow_its_cross_products() {
    let initial = state([i64::MIN, 0, 0], u32::MAX);
    let steps = [
        Step {
            mode: Mode::First,
            duration: ratio(0, 1),
            next: initial,
        },
        Step {
            mode: Mode::First,
            duration: ratio(u32::MAX, u32::MAX),
            next: initial,
        },
    ];
    let submitted = Word {
        max_duration: ratio(u32::MAX, u32::MAX),
        ..word(initial, &steps)
    };
    assert!(
        verify(Word {
            steps: &steps[..1],
            ..submitted
        })
        .is_ok()
    );
    assert_eq!(
        verify(submitted).unwrap_err(),
        Error::StepOverflow {
            step: 1,
            coordinate: 0,
        },
    );
}

#[test]
fn an_overflowing_step_right_side_refuses_after_a_fitting_left_side() {
    let initial = state([0; 3], u32::MAX);
    let steps = [Step {
        mode: Mode::First,
        duration: ratio(u32::MAX, u32::MAX),
        next: state([i64::MAX, 0, 0], 1),
    }];
    assert_eq!(
        verify(word(initial, &steps)).unwrap_err(),
        Error::StepOverflow {
            step: 0,
            coordinate: 0,
        },
    );
}

#[test]
fn valid_steps_can_overflow_the_terminal_energy_product() {
    let initial = state([0, 0, i64::MAX - 1], u32::MAX);
    let steps = [
        Step {
            mode: Mode::First,
            duration: ratio(0, 1),
            next: initial,
        },
        Step {
            mode: Mode::First,
            duration: ratio(1, 1),
            next: state([0, 0, (i64::MAX - 1) / 2], u32::MAX),
        },
    ];
    let submitted = word(initial, &steps);
    assert!(
        verify(Word {
            steps: &steps[..1],
            ..submitted
        })
        .is_ok()
    );
    assert_eq!(verify(submitted).unwrap_err(), Error::EnergyOverflow);
}

#[test]
fn fitting_energy_terms_can_overflow_in_their_sum() {
    let numerator = 5_i64 << 60;
    let initial = state([0, numerator, numerator], 1);
    let next = state([0, numerator, numerator], 2);
    let steps = [Step {
        mode: Mode::First,
        duration: ratio(1, 1),
        next,
    }];
    let submitted = word(initial, &steps);
    assert_eq!(verify(submitted).unwrap_err(), Error::EnergyOverflow);
}

#[test]
fn valid_steps_can_overflow_either_weighted_read_product() {
    let initial = state([0, 0, 1 << 40], 1);
    let steps = [Step {
        mode: Mode::First,
        duration: ratio(1, 1),
        next: state([0, 0, 1 << 39], 1),
    }];
    let submitted = word(initial, &steps);
    assert!(verify(submitted).is_ok());
    for read_multiplier in [ratio(u32::MAX, u32::MAX), ratio(u32::MAX, 1)] {
        assert_eq!(
            verify(Word {
                read_multiplier,
                ..submitted
            })
            .unwrap_err(),
            Error::ReadOverflow,
        );
    }
}

#[test]
fn empty_word_keeps_the_initial_state_and_validates_all_denominators() {
    let submitted = Word {
        max_duration: ratio(0, 1),
        read_multiplier: ratio(0, 1),
        ..word(state([0, 0, i64::MIN], u32::MAX), &[])
    };
    assert_eq!(verify(submitted).unwrap().word(), submitted);
    assert_eq!(
        verify(Word {
            initial: state([0; 3], 0),
            ..submitted
        })
        .unwrap_err(),
        Error::InitialDenominator,
    );
    assert_eq!(
        verify(Word {
            max_duration: ratio(0, 0),
            ..submitted
        })
        .unwrap_err(),
        Error::MaxDurationDenominator,
    );
    assert_eq!(
        verify(Word {
            read_multiplier: ratio(0, 0),
            ..submitted
        })
        .unwrap_err(),
        Error::ReadMultiplierDenominator,
    );
}

#[test]
fn step_denominators_and_duration_limit_are_checked_before_identities() {
    let initial = state([1, 2, 3], 1);
    let stationary = Step {
        mode: Mode::First,
        duration: ratio(0, 1),
        next: initial,
    };
    let mut steps = [stationary; 2];
    steps[1].duration = ratio(1, 0);
    assert_eq!(
        verify(word(initial, &steps)).unwrap_err(),
        Error::DurationDenominator(1),
    );

    steps[1].duration = ratio(1, 1);
    steps[1].next.denominator = 0;
    assert_eq!(
        verify(word(initial, &steps)).unwrap_err(),
        Error::StateDenominator(1),
    );

    steps[1].next.denominator = 1;
    let submitted = Word {
        max_duration: ratio(u32::MAX - 1, u32::MAX),
        ..word(initial, &steps)
    };
    assert_eq!(verify(submitted).unwrap_err(), Error::DurationLimit(1));
}

#[test]
fn length_limit_is_inclusive_and_precedes_step_validation() {
    let initial = state([7, 0, 0], 1);
    let mut steps = [Step {
        mode: Mode::First,
        duration: ratio(1, 1),
        next: initial,
    }; MAX_STEPS + 1];
    assert!(verify(word(initial, &steps[..MAX_STEPS])).is_ok());
    steps[0].duration.denominator = 0;
    assert_eq!(
        verify(word(initial, &steps)).unwrap_err(),
        Error::TooManySteps,
    );
}

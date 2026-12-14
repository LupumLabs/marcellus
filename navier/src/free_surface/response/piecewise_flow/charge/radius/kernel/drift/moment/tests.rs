use super::*;

const ZERO_IMPULSE: ImpulseUpperWords = ImpulseUpperWords {
    significand: 0,
    exponent: 0,
};
const ZERO_MOMENT: MomentUpperWords = MomentUpperWords {
    significand: 0,
    exponent: 0,
};
const LOW_PI_WORD: u64 = 884_279_719_003_555;

const ONE_IMPULSE: ImpulseUpperWords = ImpulseUpperWords {
    significand: 1 << 63,
    exponent: -63,
};
const ONE_MOMENT: MomentUpperWords = MomentUpperWords {
    significand: 1 << 63,
    exponent: -63,
};

fn base_window() -> AffineBaseStressWords {
    AffineBaseStressWords {
        duration: 3.0_f64.to_bits(),
        density: 6.0_f64.to_bits(),
        stress: [1.0_f64.to_bits(), 3.0_f64.to_bits()],
    }
}

#[test]
fn affine_assessment_binds_original_words_at_the_exact_impulse() {
    let window = base_window();
    let below = ImpulseUpperWords {
        significand: u64::MAX,
        exponent: -64,
    };
    let above = ImpulseUpperWords {
        significand: ONE_IMPULSE.significand + 1,
        ..ONE_IMPULSE
    };
    assert!(matches!(
        evaluate_affine_moment(window, below, ONE_MOMENT),
        Err(AffineMomentRefusal::InsufficientImpulse)
    ));
    for impulse in [ONE_IMPULSE, above] {
        let value = evaluate_affine_moment(window, impulse, ONE_MOMENT).unwrap();
        assert_eq!(value.window(), window);
        assert_eq!(value.impulse_upper(), impulse);
        assert_eq!(value.moment_upper(), ONE_MOMENT);
    }
    assert!(matches!(
        evaluate_affine_moment(window, ONE_IMPULSE, ZERO_MOMENT),
        Err(AffineMomentRefusal::Moment(MomentRefusal::Insufficient))
    ));
}

#[test]
fn affine_moment_checks_the_proposed_impulse_upper() {
    let twice = ImpulseUpperWords {
        exponent: ONE_IMPULSE.exponent + 1,
        ..ONE_IMPULSE
    };
    assert!(matches!(
        evaluate_affine_moment(base_window(), twice, ONE_MOMENT),
        Err(AffineMomentRefusal::Moment(MomentRefusal::Insufficient))
    ));
}

#[test]
fn affine_assessment_accepts_zero_stress_and_retains_its_sign_bits() {
    let window = AffineBaseStressWords {
        stress: [0, (-0.0_f64).to_bits()],
        ..base_window()
    };
    let value = evaluate_affine_moment(window, ZERO_IMPULSE, ZERO_MOMENT).unwrap();
    assert_eq!(value.window(), window);
    assert_eq!(value.impulse_upper(), ZERO_IMPULSE);
    assert_eq!(value.moment_upper(), ZERO_MOMENT);
}

#[test]
fn affine_assessment_counts_the_nonzero_endpoint_in_startup_and_shutdown() {
    let zero = (-0.0_f64).to_bits();
    let positive = 4.0_f64.to_bits();
    let below = ImpulseUpperWords {
        significand: u64::MAX,
        exponent: -64,
    };
    for stress in [[zero, positive], [positive, zero]] {
        let window = AffineBaseStressWords {
            stress,
            ..base_window()
        };
        // The exact trapezoid gives 3 * 4 / (2 * 6) = 1.
        let value = evaluate_affine_moment(window, ONE_IMPULSE, ONE_MOMENT).unwrap();
        assert_eq!(value.window(), window);
        assert_eq!(value.impulse_upper(), ONE_IMPULSE);
        for impulse in [below, ZERO_IMPULSE] {
            assert!(matches!(
                evaluate_affine_moment(window, impulse, ONE_MOMENT),
                Err(AffineMomentRefusal::InsufficientImpulse)
            ));
        }
        assert!(matches!(
            evaluate_affine_moment(window, ONE_IMPULSE, ZERO_MOMENT),
            Err(AffineMomentRefusal::Moment(MomentRefusal::Insufficient))
        ));
    }
}

#[test]
fn affine_assessment_counts_the_smallest_positive_stress() {
    let window = AffineBaseStressWords {
        duration: 1.0_f64.to_bits(),
        density: 1.0_f64.to_bits(),
        stress: [2.0_f64.to_bits(), 1],
    };
    // The exact impulse is 1 + 2^-1075.
    assert!(matches!(
        evaluate_affine_moment(window, ONE_IMPULSE, ONE_MOMENT),
        Err(AffineMomentRefusal::InsufficientImpulse)
    ));
    let above = ImpulseUpperWords {
        significand: ONE_IMPULSE.significand + 1,
        ..ONE_IMPULSE
    };
    let value = evaluate_affine_moment(window, above, ONE_MOMENT).unwrap();
    assert_eq!(value.impulse_upper(), above);
}

#[test]
fn affine_assessment_identifies_invalid_original_inputs_and_proposals() {
    let window = base_window();
    let invalid = [
        (
            AffineBaseStressWords {
                duration: f64::INFINITY.to_bits(),
                ..window
            },
            BaseStressWord::Duration,
        ),
        (
            AffineBaseStressWords {
                density: (-0.0_f64).to_bits(),
                ..window
            },
            BaseStressWord::Density,
        ),
        (
            AffineBaseStressWords {
                stress: [(-1.0_f64).to_bits(), window.stress[1]],
                ..window
            },
            BaseStressWord::StressAtStart,
        ),
        (
            AffineBaseStressWords {
                stress: [window.stress[0], f64::NAN.to_bits()],
                ..window
            },
            BaseStressWord::StressAtEnd,
        ),
    ];
    for (window, expected) in invalid {
        assert!(matches!(
            evaluate_affine_moment(window, ONE_IMPULSE, ONE_MOMENT),
            Err(AffineMomentRefusal::Input(role)) if role == expected
        ));
    }
    let invalid_impulse = ImpulseUpperWords {
        exponent: 1025,
        ..ONE_IMPULSE
    };
    assert!(matches!(
        evaluate_affine_moment(window, invalid_impulse, ONE_MOMENT),
        Err(AffineMomentRefusal::Impulse(RadiusRefusal::Range))
    ));
    let invalid_moment = MomentUpperWords {
        significand: 1,
        ..ONE_MOMENT
    };
    assert!(matches!(
        evaluate_affine_moment(window, ONE_IMPULSE, invalid_moment),
        Err(AffineMomentRefusal::Moment(MomentRefusal::Moment(
            RadiusRefusal::Noncanonical
        )))
    ));
}

#[test]
fn affine_assessment_handles_finite_subnormal_and_maximum_physical_words() {
    let subnormal = AffineBaseStressWords {
        duration: 1,
        density: 1,
        stress: [1.0_f64.to_bits(); 2],
    };
    assert!(evaluate_affine_moment(subnormal, ONE_IMPULSE, ONE_MOMENT).is_ok());

    let extreme = AffineBaseStressWords {
        duration: f64::MAX.to_bits(),
        density: 1,
        stress: [f64::MAX.to_bits(), 1],
    };
    let largest = ImpulseUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    assert!(matches!(
        evaluate_affine_moment(extreme, largest, ONE_MOMENT),
        Err(AffineMomentRefusal::InsufficientImpulse)
    ));
}

#[test]
fn moment_check_is_exact_at_equality_and_adjacent_words() {
    // Q = N * 2^-48 and M = Q give exact equality, where N is the pi lower word.
    let impulse = ImpulseUpperWords {
        significand: LOW_PI_WORD << 14,
        exponent: -62,
    };
    let equal = MomentUpperWords {
        significand: LOW_PI_WORD << 14,
        exponent: -62,
    };
    let below = MomentUpperWords {
        significand: equal.significand - 1,
        ..equal
    };
    let above = MomentUpperWords {
        significand: equal.significand + 1,
        ..equal
    };
    assert!(matches!(
        evaluate_moment(impulse, below),
        Err(MomentRefusal::Insufficient)
    ));
    assert_eq!(evaluate_moment(impulse, equal).unwrap().words(), equal);
    assert_eq!(evaluate_moment(impulse, above).unwrap().words(), above);
}

#[test]
fn moment_check_handles_zero_and_extreme_valid_words() {
    let smallest = ImpulseUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    let largest_impulse = ImpulseUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    let smallest_moment = MomentUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    let largest_moment = MomentUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    assert_eq!(
        evaluate_moment(ZERO_IMPULSE, ZERO_MOMENT).unwrap().words(),
        ZERO_MOMENT
    );
    assert_eq!(
        evaluate_moment(ZERO_IMPULSE, smallest_moment)
            .unwrap()
            .words(),
        smallest_moment
    );
    assert!(matches!(
        evaluate_moment(smallest, ZERO_MOMENT),
        Err(MomentRefusal::Insufficient)
    ));
    assert_eq!(
        evaluate_moment(smallest, largest_moment).unwrap().words(),
        largest_moment
    );
    assert!(matches!(
        evaluate_moment(largest_impulse, smallest_moment),
        Err(MomentRefusal::Insufficient)
    ));
}

#[test]
fn moment_check_refuses_each_invalid_word_in_input_order() {
    let noncanonical = ImpulseUpperWords {
        significand: 1,
        exponent: 0,
    };
    let wrong_zero = MomentUpperWords {
        significand: 0,
        exponent: 1,
    };
    let wide_impulse = ImpulseUpperWords {
        significand: 1 << 63,
        exponent: i32::MIN,
    };
    let wide_moment = MomentUpperWords {
        significand: 1 << 63,
        exponent: i32::MAX,
    };
    assert!(matches!(
        evaluate_moment(noncanonical, wrong_zero),
        Err(MomentRefusal::Impulse(RadiusRefusal::Noncanonical))
    ));
    assert!(matches!(
        evaluate_moment(ZERO_IMPULSE, wrong_zero),
        Err(MomentRefusal::Moment(RadiusRefusal::Noncanonical))
    ));
    assert!(matches!(
        evaluate_moment(wide_impulse, ZERO_MOMENT),
        Err(MomentRefusal::Impulse(RadiusRefusal::Range))
    ));
    assert!(matches!(
        evaluate_moment(ZERO_IMPULSE, wide_moment),
        Err(MomentRefusal::Moment(RadiusRefusal::Range))
    ));
    let below = MomentUpperWords {
        exponent: -1025,
        ..wide_moment
    };
    assert!(matches!(
        evaluate_moment(ZERO_IMPULSE, below),
        Err(MomentRefusal::Moment(RadiusRefusal::Range))
    ));
}

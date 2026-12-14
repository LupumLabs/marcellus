use super::*;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::moment::{
    AffineMomentRefusal, ImpulseUpperWords, MomentRefusal, evaluate_affine_moment,
};

const ONE: SurvivingUpperWords = SurvivingUpperWords {
    significand: 1 << 63,
    exponent: -63,
};
const HALF: MomentUpperWords = MomentUpperWords {
    significand: 1 << 63,
    exponent: -64,
};
const ZERO_SURVIVING: SurvivingUpperWords = SurvivingUpperWords {
    significand: 0,
    exponent: 0,
};
const ZERO_MOMENT: MomentUpperWords = MomentUpperWords {
    significand: 0,
    exponent: 0,
};
const BELOW_ONE: SurvivingUpperWords = SurvivingUpperWords {
    significand: u64::MAX,
    exponent: -64,
};
const BELOW_HALF: MomentUpperWords = MomentUpperWords {
    significand: u64::MAX,
    exponent: -65,
};

fn ramp() -> RisingRampWords {
    RisingRampWords {
        stress_window: AffineBaseStressWords {
            duration: 8.0_f64.to_bits(),
            density: 1.0_f64.to_bits(),
            stress: [0, 1.0_f64.to_bits()],
        },
        depth: 1.0_f64.to_bits(),
        dynamic_viscosity: 1.0_f64.to_bits(),
    }
}

#[test]
fn both_exact_thresholds_keep_the_original_words() {
    let ramp = ramp();
    let value = evaluate_rising_moment(ramp, ONE, HALF).unwrap();
    assert_eq!(value.ramp(), ramp);
    assert_eq!(value.surviving_upper(), ONE);
    assert_eq!(value.moment_upper(), HALF);

    assert!(matches!(
        evaluate_rising_moment(ramp, BELOW_ONE, HALF),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
    assert!(matches!(
        evaluate_rising_moment(ramp, ONE, BELOW_HALF),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));
    let above = MomentUpperWords {
        significand: HALF.significand + 1,
        ..HALF
    };
    assert_eq!(
        evaluate_rising_moment(ramp, ONE, above)
            .unwrap()
            .moment_upper(),
        above
    );
}

#[test]
fn surviving_assessment_accepts_a_smaller_moment_on_the_same_ramp() {
    let ramp = ramp();
    let impulse = ImpulseUpperWords {
        significand: 1 << 63,
        exponent: -61,
    };
    // This history has Q = 4 but the surviving-mass upper is 1.
    assert!(matches!(
        evaluate_affine_moment(ramp.stress_window, impulse, HALF),
        Err(AffineMomentRefusal::Moment(MomentRefusal::Insufficient))
    ));
    let old_upper = MomentUpperWords {
        significand: 1 << 63,
        exponent: -60,
    };
    assert!(evaluate_affine_moment(ramp.stress_window, impulse, old_upper).is_ok());
    assert!(evaluate_rising_moment(ramp, ONE, HALF).is_ok());
}

#[test]
fn depth_is_squared_and_dynamic_viscosity_cancels_density() {
    let ramp = RisingRampWords {
        stress_window: AffineBaseStressWords {
            duration: 3.0_f64.to_bits(),
            density: 5.0_f64.to_bits(),
            stress: [NEGATIVE_ZERO, 0.5_f64.to_bits()],
        },
        depth: 2.0_f64.to_bits(),
        dynamic_viscosity: 2.0_f64.to_bits(),
    };
    // tau*h²/mu = 1. Using h instead would accept BELOW_ONE.
    assert_eq!(
        evaluate_rising_moment(ramp, ONE, HALF).unwrap().ramp(),
        ramp
    );
    assert!(matches!(
        evaluate_rising_moment(ramp, BELOW_ONE, HALF),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
}

#[test]
fn signed_zero_endpoints_produce_a_canonical_zero_assessment() {
    let mut ramp = ramp();
    for zero_start in [0, NEGATIVE_ZERO] {
        for zero_end in [0, NEGATIVE_ZERO] {
            ramp.stress_window.stress = [zero_start, zero_end];
            let result = evaluate_rising_moment(ramp, ZERO_SURVIVING, ZERO_MOMENT).unwrap();
            assert_eq!(result.ramp(), ramp);
            assert_eq!(result.surviving_upper(), ZERO_SURVIVING);
            assert_eq!(result.moment_upper(), ZERO_MOMENT);
        }
    }
}

#[test]
fn rejects_invalid_physical_words_and_the_nonzero_start_regime() {
    let base = ramp();
    let cases = [
        (
            RisingRampWords {
                stress_window: AffineBaseStressWords {
                    duration: f64::INFINITY.to_bits(),
                    ..base.stress_window
                },
                ..base
            },
            RisingRampWord::Duration,
        ),
        (
            RisingRampWords {
                stress_window: AffineBaseStressWords {
                    density: NEGATIVE_ZERO,
                    ..base.stress_window
                },
                ..base
            },
            RisingRampWord::Density,
        ),
        (
            RisingRampWords {
                stress_window: AffineBaseStressWords {
                    stress: [f64::NAN.to_bits(), base.stress_window.stress[1]],
                    ..base.stress_window
                },
                ..base
            },
            RisingRampWord::StressAtStart,
        ),
        (
            RisingRampWords {
                stress_window: AffineBaseStressWords {
                    stress: [0, (-1.0_f64).to_bits()],
                    ..base.stress_window
                },
                ..base
            },
            RisingRampWord::StressAtEnd,
        ),
        (RisingRampWords { depth: 0, ..base }, RisingRampWord::Depth),
        (
            RisingRampWords {
                dynamic_viscosity: f64::NAN.to_bits(),
                ..base
            },
            RisingRampWord::DynamicViscosity,
        ),
    ];
    for (ramp, expected) in cases {
        assert!(matches!(
            evaluate_rising_moment(ramp, ONE, HALF),
            Err(RisingMomentRefusal::Input(actual)) if actual == expected
        ));
    }
    let mut nonzero_start = base;
    for word in [1, 1.0_f64.to_bits()] {
        nonzero_start.stress_window.stress[0] = word;
        assert!(matches!(
            evaluate_rising_moment(nonzero_start, ONE, HALF),
            Err(RisingMomentRefusal::NonzeroInitialStress)
        ));
    }
}

#[test]
fn checks_dyadic_canonicality_width_and_first_failed_comparison() {
    let ramp = ramp();
    let bad_surviving = SurvivingUpperWords {
        exponent: 1,
        ..ZERO_SURVIVING
    };
    let wide_surviving = SurvivingUpperWords {
        exponent: 1025,
        ..ONE
    };
    let malformed_moment = MomentUpperWords {
        significand: 1,
        ..HALF
    };
    let wide_moment = MomentUpperWords {
        exponent: -1025,
        ..HALF
    };
    for (word, expected) in [
        (bad_surviving, RadiusRefusal::Noncanonical),
        (wide_surviving, RadiusRefusal::Range),
    ] {
        assert!(matches!(
            evaluate_rising_moment(ramp, word, malformed_moment),
            Err(RisingMomentRefusal::Surviving(actual))
                if core::mem::discriminant(&actual) == core::mem::discriminant(&expected)
        ));
    }
    assert!(matches!(
        evaluate_rising_moment(ramp, BELOW_ONE, malformed_moment),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
    assert!(matches!(
        evaluate_rising_moment(ramp, ONE, malformed_moment),
        Err(RisingMomentRefusal::Moment(RadiusRefusal::Noncanonical))
    ));
    assert!(matches!(
        evaluate_rising_moment(ramp, ONE, wide_moment),
        Err(RisingMomentRefusal::Moment(RadiusRefusal::Range))
    ));
}

#[test]
fn compares_extreme_legal_words_without_float_underflow_or_overflow() {
    let mut ramp = ramp();
    // The common least subnormal in stress and viscosity cancels exactly.
    ramp.stress_window.stress[1] = 1;
    ramp.dynamic_viscosity = 1;
    assert!(evaluate_rising_moment(ramp, ONE, HALF).is_ok());
    assert!(matches!(
        evaluate_rising_moment(ramp, BELOW_ONE, HALF),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));

    let widest_surviving = SurvivingUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    let widest_moment = MomentUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    assert!(matches!(
        evaluate_rising_moment(ramp, widest_surviving, widest_moment),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));
    ramp.depth = f64::MAX.to_bits();
    ramp.stress_window.stress[1] = f64::MAX.to_bits();
    assert!(matches!(
        evaluate_rising_moment(ramp, widest_surviving, widest_moment),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
    ramp.depth = 1;
    ramp.stress_window.stress[1] = 1;
    let smallest_surviving = SurvivingUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    let smallest_moment = MomentUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    assert!(evaluate_rising_moment(ramp, smallest_surviving, smallest_moment).is_ok());
    assert!(matches!(
        evaluate_rising_moment(ramp, ZERO_SURVIVING, ZERO_MOMENT),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
}

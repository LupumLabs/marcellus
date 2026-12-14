use super::*;
use crate::free_surface::response::piecewise_flow::charge::radius::kernel::drift::moment::{
    AffineBaseStressWords, AffineMomentRefusal, ImpulseUpperWords, MomentRefusal,
    RisingAffineMomentAssessment, evaluate_affine_moment, evaluate_rising_affine_moment,
    evaluate_rising_moment,
};
use crate::free_surface::response::piecewise_flow::charge::{
    CHARGE_LIMBS, ChargeRefusal, ChargeStage,
};

const ONE: SurvivingUpperWords = SurvivingUpperWords {
    significand: 1 << 63,
    exponent: -63,
};
const BELOW_ONE: SurvivingUpperWords = SurvivingUpperWords {
    significand: u64::MAX,
    exponent: -64,
};
const PROPOSAL: MomentUpperWords = MomentUpperWords {
    significand: 23 << 59,
    exponent: -65,
};
const ZERO_SURVIVING: SurvivingUpperWords = SurvivingUpperWords {
    significand: 0,
    exponent: 0,
};
const ZERO_MOMENT: MomentUpperWords = MomentUpperWords {
    significand: 0,
    exponent: 0,
};

fn ramp() -> RisingRampWords {
    RisingRampWords {
        stress_window: AffineBaseStressWords {
            duration: (71.0_f64 / 32.0).to_bits(),
            density: 1.0_f64.to_bits(),
            stress: [0, 1.0_f64.to_bits()],
        },
        depth: 1.0_f64.to_bits(),
        dynamic_viscosity: 1.0_f64.to_bits(),
    }
}

#[test]
fn passes_ramp_where_both_existing_bounds_refuse() {
    let ramp = ramp();
    let admitted: RisingAffineMomentAssessment =
        evaluate_rising_affine_moment(ramp, ONE, PROPOSAL).unwrap();
    assert_eq!(admitted.ramp(), ramp);
    assert_eq!(admitted.surviving_upper(), ONE);
    assert_eq!(admitted.moment_upper(), PROPOSAL);
    assert!(matches!(
        evaluate_rising_moment(ramp, ONE, PROPOSAL),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));
    let exact_impulse = ImpulseUpperWords {
        significand: 71 << 57,
        exponent: -63,
    };
    assert!(matches!(
        evaluate_affine_moment(ramp.stress_window, exact_impulse, PROPOSAL),
        Err(AffineMomentRefusal::Moment(MomentRefusal::Insufficient))
    ));
}

#[test]
fn checks_the_two_adjacent_dyadic_words_at_the_exact_boundary() {
    // The threshold in units of 2^-65 cancels the powers of two in
    // (64 * 10^12)^2: [(71 C + 64 D)^2 * 2^29] / 5^24.
    let amplitude = 71 * 115_817_705_300_u128 + 64 * 462_522_886_962_u128;
    let threshold = (amplitude.pow(2) << 29).div_ceil(5_u128.pow(24));
    let threshold = u64::try_from(threshold).unwrap();
    let above = MomentUpperWords {
        significand: threshold,
        exponent: -65,
    };
    let below = MomentUpperWords {
        significand: threshold - 1,
        ..above
    };
    assert!(evaluate_rising_affine_moment(ramp(), ONE, above).is_ok());
    assert!(matches!(
        evaluate_rising_affine_moment(ramp(), ONE, below),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));
}

#[test]
fn density_normalization_changes_the_affine_verdict() {
    let proposal = MomentUpperWords {
        significand: 5 << 61,
        exponent: -65,
    };
    let mut ramp = ramp();
    assert!(matches!(
        evaluate_rising_affine_moment(ramp, ONE, proposal),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));

    ramp.stress_window.density = 2.0_f64.to_bits();
    let admitted = evaluate_rising_affine_moment(ramp, ONE, proposal).unwrap();
    assert_eq!(admitted.ramp(), ramp);
}

#[test]
fn preserves_word_and_survival_refusal_order() {
    let malformed = MomentUpperWords {
        exponent: 1,
        ..ZERO_MOMENT
    };
    assert!(matches!(
        evaluate_rising_affine_moment(ramp(), BELOW_ONE, malformed),
        Err(RisingMomentRefusal::InsufficientSurviving)
    ));
    assert!(matches!(
        evaluate_rising_affine_moment(ramp(), ONE, malformed),
        Err(RisingMomentRefusal::Moment(RadiusRefusal::Noncanonical))
    ));
    let malformed_surviving = SurvivingUpperWords {
        exponent: 1025,
        ..ONE
    };
    assert!(matches!(
        evaluate_rising_affine_moment(ramp(), malformed_surviving, malformed),
        Err(RisingMomentRefusal::Surviving(RadiusRefusal::Range))
    ));

    let mut ramp = ramp();
    ramp.stress_window.density = f64::INFINITY.to_bits();
    assert!(matches!(
        evaluate_rising_affine_moment(ramp, ONE, malformed),
        Err(RisingMomentRefusal::Input(RisingRampWord::Density))
    ));
    ramp.stress_window.density = 1.0_f64.to_bits();
    ramp.stress_window.stress[0] = 1.0_f64.to_bits();
    assert!(matches!(
        evaluate_rising_affine_moment(ramp, ONE, malformed),
        Err(RisingMomentRefusal::NonzeroInitialStress)
    ));
}

#[test]
fn signed_zero_ramp_accepts_exact_equality() {
    let mut ramp = ramp();
    ramp.stress_window.stress = [(-0.0_f64).to_bits(); 2];
    let admitted = evaluate_rising_affine_moment(ramp, ZERO_SURVIVING, ZERO_MOMENT).unwrap();
    assert_eq!(admitted.ramp(), ramp);
    assert_eq!(admitted.surviving_upper(), ZERO_SURVIVING);
    assert_eq!(admitted.moment_upper(), ZERO_MOMENT);
}

#[test]
fn handles_extreme_original_words_with_exact_capacity() {
    let mut ramp = ramp();
    ramp.dynamic_viscosity = f64::MAX.to_bits();
    ramp.stress_window.stress[1] = f64::MAX.to_bits();
    ramp.stress_window.duration = f64::MAX.to_bits();
    ramp.stress_window.density = 1;
    let largest_bound = MomentUpperWords {
        significand: u64::MAX,
        exponent: 1024,
    };
    assert!(matches!(
        evaluate_rising_affine_moment(ramp, ONE, largest_bound),
        Err(RisingMomentRefusal::InsufficientMoment)
    ));

    ramp.stress_window.stress[1] = 1;
    ramp.stress_window.duration = 1;
    ramp.stress_window.density = f64::MAX.to_bits();
    ramp.depth = 1;
    let smallest_surviving = SurvivingUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    let smallest_bound = MomentUpperWords {
        significand: 1 << 63,
        exponent: -1024,
    };
    assert!(evaluate_rising_affine_moment(ramp, smallest_surviving, smallest_bound).is_ok());
}

#[test]
fn arithmetic_leaf_refuses_out_of_budget_ratio() {
    let mut ctx = Context::new();
    let one = ctx.natural::<CHARGE_LIMBS>(1).unwrap();
    let huge = ctx.shift(&one, CHARGE_LIMBS * 64 - 1).unwrap();
    let huge_impulse = Ratio {
        numerator: huge,
        denominator: one.clone(),
    };
    let unit = Ratio {
        numerator: one.clone(),
        denominator: one,
    };
    assert!(matches!(
        check_affine_moment(&mut ctx, &huge_impulse, &unit, &unit),
        Err(RadiusRefusal::Arithmetic(
            ChargeRefusal::ArithmeticCapacity(ChargeStage::Admission)
        ))
    ));
}

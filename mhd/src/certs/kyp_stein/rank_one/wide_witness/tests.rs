use super::{Ratio, Symmetric4, Witness, WitnessError, verify_witness};

// The exact input pairs from the high-precision rational witness.
fn improved_witness() -> Witness {
    Witness {
        u: Symmetric4 {
            a00: 1_200_000_000_000_000_000_000_000_000_000,
            a01: 184_788_526_684_343_003_968_310_604_710,
            a02: 321_137_943_138_333_024_270_440_099_532,
            a03: 0,
            a11: 1_200_000_000_000_000_000_000_000_000_000,
            a12: 0,
            a13: 108_982_890_604_142_288_119_467_173_176,
            a22: 1_200_000_000_000_000_000_000_000_000_000,
            a23: -221_727_856_126_280_885_876_019_278_674,
            a33: 1_200_000_000_000_000_000_000_000_000_000,
        },
        u_den: 1_000_000_000_000_000_000_000_000_000_000,
        a_num: 1_413_155_598_604_775_812_483_047_802_985,
        b_num: 1_370_641_766_728_243_763_235_377_542_604,
        skew_den: 1_892_703_537_201_639_074_513_721_923_449,
        t: Ratio {
            num: 3_999_999_999_999_999_999_999_997,
            den: 3_000_000_000_000_000_000_000_000,
        },
        w: Ratio {
            num: 1_892_703_537_201_639_074_513_721_923_449,
            den: 1_000_000_000_000_000_000_000_000_000_000,
        },
        rho: Ratio {
            num: 1_000_000_000_000_000_000_000_001,
            den: 1_000_000_000_000_000_000_000_000,
        },
        margin: Ratio {
            num: 1,
            den: 4_000_000_000_000,
        },
    }
}

#[test]
fn replays_the_improved_rational_input_at_both_frequencies() {
    let witness = improved_witness();
    assert_eq!(verify_witness(witness), Ok(()));

    let mut unreduced = witness;
    unreduced.w.num *= 4;
    unreduced.w.den *= 4;
    unreduced.t.num *= 4;
    unreduced.t.den *= 4;
    unreduced.rho.num *= 4;
    unreduced.rho.den *= 4;
    assert_eq!(verify_witness(unreduced), Ok(()));
}

#[test]
fn rejects_changed_pencils_and_storage_at_the_correct_checks() {
    let witness = improved_witness();
    let mut higher_v = witness;
    // The exact V minors have signs (+,+,-,+), so the determinant alone misses it.
    higher_v.rho = Ratio {
        num: 100_001,
        den: 100_000,
    };
    assert_eq!(verify_witness(higher_v), Err(WitnessError::PencilAtV));

    let mut excessive_margin = witness;
    excessive_margin.margin = Ratio { num: 1, den: 1 };
    assert_eq!(
        verify_witness(excessive_margin),
        Err(WitnessError::PencilAtW)
    );

    let mut endpoint_storage = witness;
    endpoint_storage.u.a00 = endpoint_storage.u_den / 2;
    assert_eq!(verify_witness(endpoint_storage), Err(WitnessError::Storage));
}

#[test]
fn rejects_invalid_inputs_before_signed_machine_arithmetic() {
    let witness = improved_witness();
    let mut invalid = witness;
    invalid.u.a00 = i128::MIN;
    assert_eq!(verify_witness(invalid), Err(WitnessError::Domain));

    invalid = witness;
    invalid.t = Ratio { num: 4, den: 3 };
    assert_eq!(verify_witness(invalid), Err(WitnessError::Domain));

    invalid = witness;
    invalid.rho.num = invalid.rho.den;
    assert_eq!(verify_witness(invalid), Err(WitnessError::Domain));

    invalid = witness;
    invalid.margin.den = 0;
    assert_eq!(verify_witness(invalid), Err(WitnessError::Domain));
}

#[test]
fn reports_limb_capacity_exhaustion_for_highly_unreduced_input() {
    let mut witness = improved_witness();
    let cap = 1_i128 << 103;
    let storage_factor = cap / witness.u.a00;
    witness.u_den *= storage_factor;
    let u = &mut witness.u;
    for entry in [
        &mut u.a00, &mut u.a01, &mut u.a02, &mut u.a03, &mut u.a11, &mut u.a12, &mut u.a13,
        &mut u.a22, &mut u.a23, &mut u.a33,
    ] {
        *entry *= storage_factor;
    }
    let skew_factor = cap / witness.skew_den;
    witness.a_num *= skew_factor;
    witness.b_num *= skew_factor;
    witness.skew_den *= skew_factor;
    for pair in [
        &mut witness.t,
        &mut witness.w,
        &mut witness.rho,
        &mut witness.margin,
    ] {
        let factor = cap / pair.num.max(pair.den);
        pair.num *= factor;
        pair.den *= factor;
    }
    assert_eq!(verify_witness(witness), Err(WitnessError::ArithmeticLimit));
}

use super::{
    Ratio, SCALE, Symmetric4, Witness, WitnessError, floor_scaled, pencil_grid, upper_frequency,
};
use crate::certs::kyp_stein::rank_one::grid_witness::verify_witness;

const fn ratio(num: i128, den: i128) -> Ratio {
    Ratio { num, den }
}

// Exact inputs from the rational grid witnesses.
const BENCHMARK: Witness = Witness {
    u: Symmetric4 {
        a00: 12_000_000,
        a01: 1_846_782,
        a02: 3_208_860,
        a03: 0,
        a11: 12_000_000,
        a12: 0,
        a13: 1_087_499,
        a22: 12_000_000,
        a23: -2_215_570,
        a33: 12_000_000,
    },
    u_den: 10_000_000,
    a_num: 74_663,
    b_num: 72_416,
    skew_den: 100_000,
    t: ratio(133_333, 100_000),
    w: ratio(947, 500),
    rho: ratio(10_001, 10_000),
    margin: ratio(1, 4_000),
};

const IMPROVEMENT: Witness = Witness {
    u: Symmetric4 {
        a00: 1_200_000_000,
        a01: 184_855_057,
        a02: 321_053_852,
        a03: 0,
        a11: 1_200_000_000,
        a12: 0,
        a13: 108_545_991,
        a22: 1_200_000_000,
        a23: -221_867_417,
        a33: 1_200_000_000,
    },
    u_den: 1_000_000_000,
    a_num: 746_088_383,
    b_num: 723_526_378,
    skew_den: 1_000_000_000,
    t: ratio(1_333_333_333, 1_000_000_000),
    w: ratio(1_183, 625),
    rho: ratio(1_000_001, 1_000_000),
    margin: ratio(1, 50_000),
};

const TIGHT: Witness = Witness {
    u: Symmetric4 {
        a00: 1_200_000_000_000,
        a01: 184_862_104_738,
        a02: 321_070_168_483,
        a03: 0,
        a11: 1_200_000_000_000,
        a12: 0,
        a13: 108_560_800_510,
        a22: 1_200_000_000_000,
        a23: -221_878_679_298,
        a33: 1_200_000_000_000,
    },
    u_den: 1_000_000_000_000,
    a_num: 746_088_383,
    b_num: 723_526_378,
    skew_den: 1_000_000_000,
    t: ratio(1_333_333_333_333, 1_000_000_000_000),
    w: ratio(189_271, 100_000),
    rho: ratio(1_000_000_001, 1_000_000_000),
    margin: ratio(1, 2_000_000),
};

fn check_archived_objective(witness: Witness, v: Ratio, reduced: Ratio, threshold: Option<Ratio>) {
    let audit = verify_witness(witness).unwrap();
    assert_eq!(audit.v, v);
    assert_eq!(audit.objective.den % reduced.den, 0);
    assert_eq!(
        audit.objective.num,
        reduced.num * (audit.objective.den / reduced.den)
    );
    if let Some(upper) = threshold {
        assert!(audit.objective.num * upper.den < upper.num * audit.objective.den);
    }
}

#[test]
fn replays_all_archived_witnesses_and_exact_objectives() {
    check_archived_objective(
        BENCHMARK,
        ratio(9_470_947, 5_000_000),
        ratio(35_866_978_249_191, 156_250_000_000),
        None,
    );
    check_archived_objective(
        IMPROVEMENT,
        ratio(1_183_001_183, 625_000_000),
        ratio(559_794_760_305_200_511, 2_441_406_250_000_000),
        Some(ratio(2_293, 10)),
    );
    check_archived_objective(
        TIGHT,
        ratio(189_271_000_189_271, 100_000_000_000_000),
        ratio(
            14_329_404_554_905_893_099_576_488_559,
            62_500_000_000_000_000_000_000_000,
        ),
        Some(ratio(229_271, 1_000)),
    );
}

#[test]
fn reconstructs_both_full_pencils_with_dense_symmetric_storage() {
    let witness = Witness {
        u: Symmetric4 {
            a00: TIGHT.u.a00 + 30_000,
            a03: 31_000,
            a12: -17_000,
            ..TIGHT.u
        },
        ..TIGHT
    };
    // Independent Fraction evaluation of the original matrix products at W and V.
    let expected_w = Symmetric4 {
        a00: 284,
        a01: 6,
        a02: -37,
        a03: 153,
        a11: 130,
        a12: -44,
        a13: 5,
        a22: 228,
        a23: -33,
        a33: 257,
    };
    let expected_v = Symmetric4 {
        a33: 256,
        ..expected_w
    };
    assert_eq!(pencil_grid(witness, witness.w), expected_w);
    assert_eq!(
        pencil_grid(witness, upper_frequency(witness.w, witness.rho)),
        expected_v
    );
    assert!(verify_witness(witness).is_ok());
}

#[test]
fn rejects_strict_domain_boundaries_and_out_of_range_integers() {
    let invalid = [
        Witness {
            t: ratio(1, 1),
            ..TIGHT
        },
        Witness {
            t: ratio(4, 3),
            ..TIGHT
        },
        Witness {
            t: ratio(i128::MAX, 1),
            ..TIGHT
        },
        Witness {
            w: ratio(0, 1),
            ..TIGHT
        },
        Witness {
            w: ratio(1, 0),
            ..TIGHT
        },
        Witness {
            w: ratio(1, 1_000_001),
            ..TIGHT
        },
        Witness {
            rho: ratio(1, 1),
            ..TIGHT
        },
        Witness {
            rho: ratio(7, 5),
            ..TIGHT
        },
        Witness {
            margin: ratio(0, 1),
            ..TIGHT
        },
        Witness {
            margin: ratio(1, i128::MIN),
            ..TIGHT
        },
        Witness {
            skew_den: 0,
            ..TIGHT
        },
        Witness {
            a_num: i128::MIN,
            ..TIGHT
        },
        Witness {
            u: Symmetric4 {
                a12: i128::MAX,
                ..TIGHT.u
            },
            ..TIGHT
        },
    ];
    for witness in invalid {
        assert_eq!(verify_witness(witness), Err(WitnessError::Domain));
    }
}

#[test]
fn rejects_both_strict_storage_boundaries() {
    for numerator in [1, 4] {
        let boundary = Witness {
            u: Symmetric4 {
                a00: numerator,
                a01: 0,
                a02: 0,
                a03: 0,
                a11: numerator,
                a12: 0,
                a13: 0,
                a22: numerator,
                a23: 0,
                a33: numerator,
            },
            u_den: 2,
            ..TIGHT
        };
        assert_eq!(verify_witness(boundary), Err(WitnessError::Storage));
    }
}

#[test]
fn rejects_either_failing_pencil() {
    let bad_w = Witness {
        margin: ratio(1, 1_000),
        ..TIGHT
    };
    assert_eq!(verify_witness(bad_w), Err(WitnessError::PencilAtW));

    let bad_v = Witness {
        rho: ratio(10_001, 10_000),
        ..TIGHT
    };
    assert_eq!(verify_witness(bad_v), Err(WitnessError::PencilAtV));
}

#[test]
fn rejects_large_reconstructed_entries_before_determinants() {
    let t = ratio(TIGHT.t.den + 1, TIGHT.t.den);
    let max_u = 2 * TIGHT.u_den;
    let max_skew = 2 * TIGHT.skew_den;
    let capped = Witness {
        u: Symmetric4 {
            a00: -max_u,
            a01: -max_u,
            a02: -max_u,
            a03: -max_u,
            a11: -max_u,
            a12: max_u,
            a13: -max_u,
            a22: -max_u,
            a23: -max_u,
            a33: -max_u,
        },
        a_num: max_skew,
        b_num: max_skew,
        t,
        w: ratio(4_000_000, 1_000_000),
        rho: ratio(1_399_999_999, 1_000_000_000),
        ..TIGHT
    };
    assert_eq!(verify_witness(capped), Err(WitnessError::MatrixBound));
}

#[test]
fn floors_signed_terms_without_widening_the_numerator() {
    let d = 4 * 10_i128.pow(36);
    assert_eq!(floor_scaled(d - 1, d), SCALE - 1);
    assert_eq!(floor_scaled(-1, d), -1);
    assert_eq!(floor_scaled(1 - d, d), -SCALE);
    assert_eq!(floor_scaled(-d, d), -SCALE);
}

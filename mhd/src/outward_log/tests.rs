use super::{
    ARG_CAP, CUT_CAP, LogPrecision, OutwardLogError, PositiveRatio, SubshockCutOutcome,
    SubshockCutQuery,
    kernel::{
        div_pow2_scaled_round, u256_add, u256_cmp, u256_from_u64, u256_from_u128, u256_mul,
        u256_mul_shr_round, u256_shl_checked,
    },
    log_mean, log_ratio, verify_subshock_cut,
};
use crate::exact_limbs::u256_le;

#[test]
fn static_ln2_table_is_exact_one_ulp_and_encloses_independent_bits128_fixtures() {
    // Exact independent Bits128 floor of ln(2) * 2^128; right-shifting yields exact floors for Bits96 and Bits64.
    let ln2_floor_128: u128 = 0xb172_17f7_d1cf_79ab_c9e3_b398_03f2_f6af;
    for prec in [
        LogPrecision::Bits64,
        LogPrecision::Bits96,
        LogPrecision::Bits128,
    ] {
        let shift = 128 - prec.bits();
        let expected_lo = u256_from_u128(ln2_floor_128 >> shift);
        let expected_hi = u256_add(expected_lo, u256_from_u64(1)).expect("expected_hi");
        let (t_lo, t_hi) = prec.ln2_bounds();
        assert_eq!(t_lo, expected_lo);
        assert_eq!(t_hi, expected_hi);

        // ln(2) = ln(2 / 1) uses k = 1, n = 0; compare against ln(3 / 2) + ln(4 / 3).
        let br_2_1 = log_ratio(2, 1, prec).expect("ln(2/1)");
        assert!(!br_2_1.is_negative());
        assert_eq!(br_2_1.abs_lo(), expected_lo);
        assert_eq!(br_2_1.abs_hi(), expected_hi);

        let br_3_2 = log_ratio(3, 2, prec).expect("ln(3/2)");
        let br_4_3 = log_ratio(4, 3, prec).expect("ln(4/3)");
        let sum_lo = u256_add(br_3_2.abs_lo(), br_4_3.abs_lo()).expect("sum_lo");
        let sum_hi = u256_add(br_3_2.abs_hi(), br_4_3.abs_hi()).expect("sum_hi");
        assert!(u256_le(sum_lo, t_hi));
        assert!(u256_le(t_lo, sum_hi));
    }

    // Independently computed exact integer floor/ceil fixtures at Bits128 (units 2^-128).
    let log_fixtures = [
        (
            2_u64,
            1_u64,
            [0xc9e3_b398_03f2_f6af, 0xb172_17f7_d1cf_79ab, 0, 0],
            [0xc9e3_b398_03f2_f6b0, 0xb172_17f7_d1cf_79ab, 0, 0],
        ),
        (
            3_u64,
            2_u64,
            [0xda35_d9bd_0148_8606, 0x67cc_8fb2_fe61_2fca, 0, 0],
            [0xda35_d9bd_0148_8607, 0x67cc_8fb2_fe61_2fca, 0, 0],
        ),
        (
            5_u64,
            2_u64,
            [0x1593_f17e_0366_3b45, 0xea92_0787_0703_bd04, 0, 0],
            [0x1593_f17e_0366_3b46, 0xea92_0787_0703_bd04, 0, 0],
        ),
    ];
    for (a, b, exact_fl, exact_ce) in log_fixtures {
        let br = log_ratio(a, b, LogPrecision::Bits128).expect("Bits128 log_ratio");
        assert!(!br.is_negative());
        assert!(u256_le(br.abs_lo(), exact_fl));
        assert!(u256_le(exact_ce, br.abs_hi()));
    }
}

#[test]
fn log_ratio_encloses_antisymmetry_identities_and_extreme_ratios() {
    for prec in [
        LogPrecision::Bits64,
        LogPrecision::Bits96,
        LogPrecision::Bits128,
    ] {
        // Exact zero at a == b.
        let eq = log_ratio(123_456_789, 123_456_789, prec).expect("ln(1)");
        assert!(!eq.is_negative());
        assert_eq!(eq.abs_lo(), [0, 0, 0, 0]);
        assert_eq!(eq.abs_hi(), [0, 0, 0, 0]);

        // Antisymmetry: ln(a/b) and ln(b/a) have identical magnitude brackets and opposite signs.
        let pos = log_ratio(1_000_003, 250_123, prec).expect("pos");
        let neg = log_ratio(250_123, 1_000_003, prec).expect("neg");
        assert!(!pos.is_negative());
        assert!(neg.is_negative());
        assert_eq!(pos.abs_lo(), neg.abs_lo());
        assert_eq!(pos.abs_hi(), neg.abs_hi());
        assert!(u256_le(pos.abs_lo(), pos.abs_hi()));

        // Multiplicative additivity: ln(a/c) intersects ln(a/b) + ln(b/c).
        let ab = log_ratio(17, 7, prec).expect("ln(17/7)");
        let bc = log_ratio(7, 3, prec).expect("ln(7/3)");
        let ac = log_ratio(17, 3, prec).expect("ln(17/3)");
        let sum_lo = u256_add(ab.abs_lo(), bc.abs_lo()).expect("sum_lo");
        let sum_hi = u256_add(ab.abs_hi(), bc.abs_hi()).expect("sum_hi");
        assert!(u256_le(sum_lo, ac.abs_hi()));
        assert!(u256_le(ac.abs_lo(), sum_hi));

        // Maximum range reduction k = 61: ln((2^62 - 1) / 1) = 62*ln(2) - O(2^-62).
        // Strict < 62*ln(2) resolves at Bits96/Bits128; at Bits64 the 2^-62 gap is only 4 ULPs.
        let huge = log_ratio(ARG_CAP - 1, 1, prec).expect("ln(2^62 - 1)");
        assert!(!huge.is_negative());
        let (ln2_lo, ln2_hi) = prec.ln2_bounds();
        let lo_61 = u256_mul(ln2_lo, u256_from_u64(61)).expect("61*ln2_lo");
        let hi_62 = u256_mul(ln2_hi, u256_from_u64(62)).expect("62*ln2_hi");
        assert!(u256_cmp(huge.abs_lo(), lo_61) > 0);
        if prec.bits() >= 96 {
            assert!(u256_cmp(huge.abs_hi(), hi_62) < 0);
        } else {
            let hi_62_slack = u256_add(hi_62, u256_from_u64(512)).expect("hi_62 + slack");
            assert!(u256_le(huge.abs_hi(), hi_62_slack));
        }

        // Near-1 ratio near ARG_CAP: a = 2^61 + 1, b = 2^61 => ln(1 + 2^-61) ~ 2^-61.
        let near = log_ratio((1_u64 << 61) + 1, 1_u64 << 61, prec).expect("near 1");
        assert!(!near.is_negative());
        // Lower bound > 0 when p >= 64 (since 2^-61 = 8 ULPs at p = 64).
        assert!(u256_cmp(near.abs_lo(), [0, 0, 0, 0]) > 0);
        assert!(u256_le(near.abs_lo(), near.abs_hi()));
        let expected_hi = u256_shl_checked(u256_from_u64(1), prec.bits() - 61).expect("2^(p-61)");
        assert!(u256_le(near.abs_lo(), expected_hi));
    }
}

#[test]
fn log_mean_certifies_close_wide_equal_and_boundary_2x_branches_without_cancellation() {
    let pairs = [
        (1_u64, 1_u64),
        (10, 10),
        // Exact 2x boundary between close and wide branches.
        (2, 1),
        (200, 100),
        // Just inside close branch vs just inside wide branch.
        (199, 100),
        (201, 100),
        // Extreme close pair near 2^61 (would lose ~60 bits under naive (a-b)/ln(a/b)).
        ((1_u64 << 61) + 1, 1_u64 << 61),
        (ARG_CAP - 1, ARG_CAP - 2),
        // Extreme wide pair spanning 61 octaves.
        (ARG_CAP - 1, 1),
        // Reversed argument order verifies exact symmetry.
        (1, ARG_CAP - 1),
        (100, 201),
    ];

    for prec in [
        LogPrecision::Bits64,
        LogPrecision::Bits96,
        LogPrecision::Bits128,
    ] {
        for &(a, b) in &pairs {
            let br = log_mean(a, b, prec).expect("valid log_mean");
            let sym = log_mean(b, a, prec).expect("symmetric log_mean");
            assert_eq!(br, sym);
            assert!(u256_le(br.lo(), br.hi()));

            // Fundamental inequality: min(a, b) <= L(a, b) <= (a + b) / 2 <= max(a, b).
            let min_ab = a.min(b);
            let min_scaled = u256_shl_checked(u256_from_u64(min_ab), prec.bits()).expect("min");
            let am_scaled =
                u256_shl_checked(u256_from_u128((a as u128) + (b as u128)), prec.bits() - 1)
                    .expect("am");
            assert!(u256_le(min_scaled, br.hi()));
            assert!(u256_le(br.lo(), am_scaled));

            if a == b {
                assert_eq!(br.lo(), min_scaled);
                assert_eq!(br.hi(), min_scaled);
            } else {
                // Verify exact multiplicative consistency: L(a, b) * |ln(a/b)| == |a - b|.
                let lr = log_ratio(a, b, prec).expect("log_ratio");
                let diff_exact = u256_shl_checked(u256_from_u64(a.abs_diff(b)), 2 * prec.bits());
                if let Some(exact_2p) = diff_exact {
                    // When |a - b| * 2^(2p) fits in U256, check br.lo * lr.abs_lo <= diff*2^(2p) <= br.hi * lr.abs_hi.
                    if let (Some(prod_lo), Some(prod_hi)) = (
                        u256_mul(br.lo(), lr.abs_lo()),
                        u256_mul(br.hi(), lr.abs_hi()),
                    ) {
                        assert!(u256_le(prod_lo, exact_2p));
                        assert!(u256_le(exact_2p, prod_hi));
                    }
                }
            }
        }
    }

    // Independently computed exact integer floor/ceil fixtures at Bits128 on both sides of the
    // 2:1 close/wide boundary (199:100 close, 200:100 exact boundary, 201:100 wide, and 2^61+1:2^61).
    let mean_fixtures = [
        (
            199_u64,
            100_u64,
            [0xa495_424d_a119_fb19, 0xde00_778e_0c9c_9880, 0x8f, 0],
            [0xa495_424d_a119_fb1a, 0xde00_778e_0c9c_9880, 0x8f, 0],
        ),
        (
            200_u64,
            100_u64,
            [0xda3f_12d2_1ed8_daf7, 0x44fe_384f_f2b4_12ac, 0x90, 0],
            [0xda3f_12d2_1ed8_daf8, 0x44fe_384f_f2b4_12ac, 0x90, 0],
        ),
        (
            201_u64,
            100_u64,
            [0x4470_7c2c_b601_e591, 0xabd4_e3ab_3116_d072, 0x90, 0],
            [0x4470_7c2c_b601_e592, 0xabd4_e3ab_3116_d072, 0x90, 0],
        ),
        (
            (1_u64 << 61) + 1,
            1_u64 << 61,
            [
                0x5555_5555_5555_5557,
                0x7fff_ffff_ffff_ffff,
                0x2000_0000_0000_0000,
                0,
            ],
            [
                0x5555_5555_5555_5558,
                0x7fff_ffff_ffff_ffff,
                0x2000_0000_0000_0000,
                0,
            ],
        ),
    ];
    for (a, b, exact_fl, exact_ce) in mean_fixtures {
        let br = log_mean(a, b, LogPrecision::Bits128).expect("Bits128 log_mean");
        assert!(u256_le(br.lo(), exact_fl));
        assert!(u256_le(exact_ce, br.hi()));
    }

    // Explicitly verify relative accuracy on the extreme close pair (2^61 + 1, 2^61) at p = 128:
    // L(N + 1, N) ~ N = 2^61, so the close branch keeps relative width (hi - lo) / lo < 2^-120
    // (absolute width < 2^69 ULPs of 2^-128), avoiding the ~61-bit cancellation of (a - b) / ln(a / b).
    let extreme_close = log_mean((1_u64 << 61) + 1, 1_u64 << 61, LogPrecision::Bits128)
        .expect("extreme close log_mean");
    let max_abs_slack = u256_shl_checked(u256_from_u64(1), 69).expect("2^69 ULPs");
    let lo_plus_slack = u256_add(extreme_close.lo(), max_abs_slack).expect("lo + slack");
    assert!(
        u256_le(extreme_close.hi(), lo_plus_slack),
        "close branch must preserve >120 bits of relative precision without cancellation"
    );
}

#[test]
fn subshock_cut_certifies_refutes_inconclusive_and_widened_u64_ranges() {
    let unit = PositiveRatio { num: 1, den: 1 };
    let r2 = PositiveRatio { num: 2, den: 1 };

    // 1. 1 >= ln(2) ~ 0.6931 -> Certified.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_left: 0,
                q_right: 1,
                q_source: 0,
                flux_den: 1,
                mass_flux: unit,
                trace_temp: unit,
                compression: r2,
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Certified
    );

    // 2. 1/2 < ln(2) -> Refuted.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_left: 0,
                q_right: 1,
                q_source: 0,
                flux_den: 2,
                mass_flux: unit,
                trace_temp: unit,
                compression: r2,
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Refuted
    );

    // 3. Zero or negative net flux -> immediately Refuted.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_left: 5,
                q_right: 5,
                q_source: 0,
                flux_den: 1,
                mass_flux: unit,
                trace_temp: unit,
                compression: r2,
            },
            LogPrecision::Bits64,
        ),
        SubshockCutOutcome::Refuted
    );

    // 3b. Non-unit mass_flux = 3/2, trace_temp = 4/3, flux_den = 4, q_left = -1, q_right = 5, r = 2:
    //     m * ln(2) = 1.5 * ln(2) ~ 1.03972.
    //     With q_source = 0: net / (flux_den * T_*) = 6 / (16/3) = 9/8 = 1.125 > 1.03972 -> Certified.
    //     With q_source = 1: net / (flux_den * T_*) = 5 / (16/3) = 15/16 = 0.9375 < 1.03972 -> Refuted.
    //     Also flipping mass_flux to 1/1 or trace_temp to 1/1 flips q_source = 1 back to Certified.
    let rational_query = SubshockCutQuery {
        q_left: -1,
        q_right: 5,
        q_source: 0,
        flux_den: 4,
        mass_flux: PositiveRatio { num: 3, den: 2 },
        trace_temp: PositiveRatio { num: 4, den: 3 },
        compression: r2,
    };
    assert_eq!(
        verify_subshock_cut(rational_query, LogPrecision::Bits128),
        SubshockCutOutcome::Certified
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_source: 1,
                ..rational_query
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Refuted
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_source: 1,
                mass_flux: unit,
                ..rational_query
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Certified
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_source: 1,
                trace_temp: unit,
                ..rational_query
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Certified
    );

    // 4. Widened u64 range far past tier1.cpp's 2^20 cap (values ~ 2^36):
    //    net = 7 * 2^34, flux_den = 10 * 2^34 -> net / flux_den = 0.7 > ln(2) ~ 0.6931 -> Certified!
    //    net = 69 * 2^33, flux_den = 100 * 2^33 -> 0.69 < ln(2) -> Refuted!
    let big = 1_u64 << 34;
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_left: -(2 * big as i64),
                q_right: 6 * big as i64,
                q_source: big as i64,
                flux_den: 10 * big,
                mass_flux: PositiveRatio {
                    num: 3 * big,
                    den: 3 * big,
                },
                trace_temp: PositiveRatio {
                    num: 5 * big,
                    den: 5 * big,
                },
                compression: PositiveRatio {
                    num: 4 * big,
                    den: 2 * big,
                },
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Certified
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_left: 0,
                q_right: 69 * (1_i64 << 31),
                q_source: 0,
                flux_den: 100 * (1_u64 << 31),
                mass_flux: PositiveRatio {
                    num: 3 * big,
                    den: 3 * big,
                },
                trace_temp: PositiveRatio {
                    num: 5 * big,
                    den: 5 * big,
                },
                compression: PositiveRatio {
                    num: 4 * big,
                    den: 2 * big,
                },
            },
            LogPrecision::Bits128,
        ),
        SubshockCutOutcome::Refuted
    );

    // 5. Inconclusive at Bits64, decisively resolved on both sides at Bits96 and Bits128:
    //    Fixed convergents of ln(2) with q < CUT_CAP:
    //    - 6_847_196_937 / 9_878_417_065 < ln(2) (gap ~ 1.406e-21 < 2^-69) -> Refuted
    //    - 48_427_462_327 / 69_866_059_742 > ln(2) (gap ~ 4.273e-23 < 2^-74) -> Certified
    let tight_below = SubshockCutQuery {
        q_left: 0,
        q_right: 6_847_196_937,
        q_source: 0,
        flux_den: 9_878_417_065,
        mass_flux: unit,
        trace_temp: unit,
        compression: r2,
    };
    assert_eq!(
        verify_subshock_cut(tight_below, LogPrecision::Bits64),
        SubshockCutOutcome::Inconclusive
    );
    assert_eq!(
        verify_subshock_cut(tight_below, LogPrecision::Bits96),
        SubshockCutOutcome::Refuted
    );
    assert_eq!(
        verify_subshock_cut(tight_below, LogPrecision::Bits128),
        SubshockCutOutcome::Refuted
    );

    let tight_above = SubshockCutQuery {
        q_left: 0,
        q_right: 48_427_462_327,
        q_source: 0,
        flux_den: 69_866_059_742,
        mass_flux: unit,
        trace_temp: unit,
        compression: r2,
    };
    assert_eq!(
        verify_subshock_cut(tight_above, LogPrecision::Bits64),
        SubshockCutOutcome::Inconclusive
    );
    assert_eq!(
        verify_subshock_cut(tight_above, LogPrecision::Bits96),
        SubshockCutOutcome::Certified
    );
    assert_eq!(
        verify_subshock_cut(tight_above, LogPrecision::Bits128),
        SubshockCutOutcome::Certified
    );
}

#[test]
fn outward_log_and_subshock_cut_fail_closed_on_invalid_domains_and_overflow() {
    assert_eq!(
        log_ratio(0, 1, LogPrecision::Bits64),
        Err(OutwardLogError::Domain)
    );
    assert_eq!(
        log_ratio(1, 0, LogPrecision::Bits64),
        Err(OutwardLogError::Domain)
    );
    assert_eq!(
        log_ratio(ARG_CAP, 1, LogPrecision::Bits64),
        Err(OutwardLogError::Domain)
    );
    assert_eq!(
        log_mean(0, 5, LogPrecision::Bits96),
        Err(OutwardLogError::Domain)
    );
    assert_eq!(
        log_mean(5, ARG_CAP, LogPrecision::Bits128),
        Err(OutwardLogError::Domain)
    );

    // Restoring division fail-closed checks: divide by zero and quotient overflow.
    assert_eq!(
        div_pow2_scaled_round(u256_from_u64(1), 0, [0, 0, 0, 0], false),
        None
    );
    assert_eq!(
        div_pow2_scaled_round(u256_from_u64(1), 256, u256_from_u64(1), false),
        None
    );
    assert_eq!(
        div_pow2_scaled_round(u256_from_u64(7), 0, u256_from_u64(3), false),
        Some(u256_from_u64(2))
    );
    assert_eq!(
        div_pow2_scaled_round(u256_from_u64(7), 0, u256_from_u64(3), true),
        Some(u256_from_u64(3))
    );
    assert_eq!(
        div_pow2_scaled_round(u256_from_u64(6), 0, u256_from_u64(3), true),
        Some(u256_from_u64(2))
    );
    // Full-width 5th-remainder-limb division: (2^255 << 1) / (2^255 + 1) = 2^256 / (2^255 + 1),
    // which requires rem[4] == 1 before subtracting den; floor = 1, ceil = 2.
    let two_255 = [0, 0, 0, 1_u64 << 63];
    let two_255_plus_1 = [1, 0, 0, 1_u64 << 63];
    assert_eq!(
        div_pow2_scaled_round(two_255, 1, two_255_plus_1, false),
        Some(u256_from_u64(1))
    );
    assert_eq!(
        div_pow2_scaled_round(two_255, 1, two_255_plus_1, true),
        Some(u256_from_u64(2))
    );
    assert_eq!(
        div_pow2_scaled_round(two_255, 1, two_255, false),
        Some(u256_from_u64(2))
    );
    assert_eq!(
        div_pow2_scaled_round(two_255, 1, two_255, true),
        Some(u256_from_u64(2))
    );

    // u256_mul_shr_round overflow detection for both word-aligned (p = 64, 128) and unaligned (p = 96) shifts.
    let bit192 = [0, 0, 0, 1]; // 2^192
    let bit128 = [0, 0, 1, 0]; // 2^128
    // 2^192 * 2^128 = 2^320; shifting by 64 leaves 2^256 (overflow in wide[5] with bits == 0).
    assert_eq!(u256_mul_shr_round(bit192, bit128, 64, false), None);
    // Shifting by 65 leaves 2^255 (fits exactly in U256).
    assert_eq!(
        u256_mul_shr_round(bit192, bit128, 65, false),
        Some([0, 0, 0, 1_u64 << 63])
    );
    // 2^192 * 2^192 = 2^384; shifting by 128 leaves 2^256 (overflow in wide[6] with bits == 0).
    assert_eq!(u256_mul_shr_round(bit192, bit192, 128, false), None);
    // 2^192 * 2^160 = 2^352; shifting by 96 leaves 2^256 (overflow with bits == 32).
    assert_eq!(
        u256_mul_shr_round(bit192, [0, 0, 1_u64 << 32, 0], 96, false),
        None
    );
    // Sticky rounding check: (3 * 2^64 + 1) * 1 >> 64 -> floor 3, ceil 4.
    assert_eq!(
        u256_mul_shr_round([1, 3, 0, 0], u256_from_u64(1), 64, false),
        Some(u256_from_u64(3))
    );
    assert_eq!(
        u256_mul_shr_round([1, 3, 0, 0], u256_from_u64(1), 64, true),
        Some(u256_from_u64(4))
    );
    // Unrestricted large shifts (including p = 512, 4_194_304, u32::MAX) avoid usize truncation.
    for large_p in [512_u32, 4_194_304, u32::MAX] {
        assert_eq!(
            u256_mul_shr_round(u256_from_u64(7), u256_from_u64(11), large_p, false),
            Some([0, 0, 0, 0])
        );
        assert_eq!(
            u256_mul_shr_round(u256_from_u64(7), u256_from_u64(11), large_p, true),
            Some(u256_from_u64(1))
        );
        assert_eq!(
            u256_mul_shr_round([0, 0, 0, 0], u256_from_u64(11), large_p, true),
            Some([0, 0, 0, 0])
        );
    }

    let base = SubshockCutQuery {
        q_left: 0,
        q_right: 1,
        q_source: 0,
        flux_den: 1,
        mass_flux: PositiveRatio { num: 1, den: 1 },
        trace_temp: PositiveRatio { num: 1, den: 1 },
        compression: PositiveRatio { num: 2, den: 1 },
    };
    // Compression r <= 1 rejected as Invalid.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                compression: PositiveRatio { num: 2, den: 2 },
                ..base
            },
            LogPrecision::Bits64
        ),
        SubshockCutOutcome::Invalid
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                compression: PositiveRatio { num: 1, den: 2 },
                ..base
            },
            LogPrecision::Bits64
        ),
        SubshockCutOutcome::Invalid
    );
    // Zero temperature numerator rejected as Invalid.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                trace_temp: PositiveRatio { num: 0, den: 1 },
                ..base
            },
            LogPrecision::Bits64
        ),
        SubshockCutOutcome::Invalid
    );
    // Exceeding CUT_CAP rejected as Invalid.
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                q_right: CUT_CAP as i64,
                ..base
            },
            LogPrecision::Bits64
        ),
        SubshockCutOutcome::Invalid
    );
    assert_eq!(
        verify_subshock_cut(
            SubshockCutQuery {
                flux_den: CUT_CAP,
                ..base
            },
            LogPrecision::Bits64
        ),
        SubshockCutOutcome::Invalid
    );
}

use super::*;

#[test]
fn outward_dyadic_bracket_accepts_tight_and_rejects_loose_or_invalid() {
    // 1/3 at F = 10: 1024 / 3 = 341.333..., so floor = 341, ceil = 342.
    let num = [1u64, 0, 0, 0];
    let den = [3u64, 0, 0, 0];
    assert_eq!(
        check_outward_dyadic_bracket(num, den, 10, [341, 0, 0, 0], [342, 0, 0, 0]),
        HomStatus::Ok
    );
    // Exact dyadic 3/4 at F = 2 -> 3, floor = ceil = 3 passes.
    assert_eq!(
        check_outward_dyadic_bracket([3, 0, 0, 0], [4, 0, 0, 0], 2, [3, 0, 0, 0], [3, 0, 0, 0]),
        HomStatus::Ok
    );
    // Loose bracket (width 2) rejected.
    assert_eq!(
        check_outward_dyadic_bracket(num, den, 10, [341, 0, 0, 0], [343, 0, 0, 0]),
        HomStatus::BracketFailed
    );
    // Zero denominator refused as InvalidScale.
    assert_eq!(
        check_outward_dyadic_bracket(num, [0, 0, 0, 0], 10, [0, 0, 0, 0], [0, 0, 0, 0]),
        HomStatus::InvalidScale
    );
}

#[test]
fn dual_price_bound_fuses_per_mode_caps_and_global_radius() {
    // f = [10, 4, 1], caps a = [2, 5, 100], tail_sup = 2, global r = 3, price y = 3.
    // Bound = 3*3 + (10-3)*2 + (4-3)*5 + 0 = 9 + 14 + 5 = 28.
    let f = [[10, 0, 0, 0], [4, 0, 0, 0], [1, 0, 0, 0]];
    let a = [[2, 0, 0, 0], [5, 0, 0, 0], [100, 0, 0, 0]];
    assert_eq!(
        check_dual_price_bound(
            [3, 0, 0, 0],
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            &f,
            &a,
            u512_from_u64(28)
        ),
        HomStatus::Ok
    );
    assert_eq!(
        check_dual_price_bound(
            [3, 0, 0, 0],
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            &f,
            &a,
            u512_from_u64(27)
        ),
        HomStatus::BracketFailed
    );
    // Price below tail supremum rejected.
    assert_eq!(
        check_dual_price_bound(
            [1, 0, 0, 0],
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            &f,
            &a,
            u512_from_u64(1000)
        ),
        HomStatus::BracketFailed
    );
    // Over-tolerance initial product y * r = 1 > tol = 0 fails immediately with BracketFailed.
    assert_eq!(
        check_dual_price_bound(
            [1, 0, 0, 0],
            [0, 0, 0, 0],
            [1, 0, 0, 0],
            &f,
            &a,
            u512_from_u64(0)
        ),
        HomStatus::BracketFailed
    );
    // Overflowing nonnegative sum proves exact total >= 2^512 > tol_scaled (even for U512::MAX),
    // so it must report BracketFailed rather than WidthLimit.
    let max_u256 = [u64::MAX; 4];
    let max_u512 = U512 {
        limbs: [u64::MAX; 8],
    };
    assert_eq!(
        check_dual_price_bound(
            [0, 0, 0, 0],
            [0, 0, 0, 0],
            [0, 0, 0, 0],
            &[max_u256, max_u256],
            &[max_u256, max_u256],
            max_u512,
        ),
        HomStatus::BracketFailed
    );
}

#[test]
fn signed_outward_dyadic_bracket_and_relative_gap_checks() {
    // -7 / 3 at F = 4: 2^4 * (-7/3) = -112 / 3 = -37.333... => floor = -38, ceil = -37.
    assert_eq!(
        check_signed_outward_dyadic_bracket(
            i256_from_i64(-7),
            [3, 0, 0, 0],
            4,
            i256_from_i64(-38),
            i256_from_i64(-37),
        ),
        HomStatus::Ok
    );
    // Too tight on negative side (-37 * 3 = -111 > -112) must fail.
    assert_eq!(
        check_signed_outward_dyadic_bracket(
            i256_from_i64(-7),
            [3, 0, 0, 0],
            4,
            i256_from_i64(-37),
            i256_from_i64(-36),
        ),
        HomStatus::BracketFailed
    );
    // Width > 1 fails.
    assert_eq!(
        check_signed_outward_dyadic_bracket(
            i256_from_i64(-7),
            [3, 0, 0, 0],
            4,
            i256_from_i64(-39),
            i256_from_i64(-37),
        ),
        HomStatus::BracketFailed
    );

    // Relative gap check: L = 1000, U = 1001 => (U - L)/L = 1/1000 <= 1/1000.
    assert_eq!(
        check_relative_gap_le(
            i256_from_i64(1000),
            i256_from_i64(1001),
            [1, 0, 0, 0],
            [1000, 0, 0, 0]
        ),
        HomStatus::Ok
    );
    assert_eq!(
        check_relative_gap_le(
            i256_from_i64(1000),
            i256_from_i64(1002),
            [1, 0, 0, 0],
            [1000, 0, 0, 0]
        ),
        HomStatus::BracketFailed
    );
    // Zero or negative lower bound is rejected (`SignFailed`).
    assert_eq!(
        check_relative_gap_le(
            i256_from_i64(0),
            i256_from_i64(1),
            [1, 0, 0, 0],
            [1000, 0, 0, 0]
        ),
        HomStatus::SignFailed
    );
}

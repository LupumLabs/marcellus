use super::*;

#[test]
fn signed_energy_terms_replay_on_an_anisotropic_grid() {
    // base = -1, with aligned spacings (2, 3, 5) and axis a = 1.
    let weights = AxisWeights {
        one: 2,
        volume_squared: volume_squared(2, 3, 5),
        dt: 3,
        ohmic_scale: ohmic_scale(2, 3, 1),
        h_a_squared: square(3),
        h_j_squared: square(5),
        h_k_squared: square(2),
    };
    let terms = AxisTerms {
        before: 5,
        after: -2_i128 as u128,
        signed_curl: (-6_i128 as u128, 2, -5_i128 as u128, 8),
        backward_j_bk: backward_jump(7, -1_i128 as u128, 0, 1),
        backward_k_bj: backward_jump(1, -2_i128 as u128, 2, 3),
    };
    // The exact Hodge and Ohmic terms are -826200 and 1560600.
    assert_eq!(axis_residue(weights, terms), 734_400);
}

#[test]
fn replay_rejects_a_nonzero_multiple_of_the_modulus() {
    // 2 * B * (D + dt * C) = 2^128, so the modular result wraps to zero.
    let weights = AxisWeights {
        one: 1,
        volume_squared: 1,
        dt: 1,
        ohmic_scale: 0,
        h_a_squared: 1,
        h_j_squared: 1,
        h_k_squared: 1,
    };
    let terms = AxisTerms {
        before: 0,
        after: 1_u128 << 63,
        signed_curl: (0, 1_u128 << 63, 0, 0),
        backward_j_bk: 0,
        backward_k_bj: 0,
    };
    let residue = add_residue(0, axis_residue(weights, terms));
    assert_eq!(residue, 0);
    // The physical defect is 2^126 and h0 = h1 = h2 = 1.
    assert!(!accept(residue, 0, 127, 1, 1, 1));
}

#[test]
fn acceptance_checks_signed_residue_and_strict_magnitude() {
    // The scaled strict exponent is exactly 128 in the first check.
    let cancelled = add_residue(u128::MAX, 1);
    assert!(accept(cancelled, -10, 16, 0, 0, 0));
    assert!(!accept(cancelled, -10, 17, 0, 0, 0));
    assert!(!accept(u128::MAX, -10, 16, 0, 0, 0));
    assert!(!accept(1, -10, 16, 0, 0, 0));
    assert!(!accept(0, 1, 0, 0, 0, 0));

    assert!(bound_fits(0, i32::MAX, i32::MIN, i32::MIN, i32::MIN));
    assert!(!bound_fits(
        i32::MIN,
        i32::MIN,
        i32::MIN,
        i32::MIN,
        i32::MIN
    ));
}

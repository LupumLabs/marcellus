use navier::reference::{Register, square::square99};
use num_bigint::{BigInt, Sign};
use proptest::prelude::*;

fn integer_from_limbs(limbs: &[u64]) -> BigInt {
    let bytes = limbs
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect::<Vec<_>>();
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}

fn assert_square_matches_oracle(limbs: [u64; 99]) {
    let input = Register::from_limbs(limbs);
    let original = *input.limbs();
    let value = integer_from_limbs(&original);
    let expected = &value * &value;
    let output = square99(&input);

    assert_eq!(
        (input.limbs(), integer_from_limbs(output.limbs())),
        (&original, expected),
        "square99 must preserve its input and return its full exact square"
    );
}

#[test]
fn zero_and_unit_have_their_exact_squares() {
    assert_square_matches_oracle([0; 99]);

    let mut one = [0; 99];
    one[0] = 1;
    assert_square_matches_oracle(one);
}

#[test]
fn all_maximum_limbs_reach_the_top_output_limb() {
    let input = Register::from_limbs([u64::MAX; 99]);
    let original = *input.limbs();
    let value = integer_from_limbs(&original);
    let expected = &value * &value;
    let output = square99(&input);

    assert_eq!(
        (
            input.limbs(),
            integer_from_limbs(output.limbs()),
            output.limbs()[197],
        ),
        (&original, expected, u64::MAX),
        "the maximal input must square exactly through output limb 197"
    );
}

#[test]
fn isolated_values_cover_every_input_limb() {
    for index in 0..99 {
        for value in [1, 1_u64 << 63, u64::MAX] {
            let mut limbs = [0; 99];
            limbs[index] = value;
            assert_square_matches_oracle(limbs);
        }
    }
}

#[test]
fn carry_prefixes_are_squared_exactly() {
    for prefix_len in [1, 2, 7, 31, 63, 98] {
        let mut limbs = [0; 99];
        limbs[..prefix_len].fill(u64::MAX);
        limbs[prefix_len] = 1;
        assert_square_matches_oracle(limbs);
    }
}

#[test]
fn alternating_bit_maximum_and_zero_patterns_are_squared_exactly() {
    let mut even_max = [0; 99];
    let mut odd_max = [0; 99];
    let mut alternating_bits = [0; 99];
    let mut inverse_alternating_bits = [0; 99];

    for index in 0..99 {
        if index % 2 == 0 {
            even_max[index] = u64::MAX;
            alternating_bits[index] = 0xaaaa_aaaa_aaaa_aaaa;
            inverse_alternating_bits[index] = 0x5555_5555_5555_5555;
        } else {
            odd_max[index] = u64::MAX;
            alternating_bits[index] = 0x5555_5555_5555_5555;
            inverse_alternating_bits[index] = 0xaaaa_aaaa_aaaa_aaaa;
        }
    }

    for limbs in [
        even_max,
        odd_max,
        alternating_bits,
        inverse_alternating_bits,
    ] {
        assert_square_matches_oracle(limbs);
    }
}

#[test]
fn separated_low_and_high_limbs_are_squared_exactly() {
    for endpoint_value in [1, u64::MAX] {
        let mut limbs = [0; 99];
        limbs[0] = endpoint_value;
        limbs[98] = endpoint_value;
        assert_square_matches_oracle(limbs);
    }
}

fn deterministic_full_width_limbs(mut state: u64) -> [u64; 99] {
    let mut limbs = [0; 99];
    for limb in &mut limbs {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut word = state;
        word = (word ^ (word >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        word = (word ^ (word >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        *limb = word ^ (word >> 31);
    }
    limbs
}

#[test]
fn deterministic_full_width_vectors_match_the_bigint_oracle() {
    for seed in [0, 1, 0x0123_4567_89ab_cdef, u64::MAX] {
        assert_square_matches_oracle(deterministic_full_width_limbs(seed));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn fixed_width_arbitrary_inputs_match_the_bigint_oracle(limbs in any::<[u64; 99]>()) {
        let input = Register::from_limbs(limbs);
        let original = *input.limbs();
        let value = integer_from_limbs(&original);
        let expected = &value * &value;
        let output = square99(&input);

        prop_assert_eq!(
            (input.limbs(), integer_from_limbs(output.limbs())),
            (&original, expected),
            "square99 must preserve its input and return its full exact square"
        );
    }
}

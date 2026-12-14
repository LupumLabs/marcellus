use navier::reference::operations::FiniteBinary64;
use navier::reference::transport::{FaceOverflow, face};
use proptest::prelude::*;

fn reference(words: [u64; 6]) -> Result<[u64; 3], FaceOverflow> {
    let [right_rate, left_rate, left_value, right_value, left, right] =
        words.map(|word| FiniteBinary64::from_bits(word).unwrap());
    face(right_rate, left_rate, left_value, right_value, left, right).map(|update| {
        [
            update.flux().to_bits(),
            update.left().to_bits(),
            update.right().to_bits(),
        ]
    })
}

fn native(words: [u64; 6]) -> Result<[u64; 3], FaceOverflow> {
    let [right_rate, left_rate, left_value, right_value, left, right] = words.map(f64::from_bits);
    let right_product = right_rate * left_value;
    if !right_product.is_finite() {
        return Err(FaceOverflow::RightProduct);
    }
    let left_product = left_rate * right_value;
    if !left_product.is_finite() {
        return Err(FaceOverflow::LeftProduct);
    }
    let flux = right_product - left_product;
    if !flux.is_finite() {
        return Err(FaceOverflow::Flux);
    }
    let left = left - flux;
    if !left.is_finite() {
        return Err(FaceOverflow::LeftAccumulator);
    }
    let right = right + flux;
    if !right.is_finite() {
        return Err(FaceOverflow::RightAccumulator);
    }
    Ok([flux.to_bits(), left.to_bits(), right.to_bits()])
}

#[test]
fn products_round_before_the_shared_flux() {
    let epsilon = 2.0_f64.powi(-27);
    let words = [1.0 + epsilon, 1.0, 1.0 - epsilon, 1.0, 0.0, 0.0].map(f64::to_bits);
    assert_eq!(reference(words), Ok([0, 0, 0]));
    assert_ne!((1.0 + epsilon).mul_add(1.0 - epsilon, -1.0), 0.0);
}

#[test]
fn accumulation_uses_the_rounded_flux_without_reassociation() {
    let small = 2.0_f64.powi(-54);
    let words = [1.0, small, 1.0, 1.0, 1.0, 0.0].map(f64::to_bits);
    assert_eq!(
        reference(words),
        Ok([1.0_f64.to_bits(), 0, 1.0_f64.to_bits()])
    );
    assert_ne!((1.0 - 1.0) + small, 0.0);
}

#[test]
fn signed_zero_survives_each_rounded_operation() {
    let words = [-0.0, 0.0, 1.0, 1.0, -0.0, -0.0].map(f64::to_bits);
    assert_eq!(
        reference(words),
        Ok([(-0.0_f64).to_bits(), 0, (-0.0_f64).to_bits()])
    );
    for signs in 0_u8..64 {
        let words = std::array::from_fn(|i| u64::from((signs >> i) & 1) << 63);
        assert_eq!(reference(words), native(words));
    }
}

#[test]
fn first_overflow_prevents_a_partial_update() {
    let max = f64::MAX;
    for (values, expected) in [
        ([max, max, 2.0, 2.0, 0.0, 0.0], FaceOverflow::RightProduct),
        ([0.0, max, 0.0, 2.0, 0.0, 0.0], FaceOverflow::LeftProduct),
        ([max, max, 1.0, -1.0, 0.0, 0.0], FaceOverflow::Flux),
        (
            [max, 0.0, 1.0, 0.0, -max, max],
            FaceOverflow::LeftAccumulator,
        ),
        (
            [max, 0.0, 1.0, 0.0, max, max],
            FaceOverflow::RightAccumulator,
        ),
    ] {
        let words = values.map(f64::to_bits);
        assert_eq!(reference(words), Err(expected));
        assert_eq!(reference(words), native(words));
    }
}

#[test]
fn tiny_flux_is_reused_in_both_accumulators() {
    let words = [1.0_f64.to_bits(), 0, 1, 0, 1, 1];
    assert_eq!(reference(words), Ok([1, 0, 2]));
}

#[test]
fn shared_flux_does_not_imply_exact_inventory_conservation() {
    let large = 2.0_f64.powi(54);
    let words = [1.0, 0.0, 1.0, 0.0, 1.0, large].map(f64::to_bits);
    assert_eq!(
        reference(words),
        Ok([1.0_f64.to_bits(), 0, large.to_bits()])
    );
    // The left cell loses one while the right update rounds back to its input.
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    #[test]
    fn face_matches_sequential_native_operations(
        words in prop::array::uniform6(any::<u64>().prop_filter(
            "finite operand", |word| f64::from_bits(*word).is_finite())),
    ) {
        prop_assert_eq!(reference(words), native(words));
    }
}

//! Wire fixtures for helena 0.1 tensors. Their f32 payload is in native byte order.

use helena::Tensor;
use proptest::prelude::*;

#[test]
fn legacy_json_preserves_shape_and_bits() {
    let tensor = Tensor::new([1, 2], vec![1.0, -0.0]).unwrap();
    let json = if cfg!(target_endian = "little") {
        r#"{"bytes":[0,0,128,63,0,0,0,128],"shape":[1,2],"dtype":"F32"}"#
    } else {
        r#"{"bytes":[63,128,0,0,128,0,0,0],"shape":[1,2],"dtype":"F32"}"#
    };
    assert_eq!(serde_json::to_string(&tensor).unwrap(), json);
    let decoded = serde_json::from_str::<Tensor>(json).unwrap();
    assert_eq!(decoded.shape(), &[1, 2]);
    assert_eq!(decoded.data()[0].to_bits(), 1.0f32.to_bits());
    assert_eq!(decoded.data()[1].to_bits(), (-0.0f32).to_bits());
}

#[test]
fn legacy_binary_uses_a_byte_string_and_an_ordered_shape() {
    let tensor = Tensor::new([1, 2], vec![1.0, -0.0]).unwrap();
    let mut legacy = b"\xa3ebytes\x48".to_vec();
    legacy.extend(1.0f32.to_ne_bytes());
    legacy.extend((-0.0f32).to_ne_bytes());
    legacy.extend(b"eshape\x82\x01\x02edtypecF32");

    let mut encoded = Vec::new();
    ciborium::into_writer(&tensor, &mut encoded).unwrap();
    assert_eq!(encoded, legacy);
    let decoded: Tensor = ciborium::from_reader(legacy.as_slice()).unwrap();
    assert_eq!(decoded, tensor);
    assert!(decoded.data()[1].is_sign_negative());
}

#[test]
fn malformed_records_fail_before_decoding() {
    let overflow = [usize::MAX, 2];
    let invalid = [
        serde_json::json!({"bytes": [0, 0, 0], "shape": [1], "dtype": "F32"}),
        serde_json::json!({"bytes": [0, 0, 0, 0, 0], "shape": [1], "dtype": "F32"}),
        serde_json::json!({"bytes": [], "shape": overflow, "dtype": "F32"}),
        serde_json::json!({"bytes": [], "shape": [usize::MAX], "dtype": "F32"}),
        serde_json::json!({"bytes": [], "shape": [], "dtype": "F32"}),
        serde_json::json!({"bytes": [0, 0, 0, 0], "shape": [0], "dtype": "F32"}),
        serde_json::json!({"bytes": [0, 0, 0, 0], "shape": [1], "dtype": "I32"}),
        serde_json::json!({"bytes": [0, 0, 0, 0, 0, 0, 0, 0], "shape": [1], "dtype": "F64"}),
    ];
    for record in invalid {
        assert!(serde_json::from_value::<Tensor>(record).is_err());
    }
}

#[test]
fn scalar_and_empty_axes_remain_distinct() {
    for tensor in [
        Tensor::new([], [2.0]).unwrap(),
        Tensor::new([0, 3], []).unwrap(),
        Tensor::new([2, 0], []).unwrap(),
    ] {
        let encoded = serde_json::to_vec(&tensor).unwrap();
        let decoded: Tensor = serde_json::from_slice(&encoded).unwrap();
        assert_eq!(decoded, tensor);
    }
}

proptest! {
    #[test]
    fn native_f32_bits_survive_round_trip(bits in prop::collection::vec(any::<u32>(), 0..64)) {
        let values: Vec<_> = bits.iter().copied().map(f32::from_bits).collect();
        let tensor = Tensor::new([bits.len(), 1], values).unwrap();
        let json = serde_json::to_vec(&tensor).unwrap();
        let decoded: Tensor = serde_json::from_slice(&json).unwrap();
        prop_assert_eq!(decoded.shape(), &[bits.len(), 1]);
        let decoded_bits: Vec<_> = decoded.into_values().into_iter().map(f32::to_bits).collect();
        prop_assert_eq!(decoded_bits, bits);
    }

    #[test]
    fn wire_byte_count_must_match_the_checked_shape(
        shape in prop::collection::vec(prop_oneof![0..8usize, Just(usize::MAX)], 0..6),
        bytes in prop::collection::vec(any::<u8>(), 0..68),
    ) {
        let expected = shape.iter().try_fold(1usize, |n, &d| n.checked_mul(d))
            .and_then(|n| n.checked_mul(4));
        let record = serde_json::json!({"bytes": bytes, "shape": shape, "dtype": "F32"});
        prop_assert_eq!(serde_json::from_value::<Tensor>(record).is_ok(), expected == Some(bytes.len()));
    }
}

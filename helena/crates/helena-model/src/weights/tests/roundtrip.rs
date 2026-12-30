use super::*;

#[test]
fn round_trip_preserves_forward() {
    let original = skeleton(3, 5, 2);
    let x = input(4, 3);
    let expected = original.forward(x.clone()).unwrap().into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.hel");
    save_weights(&original, &path).unwrap();

    let restored = load_weights(skeleton(3, 5, 2), &path).unwrap();
    restored
        .forward(x)
        .unwrap()
        .into_data()
        .assert_eq(&expected, true);
}

#[test]
fn round_trip_preserves_nested_module_forward() {
    let device = crate::cpu_device();
    device.seed(5);
    let original = Composite::new(4, 3, &device);
    let x = input(2, 4);
    let expected = original.forward(x.clone()).into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("composite.hel");
    save_weights(&original, &path).unwrap();

    device.seed(99);
    let restored = load_weights(Composite::new(4, 3, &device), &path).unwrap();
    restored.forward(x).into_data().assert_eq(&expected, true);
}

fn column_major_linear() -> Linear {
    LinearConfig::new(2, 3)
        .with_layout(burn::nn::LinearLayout::Col)
        .with_bias(false)
        .init(&crate::cpu_device())
}

#[test]
fn column_major_save_uses_realized_dimensions() {
    let model = column_major_linear();
    assert!(!model.weight.is_initialized());
    let blob = encode(&model).unwrap();
    assert_eq!(encode(&model).unwrap(), blob);
    let row = LinearConfig::new(2, 3)
        .with_bias(false)
        .init(&crate::cpu_device());
    let restored = load_weights_from_bytes(row, &blob).unwrap();
    let x = input(4, 2);
    restored
        .forward(x.clone())
        .into_data()
        .assert_eq(&model.forward(x).into_data(), true);
}

#[test]
fn column_major_load_checks_realized_dimensions() {
    let model = column_major_linear();
    let x = input(4, 2);
    let expected = model.forward(x.clone()).into_data();
    let blob = encode(&model).unwrap();
    let fresh = column_major_linear();
    assert!(!fresh.weight.is_initialized());
    let restored = load_weights_from_bytes(fresh, &blob).unwrap();
    restored.forward(x).into_data().assert_eq(&expected, true);
    assert_eq!(encode(&restored).unwrap(), blob);
}

#[test]
fn column_major_load_rejects_wrong_realized_dimensions() {
    // A [3, 2] record matches the lazy shape, but the logical weight is [2, 3].
    let wrong = LinearConfig::new(3, 2)
        .with_bias(false)
        .init(&crate::cpu_device());
    let result = load_weights_from_bytes(column_major_linear(), &encode(&wrong).unwrap());
    assert!(matches!(result, Err(Error::Checkpoint(msg)) if msg.contains("dims")));
}

#[test]
fn round_trip_preserves_a_frozen_parameter() {
    let device = crate::cpu_device().autodiff();
    let original = FrozenMarker::new([1.0, 2.0], &device);
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("marker.hel");
    save_weights(&original, &path).unwrap();

    let skeleton = FrozenMarker::new([0.0, 0.0], &device);
    let expected_id = skeleton.value.id;
    let restored = load_weights(skeleton, &path).unwrap();
    assert_eq!(restored.value.id, expected_id);
    assert!(!restored.value.is_require_grad());
    assert_eq!(
        restored
            .value
            .val()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        vec![1.0, 2.0]
    );
}

#[test]
fn reload_preserves_training_policy_on_a_plain_device() {
    let device = crate::cpu_device();
    let model = Composite::new(4, 3, &device);
    let blob = encode(&model).unwrap();
    let restored = load_weights_from_bytes(model, &blob).unwrap();
    assert!(!restored.linear.weight.is_require_grad());
    assert!(restored.train().linear.weight.is_require_grad());

    let frozen = FrozenMarker::new([1.0, 2.0], &device);
    let blob = encode(&frozen).unwrap();
    let restored = load_weights_from_bytes(frozen, &blob).unwrap();
    assert!(!restored.train().value.is_require_grad());
}

#[test]
fn helw_v2_linear_order_and_forward_are_stable_across_burn_versions() {
    use super::super::format::write_record;
    // Burn 0.21 stored each linear layer as [input, output] then bias.
    let mut blob = b"HELW\x00\x02".to_vec();
    blob.extend_from_slice(&4_u64.to_le_bytes());
    write_record(&mut blob, "0", &[1, 2], &[2.0, -3.0]);
    write_record(&mut blob, "1", &[2], &[1.0, 2.0]);
    write_record(&mut blob, "2", &[2, 1], &[3.0, 4.0]);
    write_record(&mut blob, "3", &[1], &[5.0]);
    assert_eq!(
        helena::Fingerprint::of(&blob).unwrap().to_string(),
        "sha256:11b8b4d275192e63a856e426acf9f8d0d892f261dadfcbd42b798045d3b9fcc8"
    );
    for device in [crate::cpu_device(), crate::cpu_device().autodiff()] {
        let model = MlpConfig::new(1, 2, 1).init(&device);
        let restored = load_weights_from_bytes(model, &blob).unwrap();
        let x = Tensor::from_data([[2.0_f32], [-1.0]], &device);
        let y = restored
            .forward(x)
            .unwrap()
            .into_data()
            .try_into_vec::<f32>()
            .unwrap();
        assert_eq!(y, [20.0, 25.0]);
        assert_eq!(encode(&restored).unwrap(), blob);
    }
}

#[test]
fn helw_v2_vae_record_order_preserves_encoder_and_decoder_outputs() {
    use super::super::format::write_record;
    use crate::vae::{
        DecoderConfig, DecoderStageConfig, EncoderConfig, EncoderStageConfig, VaeParams,
    };

    fn assert_frames(actual: Tensor<3>, expected: &[f32]) {
        assert_eq!(actual.dims(), [1, 1, expected.len()]);
        let frames = actual.into_data().try_into_vec::<f32>().unwrap();
        for (value, target) in frames.iter().zip(expected) {
            assert!((value - target).abs() <= 1e-5, "{value} != {target}");
        }
    }

    // Captured on Burn 0.21 NdArray at b115cfd9. Distinct weights expose
    // equal-shaped swaps that can round-trip without changing a single byte.
    let mut blob = b"HELW\x00\x02".to_vec();
    blob.extend_from_slice(&10_u64.to_le_bytes());
    write_record(&mut blob, "0", &[1, 1, 1], &[0.75]);
    write_record(&mut blob, "1", &[1, 1, 1], &[-0.625]);
    write_record(&mut blob, "2", &[1, 1, 1], &[1.25]);
    write_record(&mut blob, "3", &[1, 1, 3], &[0.375, -0.875, 1.125]);
    write_record(&mut blob, "4", &[2, 1, 1], &[0.875, -0.75]);
    write_record(&mut blob, "5", &[1, 1, 1], &[-1.0]);
    write_record(&mut blob, "6", &[2, 1, 1], &[1.5, -0.375]);
    write_record(&mut blob, "7", &[1, 1, 1], &[0.625]);
    write_record(&mut blob, "8", &[1, 1, 1], &[1.375]);
    write_record(&mut blob, "9", &[1, 1, 1], &[-1.125]);
    assert_eq!(
        helena::Fingerprint::of(&blob).unwrap().to_string(),
        "sha256:2734901931293aaecf7015d5601c9f842d49c1617dd1a9438c90b7f92237503e"
    );

    let device = crate::cpu_device();
    let encoder = EncoderConfig::new(1, vec![EncoderStageConfig::new(1, 2)])
        .with_base_channels(1)
        .with_dilations(vec![1])
        .with_kernel_size(1)
        .with_bias(false)
        .try_init(&device)
        .unwrap();
    let decoder = DecoderConfig::new(1, vec![DecoderStageConfig::new(1, 2)], 1)
        .with_base_channels(1)
        .with_dilations(vec![1])
        .with_kernel_size(1)
        .with_bias(false)
        .try_init(&device)
        .unwrap();
    let restored = load_weights_from_bytes(VaeParams::from_parts(encoder, decoder), &blob).unwrap();
    assert_eq!(encode(&restored).unwrap(), blob);

    let pcm = Tensor::from_data([[[1.0_f32, -0.5, 2.0, 0.25, -1.5, 0.75]]], &device);
    let posterior = restored.encoder().forward(pcm).unwrap();
    assert_frames(posterior.mean, &[0.57333034, 1.607721, -0.71371186]);
    assert_frames(posterior.logvar, &[-0.49142602, -1.3780465, 0.61175305]);

    let latent = Tensor::from_data([[[0.5_f32, -1.0, 2.0]]], &device);
    let decoded = restored.decoder().forward(latent).unwrap();
    assert_frames(
        decoded.into_amplitudes(),
        &[
            0.95133394,
            -0.26207927,
            -2.4970071,
            0.49219212,
            3.4407208,
            -1.128854,
        ],
    );
}

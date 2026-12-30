//! Exercise the library as a consumer that enables Burn backends independently.

use burn::tensor::{Device, FloatDType, IntDType, Tensor};
use helena_model::{TemporalPrior, TemporalPriorConfig, TemporalPriorHead, same_execution_device};

#[test]
fn consumer_autodiff_distinguishes_checkpointing_strategy() {
    #[allow(deprecated)]
    let plain = Device::ndarray();
    let training = plain.clone().autodiff();
    let checkpointed = training.clone().gradient_checkpointing();
    assert!(same_execution_device(&plain, &plain));
    assert!(same_execution_device(&training, &training));
    assert!(same_execution_device(&checkpointed, &checkpointed));
    assert!(!same_execution_device(&plain, &training));
    assert!(!same_execution_device(&training, &checkpointed));
}

#[test]
fn native_i8_with_wide_dispatch_preserves_late_peak() {
    #[allow(deprecated)]
    let mut device = Device::ndarray();
    device.configure((FloatDType::F32, IntDType::I64)).unwrap();
    #[allow(deprecated)]
    burn::backend::set_default_dtypes::<burn::backend::NdArray>(
        &burn::backend::NdArrayDevice::Cpu,
        FloatDType::F32,
        IntDType::I8,
        device.settings().bool_dtype,
    )
    .unwrap();

    // With one key per query, row 128 must gather its maximum at index 128.
    let config = TemporalPriorConfig::new(2, 1, 1, TemporalPriorHead::DeterministicHuber)
        .with_local_channels(4)
        .with_model_channels(8)
        .with_heads(2)
        .with_mlp_channels(16);
    let assert_finite = |tensor: Tensor<4>| {
        let values = tensor.into_data().try_into_vec::<f32>().unwrap();
        assert_eq!(values.len(), 129 * 2);
        assert!(values.iter().all(|v| v.is_finite()));
    };
    let training = device.clone().autodiff();
    let checkpointed = training.clone().gradient_checkpointing();
    for device in [device, training, checkpointed] {
        let prior = TemporalPrior::try_init(config.clone(), &device).unwrap();
        let blocks =
            Tensor::<4>::zeros([1, 129, 1, 2], &device).set_require_grad(device.is_autodiff());
        let predicted = prior.forward_deterministic(blocks.clone()).unwrap();
        assert_finite(predicted.clone());
        if device.is_autodiff() {
            let gradients = predicted.narrow(1, 128, 1).sum().backward();
            assert_finite(blocks.grad(&gradients).unwrap());
        }
    }
}

//! Isolate Burn's one-time device precision from F32 tests.

use burn::tensor::{DType, FloatDType, Tensor};
use helena_train::mrstft::MultiResolutionStftLoss;

#[test]
fn silent_channels_preserve_f64_loss_and_gradient() {
    let mut cpu = helena_model::cpu_device();
    cpu.configure(FloatDType::F64).unwrap();
    let device = cpu.autodiff();
    let loss = MultiResolutionStftLoss::new(&[(8, 2)], &device).unwrap();
    let prediction = Tensor::<3>::zeros([1, 2, 16], &device).require_grad();
    let target = Tensor::<3>::zeros([1, 2, 16], &device);
    let scalar = loss.forward_channels(prediction.clone(), target).unwrap();
    assert_eq!(scalar.dtype(), DType::F64);
    assert_eq!(scalar.clone().into_scalar::<f64>(), 0.0);

    let grad = prediction.grad(&scalar.backward()).unwrap();
    assert_eq!(grad.dtype(), DType::F64);
    assert!(
        grad.into_data()
            .as_slice::<f64>()
            .unwrap()
            .iter()
            .all(|&g| g == 0.0)
    );
}

#[test]
#[ignore = "requires an F16-capable Metal GPU"]
fn metal_f16_silence_rejects_magnitude_but_preserves_complex_gradients() {
    let mut gpu = helena_model::metal_device().unwrap();
    assert!(gpu.supports_dtype(FloatDType::F16));
    gpu.configure(FloatDType::F16).unwrap();
    let device = gpu.autodiff();
    let loss = MultiResolutionStftLoss::new(&[(8, 2)], &device).unwrap();
    let prediction = Tensor::<2>::zeros([1, 16], &device).require_grad();
    let target = Tensor::<2>::zeros([1, 16], &device);
    assert_eq!(prediction.dtype(), DType::F16);
    let channels = prediction.clone().reshape([1, 1, 16]);
    for result in [
        loss.forward(prediction.clone(), target.clone()).map(drop),
        loss.log_magnitudes(prediction.clone()).map(drop),
        loss.forward_channels(channels.clone(), target.clone().reshape([1, 1, 16]))
            .map(drop),
        loss.log_magnitudes_channels(channels).map(drop),
    ] {
        assert!(
            matches!(result, Err(helena::Error::Validation(msg)) if msg.contains("floor") && msg.contains("F16"))
        );
    }

    let complex = loss.complex_distance(prediction.clone(), target).unwrap();
    assert_eq!(complex.dtype(), DType::F16);
    assert_eq!(complex.clone().into_scalar::<f32>(), 0.0);
    let grad = prediction.grad(&complex.backward()).unwrap();
    let data = grad.cast(DType::F32).into_data();
    assert!(
        data.as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|g| g.is_finite())
    );
}

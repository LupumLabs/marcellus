use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::*;
use burn::tensor::TensorData;

use super::super::{CausalConv1dConfig, CausalWeightNormalization};

/// The training path runs through [`crate::CausalConv1d::forward`], whose causal
/// left-pad and concat must compose with autodiff. This is the Burn-primitive
/// de-risk the brief's §3 calls out: confirm gradients flow to the input through
/// the manual padding, not only through a bare `Conv1d`.
#[test]
fn full_forward_is_differentiable() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let conv = CausalConv1dConfig::new(2, 2, 3)
        .with_dilation(2)
        .try_init(&device)
        .unwrap();

    let data: Vec<f32> = (0..2 * 2 * 9).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [2, 2, 9]), &device).require_grad();

    let y = conv.forward(x.clone()).unwrap();
    let loss = y.clone().mul(y).sum();
    let grads = loss.backward();

    let gx = x.grad(&grads).expect("input gradient exists");
    let g = gx
        .into_data()
        .try_to_vec::<f32>()
        .expect("f32 gradient data");
    assert!(g.iter().all(|v| v.is_finite()), "gradient must be finite");
    assert!(
        g.iter().any(|v| v.abs() > 0.0),
        "gradient must be non-trivial"
    );
}

#[test]
fn weight_normalized_forward_is_differentiable() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let conv = CausalConv1dConfig::new(2, 2, 3)
        .with_dilation(2)
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel)
        .try_init(&device)
        .unwrap();

    let data: Vec<f32> = (0..2 * 2 * 9).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [2, 2, 9]), &device).require_grad();

    let y = conv.forward(x.clone()).unwrap();
    let loss = y.clone().mul(y).sum();
    let grads = loss.backward();

    let gx = x.grad(&grads).expect("input gradient exists");
    let g = gx
        .into_data()
        .try_to_vec::<f32>()
        .expect("f32 gradient data");
    assert!(g.iter().all(|v| v.is_finite()), "gradient must be finite");
    assert!(
        g.iter().any(|v| v.abs() > 0.0),
        "gradient must be non-trivial"
    );
}

#[test]
fn zero_initialized_conv_starts_inactive_and_remains_learnable() {
    let device = crate::cpu_device().autodiff();
    let conv = CausalConv1dConfig::new(2, 3, 1)
        .try_init_zeroed(&device)
        .unwrap();
    let weight = conv.raw_weight();
    let x = Tensor::<3>::ones([2, 2, 4], &device);
    let output = conv.forward(x).unwrap();
    assert!(
        output
            .clone()
            .into_data()
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|value| *value == 0.0),
        "zero-initialized residual projection must start inactive"
    );

    let grads = output.sum().backward();
    let weight_grad = weight
        .grad(&grads)
        .expect("zero-initialized projection weight gradient");
    let values = weight_grad.into_data().try_to_vec::<f32>().unwrap();
    assert!(
        values.iter().all(|value| value.is_finite()),
        "zero-initialized projection gradients must be finite"
    );
    assert!(
        values.iter().any(|value| *value != 0.0),
        "zero-initialized projection must remain learnable"
    );
}

#[test]
fn optimizer_activates_zero_initialized_conv() {
    let device = crate::cpu_device().autodiff();
    let mut conv = CausalConv1dConfig::new(2, 3, 1)
        .try_init_zeroed(&device)
        .unwrap();
    let mut optimizer = AdamConfig::new().init();
    let x = Tensor::<3>::ones([2, 2, 4], &device);
    let target = Tensor::<3>::ones([2, 3, 4], &device);

    for _ in 0..4 {
        let loss = (conv.forward(x.clone()).unwrap() - target.clone())
            .square()
            .mean();
        let grads = GradientsParams::from_grads(loss.backward(), &conv);
        conv = optimizer.step(1e-3, conv, grads);
    }

    let values = conv
        .forward(x)
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert!(values.iter().all(|value| value.is_finite()));
    assert!(
        values.iter().any(|value| value.abs() > 1e-4),
        "optimization must activate the initially inert residual projection"
    );
}

use super::*;
use burn::tensor::TensorData;

#[test]
fn output_shape_is_latent_by_compressed_rate() {
    let encoder = seeded_encoder(1, 4, 3, &[(8, 4), (16, 2)], vec![1, 3], 3);
    assert_eq!(encoder.total_stride(), 8);
    assert_eq!(encoder.latent_dim(), 3);

    let post = encoder.forward(signal(2, 1, 32)).unwrap();
    assert_eq!(post.mean.dims(), [2, 3, 4]);
    assert_eq!(post.logvar.dims(), [2, 3, 4]);
}

#[test]
fn is_differentiable() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 2)])
        .with_base_channels(3)
        .with_dilations(vec![1, 2])
        .with_kernel_size(3)
        .try_init(&device)
        .unwrap();

    let time = 4 * encoder.total_stride();
    let data: Vec<f32> = (0..time).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [1, 1, time]), &device).require_grad();

    let post = encoder.forward(x.clone()).unwrap();
    let loss = post.mean.clone().mul(post.mean).sum() + post.logvar.clone().mul(post.logvar).sum();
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

use super::*;
use burn::tensor::TensorData;

#[test]
fn forward_reconstructs_input_length() {
    let vae = matched_vae();
    let stride = vae.encoder().total_stride();
    let time = 3 * stride;
    let (recon, posterior) = vae.forward(signal(2, 1, time)).unwrap();

    assert_eq!(
        recon.dims(),
        [2, 1, time],
        "reconstruction regains input length"
    );
    assert_eq!(posterior.mean.dims(), [2, 2, time / stride]);
    assert_eq!(posterior.logvar.dims(), [2, 2, time / stride]);
}

#[test]
fn forward_is_stochastic_but_mean_decode_is_deterministic() {
    let vae = matched_vae();
    let x = signal(1, 1, 16);

    let mean_recon = vae.decode(vae.encode(x.clone()).unwrap().mean).unwrap();
    let (sampled_recon, _) = vae.forward(x.clone()).unwrap();
    assert!(
        max_abs_diff(sampled_recon, mean_recon.clone()) > 0.0,
        "the reparameterized training forward must sample rather than decode the mean"
    );

    let z = vae.encode(x.clone()).unwrap().mean;
    let r1 = vae.decode(z.clone()).unwrap();
    let r2 = vae.decode(z).unwrap();
    assert_eq!(
        max_abs_diff(r1, r2),
        0.0,
        "decoding the posterior mean must be deterministic"
    );
}

#[test]
fn forward_is_differentiable_end_to_end() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let vae = matched_config().try_init(&device).unwrap();

    let stride = vae.encoder().total_stride();
    let time = 2 * stride;
    let data: Vec<f32> = (0..time).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [1, 1, time]), &device).require_grad();

    let (recon, _) = vae.forward(x.clone()).unwrap();
    let loss = recon.clone().mul(recon).sum();
    let grads = loss.backward();

    let gx = x.grad(&grads).expect("waveform gradient exists");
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
fn accessors_expose_the_composed_parts() {
    let vae = matched_vae();
    assert_eq!(vae.encoder().in_channels(), 1);
    assert_eq!(vae.encoder().latent_dim(), 2);
    assert_eq!(vae.decoder().latent_dim(), vae.encoder().latent_dim());
    assert_eq!(vae.decoder().bands(), vae.synth().bands());
    assert_eq!(
        vae.decoder().total_upsample() * vae.synth().hop(),
        vae.encoder().total_stride()
    );
}

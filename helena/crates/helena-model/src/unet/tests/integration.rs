use helena::LatentNorm;

use crate::testutil::{conditioning, deterministic, time_base_hz};
use crate::weights::{load_weights, save_weights};

use super::*;

#[test]
fn weights_round_trip_through_denoiser_config() {
    let d = denoiser(3, 2, 8);
    let x = ramp([9, 3]);
    let c = tensor([9, 2], vec![0.4; 18]);
    let before = d
        .forward(x.clone(), level(0.4), Conditioning::clip(c.clone()))
        .unwrap()
        .into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("unet.helw");
    save_weights(&d, &path).unwrap();

    let cfg = config(3, 2, 8);
    let skeleton = DenoiserConfig::build_denoiser(&cfg, &crate::cpu_device());
    let restored = load_weights(skeleton, &path).unwrap();
    restored
        .forward(x, level(0.4), Conditioning::clip(c))
        .unwrap()
        .into_data()
        .assert_eq(&before, true);
}

#[test]
fn drives_the_diffusion_sampler_as_a_latent_generator() {
    let device = crate::cpu_device();
    device.seed(0);
    let d = config(3, 2, 8).init(&device);
    let g = DiffusionGenerator::new(
        d,
        LatentNorm::new(vec![0.0; 3], vec![1.0; 3], LatentNorm::DEFAULT_EPS).unwrap(),
        CosineSchedule::default(),
        time_base_hz(10),
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap();
    let latent = g
        .generate(&conditioning([0.5, -0.5]), &deterministic(2.0))
        .unwrap();
    assert_eq!((latent.repr().frames(), latent.repr().dim()), (20, 3));
}

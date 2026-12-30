use super::*;

#[test]
fn trained_denoiser_bridges_to_inference_backend() {
    let t = trainer(2, 3, identity_norm(3));
    let sampler = t.trained_denoiser().unwrap();
    assert_eq!(sampler.dims(), (3, 2, 8));
}

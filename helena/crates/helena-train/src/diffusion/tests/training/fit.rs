use super::*;

use crate::trainer::Trainer;
use helena_model::UNetDenoiserConfig;

#[test]
fn loss_decreases_over_training() {
    let mut t = trainer(2, 2, identity_norm(2));
    let data = vec![batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, 2)];

    let metrics = Trainer::new(nz(3000), nz(100))
        .run(&mut t, &data, "diffusion-fit")
        .unwrap();

    let curve = &metrics.loss_curve;
    assert!(curve.len() >= 6, "expected several logged losses");
    let head = curve[0].1;
    let tail: f32 = curve.iter().rev().take(5).map(|(_, l)| l).sum::<f32>() / 5.0;
    assert!(head.is_finite() && tail.is_finite());
    assert!(tail < head, "loss did not fall: {head} -> {tail}");
}

#[test]
fn trains_the_conv_unet_backbone_through_the_generic_trainer() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let denoiser = UNetDenoiserConfig::new(2, 2, 8)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
        .init(&device);

    let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
        .with_learning_rate(5e-3)
        .with_cond_dropout_prob(0.0)
        .from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        )
        .unwrap();

    let target: Vec<f32> = (0..16).map(|i| (i as f32 * 0.13).sin() * 0.5).collect();
    let data = vec![batch(&[1.0, -1.0], &target, 8, 2)];

    let metrics = Trainer::new(nz(400), nz(50))
        .run(&mut t, &data, "diffusion-unet-fit")
        .unwrap();

    let curve = &metrics.loss_curve;
    let head = curve[0].1;
    let tail: f32 = curve.iter().rev().take(3).map(|(_, l)| l).sum::<f32>() / 3.0;
    assert!(head.is_finite() && tail.is_finite());
    assert!(tail < head, "U-Net loss did not fall: {head} -> {tail}");
}

#[test]
fn loss_decreases_under_min_snr_weighting() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = DiffusionTrainerConfig::new(2, 2, 8, 32)
        .with_learning_rate(1e-2)
        .with_cond_dropout_prob(0.0)
        .with_min_snr_gamma(Some(5.0))
        .init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &device,
        )
        .unwrap();
    let data = vec![batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, 2)];

    let metrics = Trainer::new(nz(2000), nz(100))
        .run(&mut t, &data, "min-snr-fit")
        .unwrap();

    let curve = &metrics.loss_curve;
    let head = curve[0].1;
    let tail: f32 = curve.iter().rev().take(5).map(|(_, l)| l).sum::<f32>() / 5.0;
    assert!(head.is_finite() && tail.is_finite());
    assert!(tail < head, "weighted loss did not fall: {head} -> {tail}");
}

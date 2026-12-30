use super::*;

use crate::trainer::{TrainStep, Trainer};
use helena::{
    Conditioning, Continuous, Error, FrameSeq, Latent, TemporalLatent, Tensor as HostTensor,
};
use helena_model::UNetDenoiserConfig;

#[test]
fn trains_a_temporal_unet_through_cross_attention() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let denoiser = UNetDenoiserConfig::new(2, 2, 8)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
        .with_temporal_dim(3)
        .with_attn_heads(2)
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
    let temporal: Vec<f32> = (0..15).map(|i| (i as f32 * 0.07).cos() * 0.4).collect();
    let data = vec![batch_with_temporal(
        &[1.0, -1.0],
        &target,
        8,
        2,
        &temporal,
        5,
        3,
    )];

    let metrics = Trainer::new(nz(400), nz(50))
        .run(&mut t, &data, "diffusion-unet-xattn-fit")
        .unwrap();

    let curve = &metrics.loss_curve;
    let head = curve[0].1;
    let tail: f32 = curve.iter().rev().take(3).map(|(_, l)| l).sum::<f32>() / 3.0;
    assert!(head.is_finite() && tail.is_finite());
    assert!(
        tail < head,
        "temporal U-Net loss did not fall: {head} -> {tail}"
    );
}

#[test]
fn trains_temporal_only_without_z_global() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let denoiser = UNetDenoiserConfig::new(2, 0, 8)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
        .with_temporal_dim(3)
        .with_attn_heads(2)
        .init(&device);
    let mut t = DiffusionTrainerConfig::new(2, 0, 8, 16)
        .with_learning_rate(5e-3)
        .with_cond_dropout_prob(0.0)
        .from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        )
        .unwrap();

    let target: Vec<f32> = (0..16).map(|i| (i as f32 * 0.13).sin() * 0.5).collect();
    let temporal: Vec<f32> = (0..15).map(|i| (i as f32 * 0.07).cos() * 0.4).collect();
    let temporal_slot = TemporalLatent::new(HostTensor::new([5, 3], temporal).unwrap()).unwrap();
    let batch = TrainBatch {
        conditioning: Conditioning::new().with_temporal(temporal_slot),
        target: Latent::<Continuous>::new(FrameSeq::new(8, 2, target).unwrap(), time_base()),
    };

    let metrics = Trainer::new(nz(300), nz(50))
        .run(
            &mut t,
            std::slice::from_ref(&batch),
            "diffusion-temporal-only",
        )
        .unwrap();

    let curve = &metrics.loss_curve;
    let head = curve[0].1;
    let tail: f32 = curve.iter().rev().take(3).map(|(_, l)| l).sum::<f32>() / 3.0;
    assert!(head.is_finite() && tail.is_finite());
    assert!(
        tail < head,
        "temporal-only loss did not fall: {head} -> {tail}"
    );
}

#[test]
fn rejects_temporal_source_of_wrong_width() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let denoiser = UNetDenoiserConfig::new(2, 2, 8)
        .with_base_channels(8)
        .with_channel_mults(vec![1, 2])
        .with_blocks_per_stage(2)
        .with_emb_dim(16)
        .with_norm_groups(2)
        .with_temporal_dim(3)
        .with_attn_heads(2)
        .init(&device);
    let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
        .from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        )
        .unwrap();

    // temporal_dim is 3 but the source steps are 4 wide. The shape error now carries
    // full shapes ([steps, dim]), not bare widths.
    let wrong = batch_with_temporal(&[1.0, -1.0], &[0.0; 16], 8, 2, &[0.1; 8], 2, 4);
    assert!(matches!(
        t.train_step(&wrong),
        Err(Error::Shape { expected, actual }) if expected == vec![2, 3] && actual == vec![2, 4]
    ));
}

#[test]
fn full_dropout_trains_unconditionally() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
        .with_cond_dropout_prob(1.0)
        .init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &device,
        )
        .unwrap();
    let loss = t
        .train_step(&batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, 2))
        .unwrap()
        .loss();
    assert!(loss.is_finite());
}

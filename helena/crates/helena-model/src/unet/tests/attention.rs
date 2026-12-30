use crate::weights::{load_weights, save_weights};

use super::*;

/// A U-Net with coarse-scale cross-attention over a `source_dim`-wide sequence.
fn temporal_denoiser(
    latent_dim: usize,
    cond_dim: usize,
    time_dim: usize,
    source_dim: usize,
) -> UNetDenoiser {
    let device = crate::cpu_device();
    device.seed(0);
    config(latent_dim, cond_dim, time_dim)
        .with_temporal_dim(source_dim)
        .with_attn_heads(2)
        .init(&device)
}

fn source(steps: usize, width: usize) -> Tensor<2> {
    tensor(
        [steps, width],
        (0..steps * width).map(|i| i as f32 * 0.05 - 0.3).collect(),
    )
}

fn mask(values: Vec<f32>) -> Tensor<1> {
    let len = values.len();
    Tensor::<1>::from_data(TensorData::new(values, [len]), &crate::cpu_device())
}

#[test]
fn temporal_dim_reports_configured_source_width() {
    let d = temporal_denoiser(3, 2, 8, 5);
    assert_eq!(d.temporal_dim(), Some(5));
    assert_eq!(denoiser(3, 2, 8).temporal_dim(), None);
}

#[test]
fn clip_only_forward_rejects_oversized_lazy_attention() {
    use burn::module::{ModuleMapper, Param};

    struct OversizedProjections;

    impl ModuleMapper for OversizedProjections {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let shape = p.lazy_shape();
            if D != 2 || shape[0] != shape[1] {
                return p;
            }
            // Only the query and output projections carry the 64 GiB shape.
            Param::uninitialized(
                p.id,
                |_, _| panic!("clip-only forward initialized a lazy attention projection"),
                p.lazy_device(),
                false,
                [131_072, 131_072].into(),
            )
        }
    }

    let mut d = config(2, 1, 4)
        .with_channel_mults(vec![1])
        .with_blocks_per_stage(0)
        .with_temporal_dim(1)
        .init(&crate::cpu_device());
    d.cross_attn = d.cross_attn.map(|attn| attn.map(&mut OversizedProjections));
    let cond = Conditioning::clip(ramp([1, 1]));
    let result = d.forward(ramp([1, 2]), level(0.5), cond);
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
}

#[test]
fn unet_checks_temporal_features_and_mask_before_attention() {
    let d = temporal_denoiser(2, 2, 8, 4);
    let x = ramp([8, 2]);
    let features = source(3, 4);
    let valid_mask = mask(vec![1.0; 3]);
    let run = |features, mask| {
        let cond = Conditioning::clip(x.clone()).with_temporal(TemporalConditioning {
            features,
            mask: Some(mask),
        });
        Denoiser::forward(&d, x.clone(), level(0.5), cond)
    };
    for (source, mask) in [
        (features.clone().autodiff(), valid_mask.clone()),
        (features.clone(), valid_mask.clone().autodiff()),
        (
            features.clone(),
            valid_mask.clone().cast(burn::tensor::DType::F64),
        ),
        (features.clone().narrow(1, 0, 2), valid_mask.clone()),
    ] {
        assert!(matches!(run(source, mask), Err(Error::Validation(_))));
    }
    assert!(matches!(
        run(features, valid_mask.narrow(0, 0, 1)),
        Err(Error::Shape { .. })
    ));
}

#[test]
fn temporal_conditioning_changes_velocity() {
    let d = temporal_denoiser(2, 2, 8, 4);
    let x = ramp([8, 2]);
    let global = tensor([8, 2], vec![0.5; 16]);

    let without = d
        .forward(x.clone(), level(0.5), Conditioning::clip(global.clone()))
        .unwrap()
        .into_data();
    let with = d
        .forward(
            x,
            level(0.5),
            Conditioning::clip(global).with_temporal(TemporalConditioning {
                features: source(6, 4),
                mask: None,
            }),
        )
        .unwrap()
        .into_data();

    assert!(
        without
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(with.as_slice::<f32>().unwrap())
            .any(|(a, b)| (a - b).abs() > 1e-6),
        "attending to a temporal sequence must change the velocity"
    );
}

#[test]
fn distinct_sources_change_velocity() {
    let d = temporal_denoiser(2, 1, 6, 3);
    let x = ramp([8, 2]);
    let global = tensor([8, 1], vec![0.25; 8]);
    let run = |src: Tensor<2>| {
        d.forward(
            x.clone(),
            level(0.5),
            Conditioning::clip(global.clone()).with_temporal(TemporalConditioning {
                features: src,
                mask: None,
            }),
        )
        .unwrap()
        .into_data()
    };

    let a = run(source(5, 3));
    let b = run(source(5, 3).mul_scalar(-1.0));
    assert!(
        a.as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(b.as_slice::<f32>().unwrap())
            .any(|(x, y)| (x - y).abs() > 1e-6),
        "different source sequences must change the velocity"
    );
}

#[test]
fn mask_excludes_padding_steps() {
    let d = temporal_denoiser(2, 1, 6, 3);
    let x = ramp([8, 2]);
    let global = tensor([8, 1], vec![0.25; 8]);
    let valid = source(3, 3);

    // Two sources that agree on the first three steps and differ only on a
    // fourth step that the mask marks invalid; outputs must be identical.
    let pad_a = tensor([1, 3], vec![5.0, -5.0, 5.0]);
    let pad_b = tensor([1, 3], vec![-9.0, 9.0, -9.0]);
    let m = mask(vec![1.0, 1.0, 1.0, 0.0]);

    let run = |pad: Tensor<2>| {
        let src = Tensor::cat(vec![valid.clone(), pad], 0);
        d.forward(
            x.clone(),
            level(0.5),
            Conditioning::clip(global.clone()).with_temporal(TemporalConditioning {
                features: src,
                mask: Some(m.clone()),
            }),
        )
        .unwrap()
        .into_data()
    };

    run(pad_a).assert_eq(&run(pad_b), true);
}

#[test]
fn attention_is_deterministic() {
    let d = temporal_denoiser(2, 2, 8, 4);
    let x = ramp([8, 2]);
    let cond = || {
        Conditioning::clip(tensor([8, 2], vec![0.5; 16])).with_temporal(TemporalConditioning {
            features: source(6, 4),
            mask: None,
        })
    };
    let a = d
        .forward(x.clone(), level(0.5), cond())
        .unwrap()
        .into_data();
    let b = d.forward(x, level(0.5), cond()).unwrap().into_data();
    a.assert_eq(&b, true);
}

#[test]
fn temporal_weights_round_trip_through_denoiser_config() {
    let d = temporal_denoiser(3, 2, 8, 4);
    let x = ramp([9, 3]);
    let cond = || {
        Conditioning::clip(tensor([9, 2], vec![0.4; 18])).with_temporal(TemporalConditioning {
            features: source(7, 4),
            mask: None,
        })
    };
    let before = d
        .forward(x.clone(), level(0.4), cond())
        .unwrap()
        .into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("unet_xattn.helmlp");
    save_weights(&d, &path).unwrap();

    let skeleton = config(3, 2, 8)
        .with_temporal_dim(4)
        .with_attn_heads(2)
        .init(&crate::cpu_device());
    let restored = load_weights(skeleton, &path).unwrap();
    restored
        .forward(x, level(0.4), cond())
        .unwrap()
        .into_data()
        .assert_eq(&before, true);
}

fn temporal_generator(source_dim: usize) -> DiffusionGenerator<UNetDenoiser> {
    let device = crate::cpu_device();
    device.seed(0);
    let d = config(3, 2, 8)
        .with_temporal_dim(source_dim)
        .with_attn_heads(2)
        .init(&device);
    DiffusionGenerator::new(
        d,
        helena::LatentNorm::new(vec![0.0; 3], vec![1.0; 3], helena::LatentNorm::DEFAULT_EPS)
            .unwrap(),
        CosineSchedule::default(),
        crate::testutil::time_base_hz(10),
        std::num::NonZeroUsize::new(4).unwrap(),
    )
    .unwrap()
}

/// A `[steps, dim]` temporal sequence as the typed core slot.
fn temporal_latent(steps: usize, dim: usize) -> helena::TemporalLatent {
    let features = helena::Tensor::new(
        [steps, dim],
        (0..steps * dim)
            .map(|i| i as f32 * 0.1 - 0.5)
            .collect::<Vec<_>>(),
    )
    .unwrap();
    helena::TemporalLatent::new(features).unwrap()
}

#[test]
fn sampler_threads_temporal_conditioning() {
    use crate::testutil::{conditioning, seeded};
    let g = temporal_generator(4);
    let params = seeded(2.0, 7, 1.0);
    let base = conditioning([0.5, -0.5]);
    let with_temporal = conditioning([0.5, -0.5]).with_temporal(temporal_latent(5, 4));
    let pull = |c: &helena::Conditioning| g.generate(c, &params).unwrap().repr().values().to_vec();
    let a = pull(&base);
    let b = pull(&with_temporal);
    assert!(
        a.iter().zip(&b).any(|(x, y)| (x - y).abs() > 1e-6),
        "temporal conditioning must change the generated latent"
    );
}

#[test]
fn sampler_runs_temporal_only_without_z_global() {
    let device = crate::cpu_device();
    device.seed(0);
    let d = config(3, 0, 8)
        .with_temporal_dim(4)
        .with_attn_heads(2)
        .init(&device);
    let g = DiffusionGenerator::new(
        d,
        helena::LatentNorm::new(vec![0.0; 3], vec![1.0; 3], helena::LatentNorm::DEFAULT_EPS)
            .unwrap(),
        CosineSchedule::default(),
        crate::testutil::time_base_hz(10),
        std::num::NonZeroUsize::new(4).unwrap(),
    )
    .unwrap();
    let cond = helena::Conditioning::new().with_temporal(temporal_latent(5, 4));
    let latent = g
        .generate(&cond, &crate::testutil::seeded(2.0, 3, 1.0))
        .unwrap();
    assert_eq!((latent.repr().frames(), latent.repr().dim()), (20, 3));
}

#[test]
fn sampler_rejects_wrong_width_temporal() {
    use crate::testutil::conditioning;
    let g = temporal_generator(4);
    let bad = conditioning([0.5, -0.5]).with_temporal(temporal_latent(3, 5));
    // `Error::Shape` now carries shapes, not scalar counts.
    assert!(matches!(
        g.generate(&bad, &crate::testutil::deterministic(1.0)),
        Err(Error::Shape { expected, actual }) if expected == vec![3, 4] && actual == vec![3, 5]
    ));
}

#[test]
fn clip_conditioning_handles_cond_dim_zero() {
    use crate::mlp::clip_conditioning;
    // No clip channel and no z_global: empty conditioning.
    assert!(
        clip_conditioning(&helena::Conditioning::default(), 0)
            .unwrap()
            .is_empty()
    );
    // A present z_global at cond_dim == 0 is rejected, not ignored.
    let with_global = crate::testutil::conditioning([0.5]);
    assert!(matches!(
        clip_conditioning(&with_global, 0),
        Err(Error::Unsupported(_))
    ));
    // cond_dim > 0 still requires z_global.
    assert!(clip_conditioning(&helena::Conditioning::default(), 2).is_err());
}

#[test]
fn check_attention_budget_bounds_the_score_matrix() {
    let d = temporal_denoiser(3, 2, 8, 4);
    // A modest workload is within budget.
    assert!(d.check_attention_budget(64, 32).is_ok());
    // A huge frame x step product overflows the score-matrix cap.
    assert!(d.check_attention_budget(usize::MAX / 2, 4).is_err());
    // A backbone without cross-attention imposes no limit.
    assert!(
        denoiser(3, 2, 8)
            .check_attention_budget(usize::MAX, usize::MAX)
            .is_ok()
    );
}

#[test]
#[should_panic(expected = "attn_heads")]
fn init_rejects_heads_not_dividing_bottleneck() {
    let device = crate::cpu_device();
    // bottleneck = base_channels(8) * mults.last(2) = 16; 3 does not divide 16.
    config(2, 1, 4)
        .with_temporal_dim(4)
        .with_attn_heads(3)
        .init(&device);
}

#[test]
#[should_panic(expected = "attn_heads")]
fn init_rejects_too_many_heads() {
    let device = crate::cpu_device();
    // bottleneck = 128 is divisible by 128, but 128 exceeds the head cap.
    UNetDenoiserConfig::new(2, 1, 4)
        .with_base_channels(128)
        .with_channel_mults(vec![1])
        .with_norm_groups(8)
        .with_temporal_dim(4)
        .with_attn_heads(128)
        .init(&device);
}

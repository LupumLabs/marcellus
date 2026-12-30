use burn::prelude::*;
use burn::tensor::TensorData;

use helena::Error;
use helena::diffusion::{CosineSchedule, NoiseLevel};

use super::*;

fn denoiser(latent_dim: usize, cond_dim: usize, time_dim: usize) -> MlpDenoiser {
    let device = crate::cpu_device();
    device.seed(0);
    MlpDenoiserConfig::new(latent_dim, cond_dim, time_dim, 16).init(&device)
}

fn tensor(shape: [usize; 2], data: Vec<f32>) -> Tensor<2> {
    Tensor::<2>::from_data(TensorData::new(data, shape), &crate::cpu_device())
}

fn level(t: f32) -> NoiseLevel {
    CosineSchedule::default().level(t).unwrap()
}

fn oversized_mlp_denoiser() -> MlpDenoiser {
    use burn::module::{ModuleMapper, Param};

    struct WideHidden;
    const HIDDEN: usize = 4;
    impl ModuleMapper for WideHidden {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            // Widen only the metadata. Every initializer traps, even on the first leaf.
            let shape = p
                .lazy_shape()
                .dims::<D>()
                .map(|dim| if dim == HIDDEN { 1 << 30 } else { dim });
            Param::uninitialized(
                p.id,
                |_, _| panic!("MLP initialized before weight capacity check"),
                p.lazy_device(),
                false,
                shape.into(),
            )
        }
    }

    MlpDenoiserConfig::new(1, 1, 1, HIDDEN)
        .init(&crate::cpu_device())
        .map(&mut WideHidden)
}

#[test]
fn mlp_denoiser_rejects_zero_hidden_width_but_allows_no_clip_channel() {
    let device = crate::cpu_device();
    let bad = MlpDenoiserConfig::new(2, 2, 8, 0).init(&device);
    let x = tensor([1, 2], vec![0.0; 2]);
    let result = bad.forward(x.clone(), level(0.5), Conditioning::clip(x));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("width")));
    assert!(matches!(
        MlpDenoiser::from_model(bad.into_model(), 2, 8),
        Err(Error::Validation(_))
    ));
    let good = MlpDenoiserConfig::new(2, 0, 8, 4).init(&device);
    good.validate_parameters(&device).unwrap();
}

#[test]
fn mlp_rejects_inconsistent_lazy_widths_before_any_initializer() {
    use burn::module::{ModuleMapper, Param};
    struct Layout([usize; 2], usize, [usize; 2], usize);
    impl ModuleMapper for Layout {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let mut dims = p.lazy_shape().dims::<D>();
            match dims.as_slice() {
                [12, 4] => dims.copy_from_slice(&self.0),
                [4] => dims[0] = self.1,
                [4, 2] => dims.copy_from_slice(&self.2),
                [2] => dims[0] = self.3,
                _ => unreachable!(),
            }
            Param::uninitialized(
                p.id,
                |_, _| panic!("invalid MLP initialized"),
                p.lazy_device(),
                false,
                dims.into(),
            )
        }
    }
    for mut layout in [
        Layout([12, 4], 4, [3, 2], 2),
        Layout([12, 4], 5, [4, 2], 2),
        Layout([12, 4], 4, [4, 2], 3),
        Layout([13, 4], 4, [4, 2], 2),
        Layout([12, 4], 4, [4, 3], 3),
    ] {
        let d = MlpDenoiserConfig::new(2, 2, 8, 4)
            .init(&crate::cpu_device())
            .map(&mut layout);
        assert!(matches!(
            d.validate_architecture(),
            Err(Error::Validation(_))
        ));
    }
}

#[test]
fn mlp_rejects_width_drift_on_initialization() {
    use burn::module::{ModuleMapper, Param};
    struct Transpose;
    impl ModuleMapper for Transpose {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            if p.lazy_shape().iter().copied().eq([4, 2]) {
                return p.init_mapper(|t| t.swap_dims(0, 1));
            }
            p
        }
    }
    let device = crate::cpu_device();
    let make = || {
        MlpDenoiserConfig::new(2, 2, 8, 4)
            .init(&device)
            .map(&mut Transpose)
    };
    let d = make();
    d.validate_architecture().unwrap();
    assert!(matches!(d.validate_for_save(), Err(Error::Validation(_))));
    assert!(matches!(
        make().validate_parameters(&device),
        Err(Error::Validation(_))
    ));
}

#[test]
fn direct_denoising_checks_lazy_weight_capacity() {
    let x = tensor([1, 1], vec![0.0]);
    let result = oversized_mlp_denoiser().forward(x.clone(), level(0.5), Conditioning::clip(x));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
}

#[test]
fn direct_mlp_checks_lazy_weight_capacity() {
    let result = oversized_mlp_denoiser()
        .model()
        .forward(tensor([1, 3], vec![0.0; 3]));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
}

#[test]
fn mlp_generator_checks_lazy_weight_capacity() {
    let model = oversized_mlp_denoiser().into_model();
    let result = crate::MlpGenerator::from_model(model, crate::testutil::time_base_hz(8));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
}

#[test]
fn forward_emits_velocity_of_xt_shape() {
    let d = denoiser(3, 2, 8);
    let x_t = tensor([4, 3], (0..12).map(|i| i as f32 * 0.1).collect());
    let cond = tensor([4, 2], vec![0.5; 8]);
    let v = d
        .forward(x_t, level(0.4), Conditioning::clip(cond))
        .unwrap();
    assert_eq!(v.dims(), [4, 3]);
}

#[test]
fn mlp_denoiser_checks_only_consumed_inputs_before_concatenation() {
    let d = denoiser(2, 2, 8);
    let x = tensor([3, 2], vec![0.0; 6]);
    for (latent, global) in [
        (x.clone().autodiff(), x.clone()),
        (x.clone(), x.clone().autodiff()),
        (x.clone(), x.clone().cast(burn::tensor::DType::F64)),
        (x.clone(), x.clone().narrow(0, 0, 1)),
        (x.clone().narrow(1, 0, 1), x.clone()),
    ] {
        assert!(matches!(
            d.forward(latent, level(0.5), Conditioning::clip(global)),
            Err(Error::Validation(_))
        ));
    }
    let ignored = TemporalConditioning {
        features: x.clone().autodiff(),
        mask: None,
    };
    d.forward(
        x.clone(),
        level(0.5),
        Conditioning::clip(x).with_temporal(ignored),
    )
    .unwrap();
}

#[test]
fn forward_is_deterministic() {
    let d = denoiser(2, 2, 6);
    let x_t = tensor([3, 2], vec![0.1, -0.2, 0.3, -0.4, 0.5, -0.6]);
    let cond = tensor([3, 2], vec![1.0, 0.0, 1.0, 0.0, 1.0, 0.0]);
    let a = d
        .forward(x_t.clone(), level(0.3), Conditioning::clip(cond.clone()))
        .unwrap()
        .into_data();
    let b = d
        .forward(x_t, level(0.3), Conditioning::clip(cond))
        .unwrap()
        .into_data();
    a.assert_eq(&b, true);
}

#[test]
fn noise_level_changes_output() {
    let d = denoiser(2, 2, 8);
    let x_t = tensor([3, 2], vec![0.1, -0.2, 0.3, -0.4, 0.5, -0.6]);
    let cond = tensor([3, 2], vec![0.5; 6]);
    let lo = d
        .forward(x_t.clone(), level(0.1), Conditioning::clip(cond.clone()))
        .unwrap()
        .into_data();
    let hi = d
        .forward(x_t, level(0.9), Conditioning::clip(cond))
        .unwrap()
        .into_data();
    assert!(
        lo.as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(hi.as_slice::<f32>().unwrap())
            .any(|(a, b)| (a - b).abs() > 1e-6),
        "different noise levels should change the velocity"
    );
}

#[test]
fn conditioning_changes_output() {
    let d = denoiser(2, 3, 6);
    let x_t = tensor([3, 2], vec![0.1, -0.2, 0.3, -0.4, 0.5, -0.6]);
    let a = d
        .forward(
            x_t.clone(),
            level(0.5),
            Conditioning::clip(tensor([3, 3], vec![1.0; 9])),
        )
        .unwrap()
        .into_data();
    let b = d
        .forward(
            x_t,
            level(0.5),
            Conditioning::clip(tensor([3, 3], vec![-1.0; 9])),
        )
        .unwrap()
        .into_data();
    assert!(
        a.as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(b.as_slice::<f32>().unwrap())
            .any(|(x, y)| (x - y).abs() > 1e-6),
        "different conditioning should change the velocity"
    );
}

#[test]
fn dims_reports_configured_widths() {
    let d = denoiser(5, 3, 8);
    assert_eq!(d.dims(), (5, 3, 8));
    assert_eq!(d.model().io_dims(), (5 + 8 + 3, 5));
}

#[test]
fn from_model_round_trips_through_into_model() {
    let d = denoiser(3, 2, 8);
    let x_t = tensor([4, 3], (0..12).map(|i| i as f32 * 0.1).collect());
    let cond = tensor([4, 2], vec![0.5; 8]);
    let before = d
        .forward(x_t.clone(), level(0.4), Conditioning::clip(cond.clone()))
        .unwrap()
        .into_data();

    let model = d.into_model();
    let rebuilt = MlpDenoiser::from_model(model, 2, 8).unwrap();
    assert_eq!(rebuilt.dims(), (3, 2, 8));
    rebuilt
        .forward(x_t, level(0.4), Conditioning::clip(cond))
        .unwrap()
        .into_data()
        .assert_eq(&before, true);
}

#[test]
fn denoiser_weight_stream_is_byte_identical_to_inner_mlp() {
    use crate::weights::save_weights;

    let d = denoiser(3, 2, 8);
    let dir = tempfile::tempdir().unwrap();
    let whole = dir.path().join("whole.helmlp");
    let inner = dir.path().join("inner.helmlp");
    save_weights(&d, &whole).unwrap();
    d.into_model().save_weights(&inner).unwrap();
    assert_eq!(
        std::fs::read(&whole).unwrap(),
        std::fs::read(&inner).unwrap(),
        "whole-denoiser and inner-Mlp weight streams must be byte-identical"
    );
}

#[test]
fn load_denoiser_reproduces_saved_forward() {
    let d = denoiser(3, 2, 8);
    let x_t = tensor([4, 3], (0..12).map(|i| i as f32 * 0.1).collect());
    let cond = tensor([4, 2], vec![0.5; 8]);
    let before = d
        .forward(x_t.clone(), level(0.4), Conditioning::clip(cond.clone()))
        .unwrap()
        .into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("denoiser.helmlp");
    d.into_model().save_weights(&path).unwrap();

    let restored = MlpDenoiserConfig::new(3, 2, 8, 16)
        .load_denoiser(&path, &crate::cpu_device())
        .unwrap();
    assert_eq!(restored.dims(), (3, 2, 8));
    restored
        .forward(x_t, level(0.4), Conditioning::clip(cond))
        .unwrap()
        .into_data()
        .assert_eq(&before, true);
}

#[test]
fn load_denoiser_rejects_width_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("denoiser.helmlp");
    denoiser(3, 2, 8).into_model().save_weights(&path).unwrap();
    assert!(matches!(
        MlpDenoiserConfig::new(3, 2, 7, 16).load_denoiser(&path, &crate::cpu_device()),
        Err(Error::Checkpoint(_))
    ));
}

#[test]
fn from_model_rejects_width_mismatch() {
    let model = denoiser(3, 2, 8).into_model();
    assert!(matches!(
        MlpDenoiser::from_model(model, 2, 7),
        Err(Error::Validation(_))
    ));
}

#[test]
fn noise_embedding_has_requested_width_and_is_bounded() {
    for dim in [0, 1, 2, 7, 8, 64] {
        let emb = noise_embedding(level(0.5), dim);
        assert_eq!(emb.len(), dim);
        assert!(
            emb.iter().all(|v| v.is_finite() && v.abs() <= 1.0),
            "embedding must be finite and in [-1, 1] for dim {dim}"
        );
    }
}

#[test]
fn noise_embedding_distinguishes_levels_and_is_deterministic() {
    let a = noise_embedding(NoiseLevel::pure_signal(), 8);
    let b = noise_embedding(NoiseLevel::pure_noise(), 8);
    assert_ne!(a, b, "endpoints must embed differently");
    assert_eq!(
        a,
        noise_embedding(NoiseLevel::pure_signal(), 8),
        "deterministic"
    );
}

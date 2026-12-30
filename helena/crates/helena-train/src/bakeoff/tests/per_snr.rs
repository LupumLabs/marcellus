use std::cell::Cell;
use std::num::NonZeroUsize;
use std::rc::Rc;

use burn::tensor::{Device, Tensor as BurnTensor};
use helena::diffusion::NoiseLevel;
use helena::{Error, LatentNorm};
use helena_model::{Conditioning, Denoiser};

use super::*;

/// A cross-attention backbone that records whether its forward pass received the
/// temporal sequence, proving the harness marshalled `z_temporal`.
struct TemporalProbe {
    device: Device,
    saw_temporal: Rc<Cell<bool>>,
}

impl Denoiser for TemporalProbe {
    fn forward(
        &self,
        x_t: BurnTensor<2>,
        _level: NoiseLevel,
        cond: Conditioning,
    ) -> helena::Result<BurnTensor<2>> {
        self.saw_temporal.set(cond.temporal.is_some());
        Ok(BurnTensor::zeros(x_t.dims(), &self.device))
    }

    fn dims(&self) -> (usize, usize, usize) {
        (2, 2, 4)
    }

    fn temporal_dim(&self) -> Option<usize> {
        Some(3)
    }

    fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
        Ok(())
    }

    fn device(&self) -> Device {
        self.device.clone()
    }
}

/// A clip-only denoiser that predicts zero velocity, so per-SNR losses are
/// deterministic functions of `(target, eps, gamma)` with no untrained weights.
#[derive(burn::module::Module, Debug)]
struct ZeroDenoiser {
    #[module(skip)]
    device: Device,
    change_dtype: bool,
}

impl Denoiser for ZeroDenoiser {
    fn forward(
        &self,
        x_t: BurnTensor<2>,
        _level: NoiseLevel,
        _cond: Conditioning,
    ) -> helena::Result<BurnTensor<2>> {
        Ok(BurnTensor::zeros(x_t.dims(), &self.device))
    }

    fn dims(&self) -> (usize, usize, usize) {
        (2, 2, 4)
    }

    fn temporal_dim(&self) -> Option<usize> {
        None
    }

    fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
        if self.change_dtype {
            self.device.clone().configure(FloatDType::F64).unwrap();
        }
        Ok(())
    }

    fn device(&self) -> Device {
        self.device.clone()
    }
}

fn temporal_batch() -> TrainBatch {
    let global = GlobalLatent::new(Tensor::new([1, 2], vec![1.0, -1.0]).unwrap()).unwrap();
    let temporal = helena::TemporalLatent::new(
        Tensor::new([2, 3], vec![0.1, 0.2, 0.3, 0.4, 0.5, 0.6]).unwrap(),
    )
    .unwrap();
    TrainBatch {
        conditioning: CoreConditioning::new()
            .with_global(global)
            .with_temporal(temporal),
        target: target2([0.2, -0.1]),
    }
}

fn window(target: [f32; 2]) -> TrainBatch {
    TrainBatch {
        conditioning: cond(&[1.0, -1.0]),
        target: target2(target),
    }
}

#[test]
fn per_snr_rejects_f64_misplaced_and_misshapen_velocities() {
    struct InvalidVelocity(BurnTensor<2>);

    impl Denoiser for InvalidVelocity {
        fn forward(
            &self,
            _: BurnTensor<2>,
            _: NoiseLevel,
            _: Conditioning,
        ) -> helena::Result<BurnTensor<2>> {
            Ok(self.0.clone())
        }

        fn dims(&self) -> (usize, usize, usize) {
            (2, 2, 4)
        }

        fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
            Ok(())
        }

        fn device(&self) -> Device {
            helena_model::cpu_device()
        }
    }

    let valid = BurnTensor::<2>::zeros([1, 2], &helena_model::cpu_device());
    for (output, expected) in [
        (valid.clone().cast(burn::tensor::DType::F64), "F32"),
        (valid.clone().autodiff(), "autodiff"),
        (valid.reshape([2, 1]), "shape"),
    ] {
        let prior = DiffusionPrior {
            denoiser: InvalidVelocity(output),
            normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
                .unwrap(),
            schedule: CosineSchedule::default(),
            time_base: latent_clock(2),
        };
        let err = per_snr_loss_curve(
            &prior,
            &[vec![one_batch()]],
            &[0.5],
            NonZeroUsize::new(1).unwrap(),
            0,
            &bootstrap(),
        )
        .unwrap_err();
        assert!(
            matches!(&err, Error::Validation(message) if message.contains(expected)),
            "expected {expected} rejection, got {err:?}"
        );
    }
}

#[test]
fn per_snr_rejects_mapped_unet_projection_before_evaluation() {
    use burn::module::{Module, ModuleMapper, Param};
    use burn::tensor::DType;

    struct CastEmbedding;
    impl ModuleMapper for CastEmbedding {
        fn map_float<const D: usize>(
            &mut self,
            param: Param<BurnTensor<D>>,
        ) -> Param<BurnTensor<D>> {
            // The embedding input joins four time features and two clip features.
            if D == 2 && param.dims().contains(&6) {
                param.map(|weight| weight.cast(DType::F64))
            } else {
                param
            }
        }
    }

    let device = helena_model::cpu_device();
    let denoiser = helena_model::UNetDenoiserConfig::new(2, 2, 4)
        .with_base_channels(8)
        .with_channel_mults(vec![1])
        .with_emb_dim(16)
        .init(&device)
        .map(&mut CastEmbedding);
    assert!(helena_model::same_execution_device(
        &denoiser.device(),
        &device
    ));
    let prior = DiffusionPrior {
        denoiser,
        normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    };
    let result = per_snr_loss_curve(
        &prior,
        &[vec![one_batch()]],
        &[0.5],
        NonZeroUsize::new(1).unwrap(),
        0,
        &bootstrap(),
    );
    assert!(
        matches!(result, Err(Error::Validation(message)) if message.contains("parameter") && message.contains("F64"))
    );
}

#[test]
fn per_snr_rejects_an_autodiff_backbone() {
    let prior = DiffusionPrior {
        denoiser: ZeroDenoiser {
            change_dtype: false,
            device: helena_model::cpu_device().autodiff(),
        },
        normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    };
    let err = per_snr_loss_curve(
        &prior,
        &[vec![one_batch()]],
        &[0.5],
        NonZeroUsize::new(1).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(message) if message.contains("autodiff")));
}

#[test]
fn per_snr_curve_rejects_empty_items() {
    let err = per_snr_loss_curve(
        &prior(),
        &[],
        &[0.5],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn per_snr_curve_rejects_an_item_with_no_windows() {
    let err = per_snr_loss_curve(
        &prior(),
        &[vec![one_batch()], vec![]],
        &[0.5],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn per_snr_curve_rejects_empty_gammas() {
    let err = per_snr_loss_curve(
        &prior(),
        &[vec![one_batch()]],
        &[],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn per_snr_curve_marshals_temporal_conditioning() {
    let saw_temporal = Rc::new(Cell::new(false));
    let prior = DiffusionPrior {
        denoiser: TemporalProbe {
            device: helena_model::cpu_device(),
            saw_temporal: saw_temporal.clone(),
        },
        normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    };
    let (curve, intervals) = per_snr_loss_curve(
        &prior,
        &[vec![temporal_batch()]],
        &[0.5],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap();
    assert!(
        saw_temporal.get(),
        "per-SNR drive dropped z_temporal before the cross-attention backbone"
    );
    assert_eq!(intervals.len(), curve.bins().len());
    let populated = intervals.iter().filter(|ci| ci.is_some()).count();
    assert_eq!(
        populated, 1,
        "only the gamma=0.5 bin should carry an interval"
    );
}

#[test]
fn per_snr_curve_rejects_temporal_for_a_clip_only_backbone() {
    let err = per_snr_loss_curve(
        &prior(),
        &[vec![temporal_batch()]],
        &[0.5],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Unsupported(_)), "got {err:?}");
}

#[test]
fn per_snr_curve_rejects_normalization_denoiser_mismatch() {
    let prior = DiffusionPrior {
        denoiser: mlp_denoiser(),
        normalization: LatentNorm::new(vec![0.0; 3], vec![1.0; 3], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    };
    let err = per_snr_loss_curve(
        &prior,
        &[vec![one_batch()]],
        &[0.5],
        NonZeroUsize::new(4).unwrap(),
        0,
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Shape { .. }), "got {err:?}");
}

#[test]
fn per_snr_curve_clusters_windows_by_item() {
    let w1 = window([3.0, 3.0]);
    let w2 = window([0.1, 0.1]);
    let gammas = [0.3f32, 0.6];
    let bins = NonZeroUsize::new(1).unwrap();
    let prior = DiffusionPrior {
        denoiser: ZeroDenoiser {
            change_dtype: false,
            device: helena_model::cpu_device(),
        },
        normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
            .unwrap(),
        schedule: CosineSchedule::default(),
        time_base: latent_clock(2),
    };

    let (one_item, one_ci) = per_snr_loss_curve(
        &prior,
        &[vec![w1.clone(), w2.clone()]],
        &gammas,
        bins,
        0,
        &bootstrap(),
    )
    .unwrap();
    let (split, split_ci) = per_snr_loss_curve(
        &prior,
        &[vec![w1], vec![w2]],
        &gammas,
        bins,
        0,
        &bootstrap(),
    )
    .unwrap();

    assert_eq!(one_item, split);
    assert_eq!(one_ci.len(), 1);
    assert_eq!(
        one_ci[0].unwrap().point(),
        split_ci[0].unwrap().point(),
        "the pooled bin mean is grouping-invariant"
    );
    assert_ne!(
        one_ci, split_ci,
        "windows grouped by item must cluster differently than split across items"
    );
}

#[cfg(not(target_family = "wasm"))]
impl DenoiserConfig for ZeroDenoiser {
    type Denoiser = Self;

    fn build_denoiser(&self, _: &Device) -> Self {
        self.clone()
    }

    fn dims(&self) -> (usize, usize, usize) {
        Denoiser::dims(self)
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn parameter_free_prior_locks_f32_after_reload() {
    use crate::checkpoint::{DiffusionCheckpointMeta, load_diffusion_prior};

    crate::runtime::with_fresh_device(|mut device| {
        let dir = tempfile::tempdir().unwrap();
        let model = ZeroDenoiser {
            device: device.clone(),
            change_dtype: false,
        };
        let fp = serde_json::json!(helena::provenance::sha256_hex(b"zero"));
        let recipe = serde_json::from_value(fp).unwrap();
        let norm = LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS).unwrap();
        let path = dir.path();
        let schedule = CosineSchedule::default();
        DiffusionCheckpointMeta::save_denoiser(path, &model, &norm, schedule, "zero", 0, recipe)
            .unwrap();
        load_diffusion_prior(path, &model, &recipe, latent_clock(2), &device).unwrap();
        assert!(matches!(
            device.configure(FloatDType::F64),
            Err(burn::tensor::DeviceError::AlreadyInitialized { .. })
        ));
    });
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn per_snr_rechecks_f32_before_parameter_free_forward() {
    crate::runtime::with_fresh_device(|device| {
        let prior = DiffusionPrior {
            denoiser: ZeroDenoiser {
                device,
                change_dtype: true,
            },
            normalization: LatentNorm::new(vec![0.0; 2], vec![1.0; 2], LatentNorm::DEFAULT_EPS)
                .unwrap(),
            schedule: Default::default(),
            time_base: latent_clock(2),
        };
        let result = per_snr_loss_curve(
            &prior,
            &[vec![one_batch()]],
            &[0.5],
            NonZeroUsize::new(1).unwrap(),
            0,
            &bootstrap(),
        );
        assert!(
            matches!(result, Err(Error::Validation(msg)) if msg.contains("per-SNR evaluation requires F32"))
        );
    });
}

//! Isolated-process regression for narrow default integer dtype (`I8`, both plain
//! and `Autodiff`) and `F64`-default device handling in `TemporalPrior` and its losses.

use std::num::NonZeroU32;

use burn::prelude::*;
use burn::tensor::{DType, FloatDType, IntDType};
use helena::{Error, Fingerprint, RecipeFingerprint, SampleRate, TimeBase};
use helena_model::{
    DiagonalGaussianPrediction, MAX_PRIOR_LOG_STD, MAX_PRIOR_LOSS_INPUT_ABS, TemporalPrior,
    TemporalPriorConfig, TemporalPriorHead, load_temporal_prior, save_temporal_prior,
    temporal_prior_energy_distance, temporal_prior_gaussian_nll, temporal_prior_huber_loss,
};

#[test]
fn temporal_prior_narrow_i8_autodiff_and_f64_default_device_guards() {
    #[allow(deprecated)]
    let mut dev = Device::ndarray();
    dev.configure((FloatDType::F64, IntDType::I8)).unwrap();
    let ad_dev = dev.clone().autodiff();
    // Establish F64 float default and I8 integer default on this process's CPU device.
    let probe_f = Tensor::<1>::zeros([1], &dev);
    let probe_i = Tensor::<1, Int>::zeros([1], &dev);
    assert_eq!(probe_f.dtype(), DType::F64);
    assert_eq!(probe_i.dtype(), DType::I8);

    // 256-element valid and invalid inputs on an autodiff device must never
    // trigger Burn Autodiff's i8-counting `bool_all` panic.
    let zero_256 = Tensor::<4>::zeros([1, 1, 16, 16], &ad_dev);
    let ok_256 = Tensor::<4>::ones([1, 1, 16, 16], &ad_dev).require_grad();
    let bad_256 = Tensor::<4>::full([1, 1, 16, 16], MAX_PRIOR_LOSS_INPUT_ABS * 2.0, &ad_dev);
    let bad_ls_256 = Tensor::<4>::full([1, 1, 16, 16], MAX_PRIOR_LOG_STD + 1.0, &ad_dev);

    assert!(temporal_prior_huber_loss(ok_256.clone(), zero_256.clone(), 1.0).is_ok());
    assert!(temporal_prior_huber_loss(bad_256.clone(), zero_256.clone(), 1.0).is_err());

    let g_ok = DiagonalGaussianPrediction {
        mean: ok_256.clone(),
        log_std: zero_256.clone(),
    };
    let g_bad_mean = DiagonalGaussianPrediction {
        mean: bad_256.clone(),
        log_std: zero_256.clone(),
    };
    let g_bad_ls = DiagonalGaussianPrediction {
        mean: zero_256.clone(),
        log_std: bad_ls_256,
    };
    assert!(temporal_prior_gaussian_nll(&g_ok, zero_256.clone()).is_ok());
    assert!(temporal_prior_gaussian_nll(&g_bad_mean, zero_256.clone()).is_err());
    assert!(temporal_prior_gaussian_nll(&g_bad_ls, zero_256.clone()).is_err());

    let ok_samples = ok_256.unsqueeze_dim::<5>(1).repeat_dim(1, 2);
    let bad_samples = bad_256.unsqueeze_dim::<5>(1).repeat_dim(1, 2);
    assert!(temporal_prior_energy_distance(ok_samples, zero_256.clone()).is_ok());
    assert!(temporal_prior_energy_distance(bad_samples, zero_256).is_err());

    // On an i8-default Autodiff backend with history_blocks=1 and 128 model channels
    // (exceeding i8::MAX in cache checks), 128 blocks succeed across softmax + Gaussian
    // projection validation, while 129 blocks (max index 128 > i8::MAX) fail closed.
    let seq_cfg = TemporalPriorConfig::new(2, 1, 1, TemporalPriorHead::DiagonalGaussian)
        .with_local_channels(4)
        .with_model_channels(128)
        .with_heads(4)
        .with_mlp_channels(16);
    let ad_prior = TemporalPrior::try_init(seq_cfg, &ad_dev).unwrap();
    let ok_128 = Tensor::<4>::zeros([1, 128, 1, 2], &ad_dev);
    let pred_128 = ad_prior.forward_gaussian(ok_128).unwrap();
    assert_eq!(pred_128.mean.dtype(), DType::F64);
    let over_129 = Tensor::<4>::zeros([1, 129, 1, 2], &ad_dev);
    assert!(ad_prior.forward_gaussian(over_129).is_err());

    // Streaming requires F32 on both plain and autodiff devices.
    let cfg = TemporalPriorConfig::new(4, 3, 3, TemporalPriorHead::DeterministicHuber)
        .with_local_channels(8)
        .with_model_channels(16)
        .with_heads(4)
        .with_mlp_channels(24);
    let clock = TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(32).unwrap(),
    );
    let f64_prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
    assert!(f64_prior.open_session(clock, 1).is_err());
    let ad_f64_prior = TemporalPrior::try_init(cfg.clone(), &ad_dev).unwrap();
    assert!(ad_f64_prior.open_session(clock, 1).is_err());

    // Checkpoint save and reload on an F64-default device fail closed with explicit F32 errors.
    let recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(Fingerprint::of(&"f64-r").unwrap())).unwrap();
    let codec_fp = Fingerprint::of(&"f64-codec").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let target = dir.path().join("f64-save");
    assert!(
        save_temporal_prior(&target, &ad_f64_prior, "f64", 1, recipe, codec_fp, clock).is_err()
    );
    assert!(!target.exists());
    let load_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock, &cfg, &dev).unwrap_err();
    assert!(
        matches!(&load_err, Error::Checkpoint(msg) if msg.contains("F32")),
        "expected F32 checkpoint dtype error, got {load_err:?}"
    );
}

use std::num::NonZeroU32;

use burn::module::{ModuleMapper, ModuleVisitor, Param};
use burn::prelude::*;
use burn::tensor::{DType, TensorData};
use helena::{Error, SampleRate, TimeBase};

use super::*;

struct ConstantWeights(f32);

impl ModuleMapper for ConstantWeights {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let val = self.0;
        param.map(|t| Tensor::full(t.dims(), val, &t.device()))
    }
}

fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).expect("valid rate"),
        NonZeroU32::new(32).expect("nonzero stride"),
    )
}

fn tiny_config(head: TemporalPriorHead) -> TemporalPriorConfig {
    TemporalPriorConfig::new(4, 3, 3, head)
        .with_local_channels(8)
        .with_model_channels(16)
        .with_heads(4)
        .with_mlp_channels(24)
}

fn deterministic_blocks(num_blocks: usize, frames: usize, dim: usize) -> Vec<f32> {
    (0..(num_blocks * frames * dim))
        .map(|i| ((i as f32) * 0.37).sin() * 0.5)
        .collect()
}

fn s4(v: f32, dev: &Device) -> Tensor<4> {
    t4(vec![v], [1, 1, 1, 1], dev)
}

fn t4(v: Vec<f32>, shape: [usize; 4], dev: &Device) -> Tensor<4> {
    Tensor::<4>::from_data(TensorData::new(v, shape), dev)
}

fn t5(v: Vec<f32>, shape: [usize; 5], dev: &Device) -> Tensor<5> {
    Tensor::<5>::from_data(TensorData::new(v, shape), dev)
}

fn vec_f32<const D: usize>(t: Tensor<D>) -> Vec<f32> {
    t.into_data().try_to_vec::<f32>().unwrap()
}

fn max_abs_diff_finite(a: &[f32], b: &[f32]) -> f32 {
    assert_eq!(a.len(), b.len());
    let mut best = 0.0f32;
    for (&x, &y) in a.iter().zip(b) {
        assert!(x.is_finite() && y.is_finite(), "non-finite value: {x}, {y}");
        let d = (x - y).abs();
        if d > best {
            best = d;
        }
    }
    best
}

#[test]
fn same_hardware_different_autodiff_modes_fail_before_execution() {
    let plain = crate::cpu_device();
    let ad = plain.clone().autodiff();
    let prior = TemporalPrior::try_init(
        tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 2 }),
        &ad,
    )
    .unwrap();
    let blocks = |device: &Device| Tensor::zeros([1, 2, 3, 4], device);
    let noise = Tensor::zeros([1, 2, 2, 2], &plain);
    assert!(prior.forward_context(blocks(&plain)).is_err());
    assert!(prior.forward_energy_samples(blocks(&ad), noise).is_err());
    assert!(temporal_prior_huber_loss(blocks(&ad), blocks(&plain), 1.0).is_err());
    let gaussian = DiagonalGaussianPrediction {
        mean: blocks(&ad),
        log_std: blocks(&plain),
    };
    assert!(temporal_prior_gaussian_nll(&gaussian, blocks(&ad)).is_err());
    let samples = Tensor::zeros([1, 2, 2, 3, 4], &ad);
    assert!(temporal_prior_energy_distance(samples, blocks(&plain)).is_err());

    struct Mixed;
    impl ModuleMapper for Mixed {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            if D == 1 {
                param.map(Tensor::without_autodiff)
            } else {
                param
            }
        }
    }
    assert!(prior.map(&mut Mixed).open_session(clock(), 1).is_err());
}

#[test]
fn config_block_rng_dtype_and_workload_validation_fail_closed() {
    let dev = crate::cpu_device().autodiff();
    for head in [
        TemporalPriorHead::DeterministicHuber,
        TemporalPriorHead::DiagonalGaussian,
        TemporalPriorHead::EnergyDistance { noise_dim: 8 },
    ] {
        let cfg = tiny_config(head);
        assert!(cfg.validate().is_ok());
        let prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
        assert_eq!(cfg.parameter_elements().unwrap(), prior.num_params());
        let roundtrip: TemporalPriorConfig =
            serde_json::from_str(&serde_json::to_string(&cfg).unwrap()).unwrap();
        assert_eq!(roundtrip, cfg);
    }

    let ok = tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 8 });
    assert!(
        ok.clone()
            .with_model_channels(1)
            .with_heads(1)
            .validate()
            .is_err()
    );
    for mutate in [
        (|c: &mut TemporalPriorConfig| c.model_channels = 15) as fn(&mut TemporalPriorConfig),
        |c| c.head = TemporalPriorHead::EnergyDistance { noise_dim: 0 },
        |c| c.max_abs_latent = Some(f32::NAN),
        |c| c.max_abs_latent = Some(-1.0),
    ] {
        let mut bad = ok.clone();
        mutate(&mut bad);
        assert!(bad.validate().is_err());
    }

    let err: std::result::Result<TemporalPriorConfig, _> = serde_json::from_str(
        r#"{"latent_dim":4,"block_frames":3,"history_blocks":3,"local_channels":8,"model_channels":16,"heads":4,"mlp_channels":24,"head":{"type":"deterministic_huber","noise_dim":4}}"#,
    );
    assert!(err.is_err());

    // Serde max_abs_latent boundary: omitted -> None, valid -> Some(v), explicit null -> Err,
    // non-finite/non-positive -> rejected at both serialize and deserialize.
    let base_json = r#"{"latent_dim":4,"block_frames":3,"history_blocks":3,"local_channels":8,"model_channels":16,"heads":4,"mlp_channels":24,"head":{"type":"deterministic_huber"}}"#;
    let omitted: TemporalPriorConfig = serde_json::from_str(base_json).unwrap();
    assert_eq!(omitted.max_abs_latent, None);
    let with_bound = omitted.clone().with_max_abs_latent(Some(8.0));
    let bound_json = serde_json::to_string(&with_bound).unwrap();
    assert_eq!(
        serde_json::from_str::<TemporalPriorConfig>(&bound_json).unwrap(),
        with_bound
    );
    let base_val: serde_json::Value = serde_json::from_str(base_json).unwrap();
    for bad_root in [
        serde_json::Value::Null,
        serde_json::json!(0.0),
        serde_json::json!(-1.0),
    ] {
        let mut obj = base_val.clone();
        obj.as_object_mut()
            .unwrap()
            .insert("max_abs_latent".to_owned(), bad_root);
        let raw_json = serde_json::to_string(&obj).unwrap();
        let err = serde_json::from_str::<TemporalPriorConfig>(&raw_json).unwrap_err();
        assert!(
            !err.to_string().contains("unknown field"),
            "expected root max_abs_latent error, got: {err}"
        );
    }
    for bad_v in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 0.0, -2.0] {
        let bad_cfg = omitted.clone().with_max_abs_latent(Some(bad_v));
        assert!(serde_json::to_string(&bad_cfg).is_err());
    }

    // AcceptedBlock rejects zero dimensions and non-finite scalars (with or without bound).
    assert!(AcceptedBlock::from_parts(clock(), 0, 0, 4, Vec::new(), None).is_err());
    assert!(AcceptedBlock::from_parts(clock(), 0, 3, 0, Vec::new(), None).is_err());
    for bad_scalar in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut vals = vec![0.0f32; 12];
        vals[5] = bad_scalar;
        for bnd in [None, Some(10.0)] {
            assert!(matches!(
                AcceptedBlock::from_parts(clock(), 0, 3, 4, vals.clone(), bnd),
                Err(Error::NonFinite { .. })
            ));
        }
    }

    // Dimensionally valid Gaussian config exceeding MAX_PRIOR_PARAMETER_ELEMENTS fails closed.
    let huge_param_cfg = TemporalPriorConfig::new(256, 64, 4, TemporalPriorHead::DiagonalGaussian)
        .with_local_channels(16)
        .with_model_channels(64)
        .with_heads(4)
        .with_mlp_channels(2048);
    assert!(huge_param_cfg.parameter_elements().unwrap() > MAX_PRIOR_PARAMETER_ELEMENTS);
    assert!(huge_param_cfg.validate().is_err());
    assert!(TemporalPrior::try_init(huge_param_cfg, &dev).is_err());

    // Bounded RNG draw rejects usize::MAX without advancing state.
    let mut rng = PriorRngState::from_seed(11);
    let snap = rng.clone();
    assert!(rng.draw_standard_normal(usize::MAX).is_err());
    assert_eq!(rng, snap);

    // Padded local-conv input budget rejects batch=65536, blocks=4, frames=1, latent_dim=256
    // (65536 * 3 * 3 * 256 = 150,994,944 > 64M) without allocating the oversized tensor.
    let wide_cfg = TemporalPriorConfig::new(256, 1, 2, TemporalPriorHead::DeterministicHuber)
        .with_local_channels(16)
        .with_model_channels(16)
        .with_heads(4)
        .with_mlp_channels(16);
    let wide_prior = TemporalPrior::try_init(wide_cfg, &dev).unwrap();
    assert!(wide_prior.check_sequence_workload(65_536, 4, 1).is_err());

    // Runtime DType::F64 mismatches fail closed across forward, energy noise, and all three losses.
    let det =
        TemporalPrior::try_init(tiny_config(TemporalPriorHead::DeterministicHuber), &dev).unwrap();
    let f64_blocks = Tensor::<4>::zeros([1, 2, 3, 4], &dev).cast(DType::F64);
    assert!(det.forward_deterministic(f64_blocks.clone()).is_err());

    let ed = TemporalPrior::try_init(
        tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 8 }),
        &dev,
    )
    .unwrap();
    let f32_blocks = Tensor::<4>::zeros([1, 2, 3, 4], &dev);
    let f64_noise = Tensor::<4>::zeros([1, 2, 2, 8], &dev).cast(DType::F64);
    assert!(
        ed.forward_energy_samples(f32_blocks.clone(), f64_noise)
            .is_err()
    );

    assert!(temporal_prior_huber_loss(f32_blocks.clone(), f64_blocks.clone(), 1.0).is_err());
    let g_ok = DiagonalGaussianPrediction {
        mean: f32_blocks.clone(),
        log_std: f32_blocks.clone(),
    };
    assert!(temporal_prior_gaussian_nll(&g_ok, f64_blocks.clone()).is_err());
    let g_bad_std = DiagonalGaussianPrediction {
        mean: f32_blocks.clone(),
        log_std: f64_blocks.clone(),
    };
    assert!(temporal_prior_gaussian_nll(&g_bad_std, f32_blocks.clone()).is_err());
    let s_f32 = f32_blocks.clone().unsqueeze_dim::<5>(1).repeat_dim(1, 2);
    assert!(temporal_prior_energy_distance(s_f32, f64_blocks).is_err());

    // Low-precision float dtypes fail closed before exp(12) overflow or eps^2 underflow,
    // while F32 and true DType::F64 tensors are accepted across all three losses.
    for low_prec in [DType::F16, DType::BF16, DType::Flex32] {
        assert!(super::model::require_full_precision_float("loss", low_prec).is_err());
    }
    for high_prec in [DType::F32, DType::F64] {
        assert!(super::model::require_full_precision_float("loss", high_prec).is_ok());
    }
    let half_ln_2pi_f64 = 0.5 * (2.0 * std::f64::consts::PI).ln();
    let f64_zero = Tensor::<4>::zeros([1, 1, 2, 2], &dev).cast(DType::F64);
    let f64_ones = Tensor::<4>::ones([1, 1, 2, 2], &dev).cast(DType::F64);
    let f64_log_std = Tensor::<4>::full([1, 1, 2, 2], MIN_PRIOR_LOG_STD, &dev).cast(DType::F64);
    assert_eq!(f64_zero.dtype(), DType::F64);
    let huber_f64 = temporal_prior_huber_loss(f64_ones, f64_zero.clone(), 1.0).unwrap();
    assert_eq!(huber_f64.dtype(), DType::F64);
    assert!((huber_f64.into_data().try_to_vec::<f64>().unwrap()[0] - 0.5).abs() <= 1e-12);
    let g_f64 = DiagonalGaussianPrediction {
        mean: f64_zero.clone(),
        log_std: f64_log_std,
    };
    let nll_f64 = temporal_prior_gaussian_nll(&g_f64, f64_zero.clone()).unwrap();
    assert_eq!(nll_f64.dtype(), DType::F64);
    assert!(
        (nll_f64.into_data().try_to_vec::<f64>().unwrap()[0]
            - (f64::from(MIN_PRIOR_LOG_STD) + half_ln_2pi_f64))
            .abs()
            <= 1e-14
    );
    // F64 Gaussian NLL exact reference & repeated-batch invariance (1 vs 3 zero scalars).
    for count in [1usize, 3usize] {
        let z = Tensor::<4>::zeros([count, 1, 1, 1], &dev).cast(DType::F64);
        let g = DiagonalGaussianPrediction {
            mean: z.clone(),
            log_std: z.clone(),
        };
        let v = temporal_prior_gaussian_nll(&g, z)
            .unwrap()
            .into_data()
            .try_to_vec::<f64>()
            .unwrap()[0];
        assert!(
            (v - half_ln_2pi_f64).abs() <= 1e-14,
            "F64 NLL count={count} mismatch: {v} vs {half_ln_2pi_f64}"
        );
    }
    // Coincident Energy Distance in F64 is bit-exact 0.0 with exact 0.0 autodiff gradients.
    let y_f64_ad = t4(vec![1.0, -0.5, 0.25, 0.0], [1, 1, 2, 2], &dev).cast(DType::F64);
    let s_f64_ad = y_f64_ad
        .clone()
        .unsqueeze_dim::<5>(1)
        .repeat_dim(1, 2)
        .detach()
        .require_grad();
    let ed_f64 = temporal_prior_energy_distance(s_f64_ad.clone(), y_f64_ad).unwrap();
    assert_eq!(ed_f64.dtype(), DType::F64);
    assert_eq!(
        ed_f64.clone().into_data().try_to_vec::<f64>().unwrap()[0],
        0.0
    );
    let ed_f64_dx = s_f64_ad
        .grad(&ed_f64.backward())
        .unwrap()
        .into_data()
        .try_to_vec::<f64>()
        .unwrap();
    assert!(ed_f64_dx.iter().all(|&v| v == 0.0));

    // Uniformly or selectively F64-mapped model parameters on an F32-default device must
    // fail closed before age/padding/KV projection rather than panicking on mixed-dtype ops.
    let f64_prior = det.clone().map(&mut CastToF64);
    let f64_one_block = Tensor::<4>::zeros([1, 1, 3, 4], &dev).cast(DType::F64);
    assert_eq!(f64_one_block.dtype(), DType::F64);
    assert!(f64_prior.forward_deterministic(f64_one_block).is_err());
    assert!(f64_prior.open_session(clock(), 1).is_err());

    let mixed_prior = det.clone().map(&mut CastFirst2dToF64(false));
    let f32_one_block = Tensor::<4>::zeros([1, 1, 3, 4], &dev);
    assert!(mixed_prior.forward_deterministic(f32_one_block).is_err());
    assert!(mixed_prior.open_session(clock(), 1).is_err());

    // stable_softplus must match ln(1 + exp(x)) and exact derivative sigmoid(x) across
    // extreme negative, small negative (-20 in F32), zero, and extreme positive inputs.
    let sp_in = Tensor::<1>::from_data(
        TensorData::new(vec![-100.0f32, -20.0, 0.0, 100.0], [4]),
        &dev,
    )
    .require_grad();
    let sp_out = super::model::stable_softplus(sp_in.clone());
    let sp_vals = sp_out.clone().into_data().try_to_vec::<f32>().unwrap();
    let exp_m20 = (-20.0f32).exp();
    assert!(sp_vals[0].abs() <= 1e-6);
    assert!(sp_vals[1] > 0.0 && (sp_vals[1] - exp_m20).abs() <= 1e-12);
    assert!((sp_vals[2] - 2.0f32.ln()).abs() <= 1e-6);
    assert!((sp_vals[3] - 100.0).abs() <= 1e-5);
    let sp_dx = vec_f32(sp_in.grad(&sp_out.sum().backward()).unwrap());
    assert!(sp_dx[0].abs() <= 1e-6);
    assert!(sp_dx[1] > 0.0 && (sp_dx[1] - exp_m20).abs() <= 1e-12);
    assert!((sp_dx[2] - 0.5).abs() <= 1e-6);
    assert!((sp_dx[3] - 1.0).abs() <= 1e-6);

    // Overflowing future block (f32::MAX) with deterministic 2.0 weights guarantees overflow
    // and fails closed in parallel forward_context rather than contaminating earlier positions.
    let det_overflow = det.map(&mut ConstantWeights(2.0));
    let mut overflow_seq = vec![0.1f32; 3 * 3 * 4];
    overflow_seq[12..24].fill(f32::MAX);
    assert!(
        det_overflow
            .forward_deterministic(t4(overflow_seq, [1, 3, 3, 4], &dev))
            .is_err()
    );

    // Extreme finite raw_age_slope values (+/-100) stay finite with full vs. streaming parity
    // across multiple committed blocks (non-zero relative ages).
    let extreme_slope_prior =
        TemporalPrior::try_init(tiny_config(TemporalPriorHead::DeterministicHuber), &dev)
            .unwrap()
            .map(&mut ExtremeSlopeMapper(vec![100.0, -100.0, 50.0, -50.0]));
    let raw_s = deterministic_blocks(4, 3, 4);
    let seq_s = t4(raw_s.clone(), [1, 4, 3, 4], &dev);
    let par_s = vec_f32(extreme_slope_prior.forward_deterministic(seq_s).unwrap());
    assert!(par_s.iter().all(|v| v.is_finite()));
    let mut sess_s = extreme_slope_prior.open_session(clock(), 1).unwrap();
    for b in 0..4usize {
        let p = sess_s.propose_next_block().unwrap();
        assert!(max_abs_diff_finite(p.proposed().values(), &par_s[b * 12..(b + 1) * 12]) <= 1e-5);
        p.discard();
        let blk = AcceptedBlock::from_parts(
            clock(),
            b as u64,
            3,
            4,
            raw_s[b * 12..(b + 1) * 12].to_vec(),
            None,
        )
        .unwrap();
        sess_s.ingest_committed_block(&blk).unwrap();
    }

    // 2D-flattened linear projections keep batched backward weight gradients [in, out] bounded.
    let big_ed_cfg = TemporalPriorConfig::new(
        16,
        32,
        4,
        TemporalPriorHead::EnergyDistance { noise_dim: 32 },
    )
    .with_local_channels(16)
    .with_model_channels(64)
    .with_heads(4)
    .with_mlp_channels(2048);
    let big_ed = TemporalPrior::try_init(big_ed_cfg, &dev).unwrap();
    assert!(big_ed.check_sequence_workload(128, 2, 8).is_ok());
    let small_ed = TemporalPrior::try_init(
        tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 8 }),
        &dev,
    )
    .unwrap();
    let bx = t4(deterministic_blocks(4, 3, 4), [2, 2, 3, 4], &dev);
    let mut z_rng = PriorRngState::from_seed(19);
    let bz = t4(
        z_rng.draw_standard_normal(2 * 3 * 2 * 8).unwrap(),
        [2, 3, 2, 8],
        &dev,
    );
    let bs = small_ed.forward_energy_samples(bx.clone(), bz).unwrap();
    let bl = temporal_prior_energy_distance(bs, bx).unwrap();
    let grads = bl.backward();
    let mut audit = GradAudit {
        grads: &grads,
        total: 0,
        present: 0,
        nonzero: 0,
    };
    small_ed.visit(&mut audit);
    assert!(audit.total > 10 && audit.present == audit.total && audit.nonzero == audit.total);
}

struct GradAudit<'a> {
    grads: &'a burn::tensor::Gradients,
    total: usize,
    present: usize,
    nonzero: usize,
}

impl ModuleVisitor for GradAudit<'_> {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        self.total += 1;
        if let Some(g) = param.val().grad(self.grads) {
            self.present += 1;
            let vals = vec_f32(g);
            assert!(vals.iter().all(|v| v.is_finite()), "non-finite param grad");
            if vals.iter().any(|v| v.abs() > 0.0) {
                self.nonzero += 1;
            }
        }
    }
}

struct CastToF64;

impl ModuleMapper for CastToF64 {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        param.map(|t| t.cast(DType::F64))
    }
}

struct CastFirst2dToF64(bool);

impl ModuleMapper for CastFirst2dToF64 {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 && !self.0 {
            self.0 = true;
            param.map(|t| t.cast(DType::F64))
        } else {
            param
        }
    }
}

struct InflateHeadOut(f32);

impl ModuleMapper for InflateHeadOut {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 1 && param.lazy_shape().dims::<1>() == [12] {
            let val = self.0;
            param.map(|t| Tensor::full(t.dims(), val, &t.device()))
        } else {
            param
        }
    }
}

struct InflateGaussianHalf {
    mean_bias: f32,
    log_std_bias: f32,
    conv_scale: f32,
    head_bias_hits: usize,
}

impl ModuleMapper for InflateGaussianHalf {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 1 && param.lazy_shape().dims::<1>() == [24] {
            self.head_bias_hits += 1;
            let mut vals = vec![self.mean_bias; 12];
            vals.extend(vec![self.log_std_bias; 12]);
            param.map(|t| Tensor::from_data(TensorData::new(vals, t.dims()), &t.device()))
        } else if D == 3 && param.lazy_shape().dims::<3>()[2] == 3 {
            let s = self.conv_scale;
            param.map(|t| Tensor::full(t.dims(), s, &t.device()))
        } else {
            param
        }
    }
}

struct ExtremeSlopeMapper(Vec<f32>);

impl ModuleMapper for ExtremeSlopeMapper {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 1 && param.lazy_shape().dims::<1>() == [self.0.len()] {
            let vals = self.0.clone();
            param.map(|t| Tensor::from_data(TensorData::new(vals, t.dims()), &t.device()))
        } else {
            param
        }
    }
}

#[test]
fn full_sequence_matches_streaming_parity_across_all_three_heads_and_fifo_eviction() {
    let dev = crate::cpu_device();
    let num_blocks = 8usize;

    // 1. DeterministicHuber: full == streaming, FIFO eviction, and counterfactual eviction.
    dev.seed(41);
    let det_cfg = tiny_config(TemporalPriorHead::DeterministicHuber);
    let det_prior = TemporalPrior::try_init(det_cfg.clone(), &dev).unwrap();
    let stride = det_cfg.block_frames * det_cfg.latent_dim;
    let raw = deterministic_blocks(num_blocks, det_cfg.block_frames, det_cfg.latent_dim);
    let seq_shape = [1, num_blocks, det_cfg.block_frames, det_cfg.latent_dim];
    let seq = t4(raw.clone(), seq_shape, &dev);
    let full_pred = vec_f32(det_prior.forward_deterministic(seq.clone()).unwrap());
    let mk_truth = |b: usize| {
        AcceptedBlock::from_parts(
            clock(),
            b as u64,
            det_cfg.block_frames,
            det_cfg.latent_dim,
            raw[b * stride..(b + 1) * stride].to_vec(),
            None,
        )
        .unwrap()
    };

    let mut det_sess = det_prior.open_session(clock(), 7).unwrap();
    for b in 0..num_blocks {
        let prop = det_sess.propose_next_block().unwrap();
        assert!(
            max_abs_diff_finite(
                prop.proposed().values(),
                &full_pred[b * stride..(b + 1) * stride]
            ) <= 1e-5
        );
        prop.discard();
        det_sess.ingest_committed_block(&mk_truth(b)).unwrap();
        assert!(det_sess.resident_history_len() <= det_cfg.history_blocks);
    }
    assert_eq!(det_sess.resident_history_len(), det_cfg.history_blocks);

    // Perturbing block 0 must affect prediction 1 AND prediction K (exact oldest retained
    // KV entry at age K-1), and have zero effect once evicted (block >= K + 1), verified
    // in both parallel forward and streaming execution.
    let mut raw_perturbed = raw.clone();
    raw_perturbed[0..stride].iter_mut().for_each(|v| *v += 10.0);
    let full2 = vec_f32(
        det_prior
            .forward_deterministic(t4(raw_perturbed.clone(), seq_shape, &dev))
            .unwrap(),
    );
    let k_idx = det_cfg.history_blocks;
    assert!(max_abs_diff_finite(&full_pred[stride..2 * stride], &full2[stride..2 * stride]) > 1e-4);
    assert!(
        max_abs_diff_finite(
            &full_pred[k_idx * stride..(k_idx + 1) * stride],
            &full2[k_idx * stride..(k_idx + 1) * stride]
        ) > 1e-4,
        "expected prediction K={k_idx} to attend to oldest retained block 0"
    );
    for b in (k_idx + 1)..num_blocks {
        assert!(
            max_abs_diff_finite(
                &full_pred[b * stride..(b + 1) * stride],
                &full2[b * stride..(b + 1) * stride]
            ) <= 1e-6
        );
    }
    let mut s_orig = det_prior.open_session(clock(), 7).unwrap();
    let mut s_pert = det_prior.open_session(clock(), 7).unwrap();
    for b in 0..k_idx {
        s_orig.ingest_committed_block(&mk_truth(b)).unwrap();
        let pert_blk = AcceptedBlock::from_parts(
            clock(),
            b as u64,
            det_cfg.block_frames,
            det_cfg.latent_dim,
            raw_perturbed[b * stride..(b + 1) * stride].to_vec(),
            None,
        )
        .unwrap();
        s_pert.ingest_committed_block(&pert_blk).unwrap();
    }
    let pk_orig = s_orig.propose_next_block().unwrap();
    let pk_pert = s_pert.propose_next_block().unwrap();
    assert!(
        max_abs_diff_finite(pk_orig.proposed().values(), pk_pert.proposed().values()) > 1e-4,
        "streaming prediction K={k_idx} missed oldest retained block 0"
    );
    pk_orig.discard();
    pk_pert.discard();
    s_orig.ingest_committed_block(&mk_truth(k_idx)).unwrap();
    s_pert.ingest_committed_block(&mk_truth(k_idx)).unwrap();
    let pk1_orig = s_orig.propose_next_block().unwrap();
    let pk1_pert = s_pert.propose_next_block().unwrap();
    assert!(
        max_abs_diff_finite(pk1_orig.proposed().values(), pk1_pert.proposed().values()) <= 1e-6,
        "streaming prediction K+1 leaked evicted block 0"
    );
    pk1_orig.discard();
    pk1_pert.discard();
    assert!(
        det_prior
            .forward_context(Tensor::<4>::zeros([1, 1, 2, 4], &dev))
            .is_err()
    );

    // 2. DiagonalGaussian: parallel mean + exp(log_std) * eps == streaming across FIFO eviction.
    dev.seed(43);
    let g_cfg = tiny_config(TemporalPriorHead::DiagonalGaussian);
    let g_prior = TemporalPrior::try_init(g_cfg.clone(), &dev).unwrap();
    let g_pred = g_prior.forward_gaussian(seq.clone()).unwrap();
    let (g_mean, g_log_std) = (vec_f32(g_pred.mean), vec_f32(g_pred.log_std));
    let mut g_rng = PriorRngState::from_seed(314);
    let mut g_sess = g_prior.open_session(clock(), 314).unwrap();
    for b in 0..num_blocks {
        let eps = g_rng.draw_standard_normal(stride).unwrap();
        let expected: Vec<f32> = (0..stride)
            .map(|k| g_mean[b * stride + k] + g_log_std[b * stride + k].exp() * eps[k])
            .collect();
        let prop = g_sess.propose_next_block().unwrap();
        let diff = max_abs_diff_finite(prop.proposed().values(), &expected);
        assert!(
            diff <= 1e-5,
            "gaussian block {b} streaming vs parallel mismatch: {diff}"
        );
        // Commit then verify RNG advancement by matching teacher-forced next step via fresh session:
        // here we discard + ingest truth and advance g_sess.rng via a matching draw check on block 0.
        if b == 0 {
            prop.commit().unwrap();
            assert_eq!(g_sess.rng_state(), &g_rng);
            break;
        }
    }
    // Check full 8-block teacher-forced Gaussian parity using per-step identical seed.
    let mut g_sess2 = g_prior.open_session(clock(), 900).unwrap();
    for b in 0..num_blocks {
        let mut expected_rng = g_sess2.rng_state().clone();
        let eps = expected_rng.draw_standard_normal(stride).unwrap();
        let expected: Vec<f32> = (0..stride)
            .map(|k| g_mean[b * stride + k] + g_log_std[b * stride + k].exp() * eps[k])
            .collect();
        let prop = g_sess2.propose_next_block().unwrap();
        assert!(max_abs_diff_finite(prop.proposed().values(), &expected) <= 1e-5);
        prop.discard();
        g_sess2.ingest_committed_block(&mk_truth(b)).unwrap();
    }

    // 3. EnergyDistance (M = 2): lane 0 matches streaming across FIFO eviction; lane 0 != lane 1.
    dev.seed(47);
    let noise_dim = 8usize;
    let e_cfg = tiny_config(TemporalPriorHead::EnergyDistance { noise_dim });
    let e_prior = TemporalPrior::try_init(e_cfg, &dev).unwrap();
    let mut lane0_noise = Vec::with_capacity(num_blocks * noise_dim);
    let mut lane1_noise = Vec::with_capacity(num_blocks * noise_dim);
    let mut e_sess = e_prior.open_session(clock(), 2718).unwrap();
    let mut streamed_e = Vec::with_capacity(num_blocks);
    let mut lane1_rng = PriorRngState::from_seed(9999);
    for b in 0..num_blocks {
        let mut step_rng = e_sess.rng_state().clone();
        lane0_noise.extend(step_rng.draw_standard_normal(noise_dim).unwrap());
        lane1_noise.extend(lane1_rng.draw_standard_normal(noise_dim).unwrap());
        let prop = e_sess.propose_next_block().unwrap();
        streamed_e.push(prop.proposed().values().to_vec());
        prop.discard();
        e_sess.ingest_committed_block(&mk_truth(b)).unwrap();
    }
    let mut all_noise = lane0_noise;
    all_noise.extend(lane1_noise);
    let noise_tensor = t4(all_noise, [1, 2, num_blocks, noise_dim], &dev);
    let samples = vec_f32(e_prior.forward_energy_samples(seq, noise_tensor).unwrap());
    let lane_stride = num_blocks * stride;
    for b in 0..num_blocks {
        let lane0 = &samples[b * stride..(b + 1) * stride];
        let lane1 = &samples[lane_stride + b * stride..lane_stride + (b + 1) * stride];
        let diff = max_abs_diff_finite(&streamed_e[b], lane0);
        assert!(
            diff <= 1e-5,
            "energy block {b} streaming vs parallel mismatch: {diff}"
        );
        assert!(
            max_abs_diff_finite(lane0, lane1) > 1e-4,
            "energy block {b} ignored noise sample axis"
        );
    }

    // 4. Free-running commit path (deterministic + stochastic Gaussian) matches replaying
    //    committed AcceptedBlocks and tracks RNG advancement across FIFO eviction.
    let mut free_sess = det_prior.open_session(clock(), 55).unwrap();
    let mut replay_sess = det_prior.open_session(clock(), 55).unwrap();
    let mut free_raw = Vec::with_capacity((num_blocks + 1) * stride);
    for _ in 0..num_blocks {
        let committed = free_sess.propose_next_block().unwrap().commit().unwrap();
        free_raw.extend_from_slice(committed.values());
        replay_sess.ingest_committed_block(&committed).unwrap();
    }
    let next_free = free_sess.propose_next_block().unwrap();
    let next_replay = replay_sess.propose_next_block().unwrap();
    assert!(
        max_abs_diff_finite(
            next_free.proposed().values(),
            next_replay.proposed().values()
        ) <= 1e-6
    );
    free_raw.extend_from_slice(next_free.proposed().values());
    let free_seq = t4(
        free_raw,
        [1, num_blocks + 1, det_cfg.block_frames, det_cfg.latent_dim],
        &dev,
    );
    let free_par = vec_f32(det_prior.forward_deterministic(free_seq).unwrap());
    assert!(
        max_abs_diff_finite(
            next_free.proposed().values(),
            &free_par[num_blocks * stride..]
        ) <= 1e-5
    );
    next_free.discard();
    next_replay.discard();

    let mut g_roll = g_prior.open_session(clock(), 4242).unwrap();
    let mut g_track = PriorRngState::from_seed(4242);
    let mut g_committed = Vec::with_capacity(num_blocks * stride);
    for _ in 0..num_blocks {
        let blk = g_roll.propose_next_block().unwrap().commit().unwrap();
        let _ = g_track.draw_standard_normal(stride).unwrap();
        assert_eq!(g_roll.rng_state(), &g_track);
        g_committed.extend_from_slice(blk.values());
    }
    let g_par = g_prior
        .forward_gaussian(t4(
            g_committed.clone(),
            [1, num_blocks, g_cfg.block_frames, g_cfg.latent_dim],
            &dev,
        ))
        .unwrap();
    let (gm, gls) = (vec_f32(g_par.mean), vec_f32(g_par.log_std));
    let mut g_verify_rng = PriorRngState::from_seed(4242);
    for b in 0..num_blocks {
        let eps = g_verify_rng.draw_standard_normal(stride).unwrap();
        let exp: Vec<f32> = (0..stride)
            .map(|k| gm[b * stride + k] + gls[b * stride + k].exp() * eps[k])
            .collect();
        assert!(max_abs_diff_finite(&g_committed[b * stride..(b + 1) * stride], &exp) <= 1e-5);
    }

    // Free-running multi-commit EnergyDistance rollout tracks exact noise_dim RNG
    // advancement across FIFO eviction and matches parallel forward_energy_samples.
    let mut e_roll = e_prior.open_session(clock(), 7171).unwrap();
    let mut e_track = PriorRngState::from_seed(7171);
    let mut e_committed = Vec::with_capacity(num_blocks * stride);
    let mut e_noise = Vec::with_capacity(num_blocks * noise_dim);
    for _ in 0..num_blocks {
        let blk = e_roll.propose_next_block().unwrap().commit().unwrap();
        e_noise.extend(e_track.draw_standard_normal(noise_dim).unwrap());
        assert_eq!(e_roll.rng_state(), &e_track);
        e_committed.extend_from_slice(blk.values());
    }
    let e_par = vec_f32(
        e_prior
            .forward_energy_samples(
                t4(
                    e_committed.clone(),
                    [1, num_blocks, det_cfg.block_frames, det_cfg.latent_dim],
                    &dev,
                ),
                t4(e_noise, [1, 1, num_blocks, noise_dim], &dev),
            )
            .unwrap(),
    );
    assert!(max_abs_diff_finite(&e_committed, &e_par) <= 1e-5);

    // 5. Multi-item batch (batch = 2) parallel forward matches two independent streaming
    //    sessions across FIFO eviction, proving batch-axis isolation and reshaping.
    let raw_b0 = deterministic_blocks(num_blocks, det_cfg.block_frames, det_cfg.latent_dim);
    let raw_b1: Vec<f32> = raw_b0.iter().map(|v| -0.7 * v + 0.15).collect();
    let mut batch2_raw = raw_b0.clone();
    batch2_raw.extend_from_slice(&raw_b1);
    let batch2_pred = vec_f32(
        det_prior
            .forward_deterministic(t4(
                batch2_raw,
                [2, num_blocks, det_cfg.block_frames, det_cfg.latent_dim],
                &dev,
            ))
            .unwrap(),
    );
    let item_stride = num_blocks * stride;
    for (item_idx, item_raw) in [&raw_b0, &raw_b1].into_iter().enumerate() {
        let mut s = det_prior
            .open_session(clock(), 100 + item_idx as u64)
            .unwrap();
        for b in 0..num_blocks {
            let p = s.propose_next_block().unwrap();
            let off = item_idx * item_stride + b * stride;
            assert!(
                max_abs_diff_finite(p.proposed().values(), &batch2_pred[off..off + stride]) <= 1e-5
            );
            p.discard();
            let blk = AcceptedBlock::from_parts(
                clock(),
                b as u64,
                det_cfg.block_frames,
                det_cfg.latent_dim,
                item_raw[b * stride..(b + 1) * stride].to_vec(),
                None,
            )
            .unwrap();
            s.ingest_committed_block(&blk).unwrap();
        }
    }
}

#[test]
fn strict_zero_target_block_leakage_and_detached_autodiff_streaming() {
    let dev = crate::cpu_device().autodiff();
    dev.seed(99);
    let cfg = tiny_config(TemporalPriorHead::DeterministicHuber);
    let prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
    let num_blocks = 5usize;
    let raw = deterministic_blocks(num_blocks, cfg.block_frames, cfg.latent_dim);
    let x = t4(raw, [1, num_blocks, cfg.block_frames, cfg.latent_dim], &dev).require_grad();
    let pred = prior.forward_deterministic(x.clone()).unwrap();
    let x_grad = vec_f32(
        x.grad(&pred.narrow(1, 2, 1).powf_scalar(2.0).sum().backward())
            .unwrap(),
    );
    assert!(x_grad.iter().all(|v| v.is_finite()));
    let stride = cfg.block_frames * cfg.latent_dim;
    let past_grad = x_grad[0..2 * stride]
        .iter()
        .map(|v| v.abs())
        .fold(0.0, f32::max);
    let fut_grad = x_grad[2 * stride..]
        .iter()
        .map(|v| v.abs())
        .fold(0.0, f32::max);
    assert!(past_grad > 0.0 && fut_grad == 0.0);

    let mut session = prior.open_session(clock(), 3).unwrap();
    for _ in 0..5 {
        let _ = session.propose_next_block().unwrap().commit().unwrap();
    }
    assert_eq!(session.resident_history_len(), cfg.history_blocks);
    assert!(!session.current_embed.is_require_grad());
    assert!(
        session
            .memory
            .iter()
            .all(|r| !r.key.is_require_grad() && !r.value.is_require_grad())
    );
}

#[test]
fn transactional_rollback_non_weakening_bounds_and_nonfinite_cache_abort() {
    let dev = crate::cpu_device();
    dev.seed(13);
    for head in [
        TemporalPriorHead::DiagonalGaussian,
        TemporalPriorHead::EnergyDistance { noise_dim: 8 },
    ] {
        let tight_cfg = tiny_config(head).with_max_abs_latent(Some(1e-9));
        let tight_prior = TemporalPrior::try_init(tight_cfg, &dev).unwrap();
        let mut tight_session = tight_prior.open_session(clock(), 555).unwrap();
        let tight_rng = tight_session.rng_state().clone();
        for bnd in [None, Some(100.0)] {
            let p = tight_session.propose_next_block().unwrap();
            assert!(p.proposed().clone().accept(clock(), 0, 3, 4, bnd).is_err());
            assert!(p.commit_with_bound(bnd).is_err());
            assert_eq!(tight_session.committed_blocks(), 0);
            assert_eq!(tight_session.rng_state(), &tight_rng);
        }

        let cfg = tiny_config(head).with_max_abs_latent(Some(10.0));
        let prior = TemporalPrior::try_init(cfg, &dev).unwrap();
        let mut session = prior.open_session(clock(), 12345).unwrap();
        let rng_before = session.rng_state().clone();

        let p1 = session.propose_next_block().unwrap();
        let first_vals = p1.proposed().values().to_vec();
        p1.discard();
        assert_eq!(session.committed_blocks(), 0);
        assert_eq!(session.rng_state(), &rng_before);

        let p2 = session.propose_next_block().unwrap();
        assert_eq!(p2.proposed().values(), first_vals.as_slice());
        assert!(p2.commit_with_bound(Some(1e-9)).is_err());
        assert_eq!(session.committed_blocks(), 0);
        assert_eq!(session.rng_state(), &rng_before);

        let p3 = session.propose_next_block().unwrap();
        assert_eq!(p3.proposed().values(), first_vals.as_slice());
        let accepted = p3.commit().unwrap();
        assert_eq!(accepted.block_index(), 0);
        assert_eq!(session.committed_blocks(), 1);
        assert_ne!(session.rng_state(), &rng_before);
    }

    // A finite AcceptedBlock at f32::MAX with deterministic 2.0 weights guarantees overflow in
    // derived embeddings/KV cache, which must fail closed without mutating counter, FIFO, or RNG.
    let unbounded_cfg = tiny_config(TemporalPriorHead::DeterministicHuber);
    let unbounded_prior = TemporalPrior::try_init(unbounded_cfg.clone(), &dev)
        .unwrap()
        .map(&mut ConstantWeights(2.0));
    let mut sess = unbounded_prior.open_session(clock(), 42).unwrap();
    let rng_snap = sess.rng_state().clone();
    let huge = AcceptedBlock::from_parts(
        clock(),
        0,
        unbounded_cfg.block_frames,
        unbounded_cfg.latent_dim,
        vec![f32::MAX; unbounded_cfg.block_frames * unbounded_cfg.latent_dim],
        None,
    )
    .unwrap();
    assert!(matches!(
        sess.ingest_committed_block(&huge),
        Err(Error::NonFinite { .. })
    ));
    assert_eq!(sess.committed_blocks(), 0);
    assert_eq!(sess.resident_history_len(), 1);
    assert_eq!(sess.rng_state(), &rng_snap);

    // Non-finite proposed block (from head_out bias = +Inf) cannot commit or advance state.
    let inf_head_prior = TemporalPrior::try_init(unbounded_cfg, &dev)
        .unwrap()
        .map(&mut InflateHeadOut(f32::INFINITY));
    let mut inf_sess = inf_head_prior.open_session(clock(), 77).unwrap();
    let inf_rng = inf_sess.rng_state().clone();
    let inf_prop = inf_sess.propose_next_block().unwrap();
    assert!(inf_prop.proposed().values().iter().any(|v| !v.is_finite()));
    assert!(matches!(inf_prop.commit(), Err(Error::NonFinite { .. })));
    assert_eq!(inf_sess.committed_blocks(), 0);
    assert_eq!(inf_sess.resident_history_len(), 1);
    assert_eq!(inf_sess.rng_state(), &inf_rng);

    // Gaussian head must fail closed on non-finite raw log_std logits before clamping,
    // leaving streaming session state and RNG unchanged. Use mlp_channels=20 (!= 24) so
    // only head_out.bias is mutated and the mean logits remain finite.
    let g_inf_cfg = tiny_config(TemporalPriorHead::DiagonalGaussian).with_mlp_channels(20);
    let mut inf_mapper = InflateGaussianHalf {
        mean_bias: 0.0,
        log_std_bias: f32::INFINITY,
        conv_scale: 0.1,
        head_bias_hits: 0,
    };
    let g_inf_prior = TemporalPrior::try_init(g_inf_cfg.clone(), &dev)
        .unwrap()
        .map(&mut inf_mapper);
    assert_eq!(inf_mapper.head_bias_hits, 1);
    let g_inf_ctx = g_inf_prior
        .forward_context(Tensor::zeros([1, 2, 3, 4], &dev))
        .unwrap();
    assert!(vec_f32(g_inf_ctx).iter().all(|v| v.is_finite()));
    assert!(matches!(
        g_inf_prior.forward_gaussian(Tensor::zeros([1, 2, 3, 4], &dev)),
        Err(Error::NonFinite { .. })
    ));
    let mut g_inf_sess = g_inf_prior.open_session(clock(), 303).unwrap();
    let g_inf_rng = g_inf_sess.rng_state().clone();
    assert!(matches!(
        g_inf_sess.propose_next_block(),
        Err(Error::NonFinite { .. })
    ));
    assert_eq!(g_inf_sess.committed_blocks(), 0);
    assert_eq!(g_inf_sess.resident_history_len(), 1);
    assert_eq!(g_inf_sess.rng_state(), &g_inf_rng);

    // Populated full-capacity stochastic session where a finite proposal passes acceptance
    // but its staged embedding/KV cache overflows must abort commit without advancing RNG,
    // counter, FIFO contents, or subsequent proposal.
    let mut ovf_mapper = InflateGaussianHalf {
        mean_bias: 1e37,
        log_std_bias: 0.0,
        conv_scale: 10.0,
        head_bias_hits: 0,
    };
    let g_ovf_prior = TemporalPrior::try_init(g_inf_cfg.clone(), &dev)
        .unwrap()
        .map(&mut ovf_mapper);
    assert_eq!(ovf_mapper.head_bias_hits, 1);
    let mut g_ovf_sess = g_ovf_prior.open_session(clock(), 909).unwrap();
    for b in 0..g_inf_cfg.history_blocks {
        let zero_blk =
            AcceptedBlock::from_parts(clock(), b as u64, 3, 4, vec![0.0; 12], None).unwrap();
        g_ovf_sess.ingest_committed_block(&zero_blk).unwrap();
    }
    assert_eq!(g_ovf_sess.resident_history_len(), g_inf_cfg.history_blocks);
    let ovf_rng = g_ovf_sess.rng_state().clone();
    let ovf_prop = g_ovf_sess.propose_next_block().unwrap();
    let ovf_vals = ovf_prop.proposed().values().to_vec();
    assert!(ovf_vals.iter().all(|v| v.is_finite()));
    assert!(matches!(ovf_prop.commit(), Err(Error::NonFinite { .. })));
    assert_eq!(
        g_ovf_sess.committed_blocks(),
        g_inf_cfg.history_blocks as u64
    );
    assert_eq!(g_ovf_sess.resident_history_len(), g_inf_cfg.history_blocks);
    assert_eq!(g_ovf_sess.rng_state(), &ovf_rng);
    let ovf_retry = g_ovf_sess.propose_next_block().unwrap();
    assert_eq!(ovf_retry.proposed().values(), ovf_vals.as_slice());
    ovf_retry.discard();

    // Eager parameter materialization: discarding an initial proposal before prefix ingestion
    // must produce the exact same continuation as directly ingesting that prefix on a cloned
    // freshly initialized prior.
    let fresh_prior = TemporalPrior::try_init(
        tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 8 }),
        &dev,
    )
    .unwrap();
    let cloned_prior = fresh_prior.clone();
    let prefix = AcceptedBlock::from_parts(clock(), 0, 3, 4, vec![0.3; 12], None).unwrap();
    let mut s_discard_first = fresh_prior.open_session(clock(), 888).unwrap();
    s_discard_first.propose_next_block().unwrap().discard();
    s_discard_first.ingest_committed_block(&prefix).unwrap();
    let out_a = s_discard_first
        .propose_next_block()
        .unwrap()
        .commit()
        .unwrap();

    let mut s_direct = cloned_prior.open_session(clock(), 888).unwrap();
    s_direct.ingest_committed_block(&prefix).unwrap();
    let out_b = s_direct.propose_next_block().unwrap().commit().unwrap();
    assert_eq!(out_a.values(), out_b.values());

    // Populated session prefix-ingestion rejections (clock, stale/skipped index, shape, bound)
    // must leave committed_blocks, FIFO length, RNG, and next proposal bit-identical.
    let bounded_cfg =
        tiny_config(TemporalPriorHead::DiagonalGaussian).with_max_abs_latent(Some(1.0));
    let bounded_prior = TemporalPrior::try_init(bounded_cfg.clone(), &dev).unwrap();
    let mut pop = bounded_prior.open_session(clock(), 2026).unwrap();
    let b0 = AcceptedBlock::from_parts(
        clock(),
        0,
        bounded_cfg.block_frames,
        bounded_cfg.latent_dim,
        vec![0.25; bounded_cfg.block_frames * bounded_cfg.latent_dim],
        Some(1.0),
    )
    .unwrap();
    pop.ingest_committed_block(&b0).unwrap();
    let baseline_prop = pop.propose_next_block().unwrap();
    let expected_next = baseline_prop.proposed().values().to_vec();
    baseline_prop.discard();
    let pop_rng = pop.rng_state().clone();
    let pop_hist = pop.resident_history_len();

    let other_clock = TimeBase::new(
        SampleRate::try_from(44_100).expect("valid rate"),
        NonZeroU32::new(32).expect("nonzero stride"),
    );
    let (bf, ld) = (bounded_cfg.block_frames, bounded_cfg.latent_dim);
    let mk = |tb, idx, f, v, bnd| {
        AcceptedBlock::from_parts(tb, idx, f, ld, vec![v; f * ld], bnd).unwrap()
    };
    let bad_prefixes = [
        mk(other_clock, 1, bf, 0.1, Some(1.0)),
        mk(clock(), 0, bf, 0.1, Some(1.0)),
        mk(clock(), 2, bf, 0.1, Some(1.0)),
        mk(clock(), 1, bf + 1, 0.1, Some(1.0)),
        mk(clock(), 1, bf, 2.5, None),
    ];
    for (idx, bad) in bad_prefixes.iter().enumerate() {
        let err = pop.ingest_committed_block(bad).unwrap_err();
        if idx == 0 {
            assert!(matches!(err, Error::ClockMismatch { .. }));
        }
        assert_eq!(pop.committed_blocks(), 1);
        assert_eq!(pop.resident_history_len(), pop_hist);
        assert_eq!(pop.rng_state(), &pop_rng);
        let check = pop.propose_next_block().unwrap();
        assert_eq!(check.proposed().values(), expected_next.as_slice());
        check.discard();
    }
    let mismatched_prop = pop.propose_next_block().unwrap();
    assert!(matches!(
        mismatched_prop
            .proposed()
            .clone()
            .accept(other_clock, 1, 3, 4, None),
        Err(Error::ClockMismatch { .. })
    ));
    mismatched_prop.discard();
}

#[test]
fn huber_gaussian_nll_and_energy_distance_match_reference_and_finite_grads() {
    let dev = crate::cpu_device().autodiff();
    let pred = Tensor::<4>::from_data(TensorData::new(vec![0.5f32, 3.0], [1, 1, 1, 2]), &dev)
        .require_grad();
    let tgt = Tensor::<4>::zeros([1, 1, 1, 2], &dev);
    let huber = temporal_prior_huber_loss(pred.clone(), tgt, 1.0).unwrap();
    let huber_val = huber.clone().into_scalar::<f32>();
    assert!(
        (huber_val - 0.5 * (0.125 + 2.5)).abs() <= 1e-6,
        "unexpected Huber value {huber_val}"
    );
    let h_grads = huber.backward();
    let pg = pred
        .grad(&h_grads)
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert!((pg[0] - 0.25).abs() <= 1e-6 && (pg[1] - 0.5).abs() <= 1e-6);

    let mean =
        Tensor::<4>::from_data(TensorData::new(vec![2.0f32], [1, 1, 1, 1]), &dev).require_grad();
    let log_std = Tensor::<4>::from_data(TensorData::new(vec![2.0f32.ln()], [1, 1, 1, 1]), &dev)
        .require_grad();
    let g_tgt = Tensor::<4>::zeros([1, 1, 1, 1], &dev);
    let g_pred = DiagonalGaussianPrediction {
        mean: mean.clone(),
        log_std: log_std.clone(),
    };
    let nll = temporal_prior_gaussian_nll(&g_pred, g_tgt.clone()).unwrap();
    let expected_nll = 0.5 + 2.0f32.ln() + 0.5 * (2.0 * std::f32::consts::PI).ln();
    assert!((nll.clone().into_scalar::<f32>() - expected_nll).abs() <= 1e-5);
    let g_grads = nll.backward();
    let mg = vec_f32(mean.grad(&g_grads).unwrap());
    let sg = vec_f32(log_std.grad(&g_grads).unwrap());
    assert!((mg[0] - 0.5).abs() <= 1e-5 && sg[0].abs() <= 1e-5);
    let bad_g = DiagonalGaussianPrediction {
        mean,
        log_std: Tensor::<4>::zeros([1, 1, 1, 2], &dev),
    };
    assert!(
        temporal_prior_gaussian_nll(&bad_g, g_tgt)
            .unwrap_err()
            .to_string()
            .contains("2")
    );

    // Coincident F32 inputs return bit-exact 0.0 with exact 0.0 autodiff gradients,
    // while symmetric straddling samples [-1, +1] vs 0 preserve negative finite-sample scores.
    let y_ad = t4(vec![1.0, -0.5, 0.25, 0.0], [1, 1, 2, 2], &dev);
    let coinc = y_ad
        .clone()
        .unsqueeze_dim::<5>(1)
        .repeat_dim(1, 4)
        .detach()
        .require_grad();
    let e_coinc = temporal_prior_energy_distance(coinc.clone(), y_ad).unwrap();
    assert_eq!(e_coinc.clone().into_scalar::<f32>(), 0.0);
    assert!(
        vec_f32(coinc.grad(&e_coinc.backward()).unwrap())
            .iter()
            .all(|&v| v == 0.0)
    );
    let neg_score =
        temporal_prior_energy_distance(t5(vec![-1.0, 1.0], [1, 2, 1, 1, 1], &dev), s4(0.0, &dev))
            .unwrap()
            .into_scalar::<f32>();
    assert!((-0.5 * ENERGY_DISTANCE_EPS - 1e-7..0.0).contains(&neg_score));

    // Lower boundary M=1: forward_energy_samples allows 1 sample, but energy distance rejects it.
    let ed_m1 = TemporalPrior::try_init(
        tiny_config(TemporalPriorHead::EnergyDistance { noise_dim: 8 }),
        &dev,
    )
    .unwrap();
    let x_m1 = Tensor::<4>::zeros([1, 2, 3, 4], &dev);
    let z_m1 = Tensor::<4>::zeros([1, 1, 2, 8], &dev);
    let s_m1 = ed_m1.forward_energy_samples(x_m1.clone(), z_m1).unwrap();
    assert_eq!(s_m1.dims(), [1, 1, 2, 3, 4]);
    assert!(temporal_prior_energy_distance(s_m1, x_m1).is_err());

    let bomb = Tensor::<5>::zeros([1, MAX_PRIOR_ENERGY_SAMPLES + 1, 1, 1, 1], &dev);
    let bomb_y = Tensor::<4>::zeros([1, 1, 1, 1], &dev);
    assert!(temporal_prior_energy_distance(bomb, bomb_y).is_err());

    // Shared standalone loss workload ceiling rejects > MAX_PRIOR_WORKLOAD_ELEMENTS.
    assert!(super::model::check_loss_workload("huber", &[8192, 1, 64, 256]).is_err());
    assert!(super::model::check_loss_workload("huber", &[4096, 1, 64, 256]).is_ok());

    // Allowed sample count (M = 64) whose pairwise workspace (1*2*64*64*64*256 = 134M > 64M)
    // exceeds MAX_PRIOR_WORKLOAD_ELEMENTS fails closed before allocating pairwise tensors.
    let ws_samples = Tensor::<5>::zeros([1, MAX_PRIOR_ENERGY_SAMPLES, 2, 64, 256], &dev);
    let ws_target = Tensor::<4>::zeros([1, 2, 64, 256], &dev);
    assert!(temporal_prior_energy_distance(ws_samples, ws_target).is_err());

    // Non-finite scalars return Error::NonFinite; finite scalars > MAX_PRIOR_LOSS_INPUT_ABS
    // (or log_std outside [MIN_PRIOR_LOG_STD, MAX_PRIOR_LOG_STD]) return Error::Validation.
    let zero_cpu = s4(0.0, &dev);
    let zero_s_cpu = Tensor::<5>::zeros([1, 2, 1, 1, 1], &dev);
    for (bad, expect_nf) in [
        (f32::NAN, true),
        (f32::INFINITY, true),
        (f32::NEG_INFINITY, true),
        (MAX_PRIOR_LOSS_INPUT_ABS * 2.0, false),
        (-MAX_PRIOR_LOSS_INPUT_ABS * 2.0, false),
    ] {
        let bad_t = s4(bad, &dev);
        let check = |r: helena::Result<_>| {
            let e = r.unwrap_err();
            assert_eq!(matches!(e, Error::NonFinite { .. }), expect_nf, "{e}");
        };
        check(temporal_prior_huber_loss(
            bad_t.clone(),
            zero_cpu.clone(),
            1.0,
        ));
        check(temporal_prior_huber_loss(
            zero_cpu.clone(),
            bad_t.clone(),
            1.0,
        ));
        let g_bm = DiagonalGaussianPrediction {
            mean: bad_t.clone(),
            log_std: zero_cpu.clone(),
        };
        let g_ok = DiagonalGaussianPrediction {
            mean: zero_cpu.clone(),
            log_std: zero_cpu.clone(),
        };
        check(temporal_prior_gaussian_nll(&g_bm, zero_cpu.clone()));
        check(temporal_prior_gaussian_nll(&g_ok, bad_t.clone()));
        let bad_s = Tensor::<5>::from_data(TensorData::new(vec![bad, 0.0], [1, 2, 1, 1, 1]), &dev);
        check(temporal_prior_energy_distance(bad_s, zero_cpu.clone()));
        check(temporal_prior_energy_distance(zero_s_cpu.clone(), bad_t));
    }
    for (bad_ls, expect_nf) in [
        (f32::NAN, true),
        (f32::INFINITY, true),
        (MIN_PRIOR_LOG_STD - 0.1, false),
        (MAX_PRIOR_LOG_STD + 0.1, false),
    ] {
        let g_bls = DiagonalGaussianPrediction {
            mean: zero_cpu.clone(),
            log_std: s4(bad_ls, &dev),
        };
        let e = temporal_prior_gaussian_nll(&g_bls, zero_cpu.clone()).unwrap_err();
        assert_eq!(matches!(e, Error::NonFinite { .. }), expect_nf, "{e}");
    }

    // Boundary-domain values (+/- MAX_PRIOR_LOSS_INPUT_ABS, subnormal delta, MIN/MAX_PRIOR_LOG_STD)
    // produce exact finite losses and finite autodiff gradients without overflow or cancellation.
    let max_in = MAX_PRIOR_LOSS_INPUT_ABS;
    let zero_ad = s4(0.0, &dev);
    let pos_max = s4(max_in, &dev).require_grad();
    let neg_max = s4(-max_in, &dev);
    let bnd_huber =
        temporal_prior_huber_loss(pos_max.clone(), neg_max.clone(), 2.0 * max_in).unwrap();
    let expected_bnd_huber = 0.5 * (2.0 * max_in) * (2.0 * max_in);
    assert!(
        (bnd_huber.clone().into_scalar::<f32>() - expected_bnd_huber).abs()
            <= expected_bnd_huber * 1e-5
    );
    assert!(
        (pos_max
            .grad(&bnd_huber.backward())
            .unwrap()
            .into_scalar::<f32>()
            - 2.0 * max_in)
            .abs()
            <= 10.0
    );

    // Subnormal Huber delta (2^-140) across 2048 residuals of 1e6 preserves normal F32 mean (~7.17e-37).
    let sub_delta = f32::from_bits(1u32 << 9);
    let sub_p = Tensor::<4>::full([2048, 1, 1, 1], max_in, &dev);
    let sub_t = Tensor::<4>::zeros([2048, 1, 1, 1], &dev);
    let sub_h = temporal_prior_huber_loss(sub_p, sub_t, sub_delta)
        .unwrap()
        .into_scalar::<f32>();
    let expected_sub = (sub_delta as f64 * max_in as f64) as f32;
    assert!(sub_h > 0.0 && (sub_h - expected_sub).abs() <= expected_sub * 1e-4);

    // Huber gradient must not suffer `q - delta` cancellation when `delta >> |r|`.
    let small_r = s4(1.0, &dev).require_grad();
    let wide_huber = temporal_prior_huber_loss(small_r.clone(), zero_ad.clone(), 1e8).unwrap();
    assert!((wide_huber.clone().into_scalar::<f32>() - 0.5).abs() <= 1e-6);
    assert!(
        (small_r
            .grad(&wide_huber.backward())
            .unwrap()
            .into_scalar::<f32>()
            - 1.0)
            .abs()
            <= 1e-5
    );

    // Gaussian NLL at opposite boundary (+/- 1e6) with extreme clamped log_std stays finite.
    for ls in [MIN_PRIOR_LOG_STD, MAX_PRIOR_LOG_STD] {
        let bm = s4(max_in, &dev).require_grad();
        let bls = s4(ls, &dev).require_grad();
        let bnll = temporal_prior_gaussian_nll(
            &DiagonalGaussianPrediction {
                mean: bm.clone(),
                log_std: bls.clone(),
            },
            neg_max.clone(),
        )
        .unwrap();
        assert!(bnll.clone().into_scalar::<f32>().is_finite());
        let grads = bnll.backward();
        assert!(bm.grad(&grads).unwrap().into_scalar::<f32>().is_finite());
        assert!(bls.grad(&grads).unwrap().into_scalar::<f32>().is_finite());
    }

    // Mixed-magnitude Energy Distance [0, 1e6] vs -0.01 must avoid catastrophic cancellation
    // and match the exact F64 formula (~0.009995) with finite gradients [+1, 0].
    let mix_s =
        Tensor::<5>::from_data(TensorData::new(vec![0.0f32, max_in], [1, 2, 1, 1, 1]), &dev)
            .require_grad();
    let mix_y = s4(-0.01, &dev);
    let mix_ed = temporal_prior_energy_distance(mix_s.clone(), mix_y).unwrap();
    let eps64 = ENERGY_DISTANCE_EPS as f64;
    let d0 = (0.01f64.powi(2) + eps64 * eps64).sqrt();
    let d1 = (1_000_000.01f64.powi(2) + eps64 * eps64).sqrt();
    let d01 = (1_000_000.0f64.powi(2) + eps64 * eps64).sqrt();
    let expected_mix = (0.5 * (d0 + d1) - 0.5 * d01 - 0.5 * eps64) as f32;
    let mix_val = mix_ed.clone().into_scalar::<f32>();
    assert!(
        (mix_val - expected_mix).abs() <= 1e-5,
        "mixed-magnitude Energy Distance cancelled: got {mix_val}, expected {expected_mix}"
    );
    let mix_dx = mix_s
        .grad(&mix_ed.backward())
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert!(
        (mix_dx[0] - 1.0).abs() <= 1e-4 && mix_dx[1].abs() <= 1e-4,
        "mixed-magnitude Energy Distance grad mismatch: {mix_dx:?}"
    );

    // Opposite-sign boundary samples [1e6, 1e6, -1e6] vs target -1e6 remain exact and finite.
    let opp_s = Tensor::<5>::from_data(
        TensorData::new(vec![max_in, max_in, -max_in], [1, 3, 1, 1, 1]),
        &dev,
    )
    .require_grad();
    let opp_ed = temporal_prior_energy_distance(opp_s.clone(), neg_max).unwrap();
    let opp_val = opp_ed.clone().into_scalar::<f32>();
    let expected_opp = (2.0 * max_in as f64 / 3.0) as f32;
    assert!(
        opp_val.is_finite() && (opp_val - expected_opp).abs() <= expected_opp * 1e-4,
        "boundary opposite-sign Energy Distance failed: {opp_val} vs {expected_opp}"
    );
    let opp_grads = opp_ed.backward();
    assert!(
        opp_s
            .grad(&opp_grads)
            .unwrap()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .all(|v| v.is_finite())
    );

    // Nearby large in-domain coordinates preserve exact residual (no pre-division rounding loss).
    let near_s = t5(
        vec![max_in, max_in - 1.0, max_in, max_in - 1.0],
        [1, 2, 1, 1, 2],
        &dev,
    )
    .require_grad();
    let near_ed = temporal_prior_energy_distance(
        near_s.clone(),
        t4(vec![max_in, max_in], [1, 1, 1, 2], &dev),
    )
    .unwrap();
    assert!((near_ed.clone().into_scalar::<f32>() - 1.0).abs() <= 1e-4);
    let near_dx = vec_f32(near_s.grad(&near_ed.backward()).unwrap());
    assert!(near_dx[0].abs() <= 1e-4 && (near_dx[1] + 0.5).abs() <= 1e-4);

    // Nearly-opposite 2D samples [[608000, 96], [-608000, 96]] vs [0, 0] must avoid
    // equal-distance triangle cancellation and match exact F64 (~0.007574) with finite grads.
    let opp2_s = t5(
        vec![608_000.0, 96.0, -608_000.0, 96.0],
        [1, 2, 1, 1, 2],
        &dev,
    )
    .require_grad();
    let opp2_ed =
        temporal_prior_energy_distance(opp2_s.clone(), Tensor::zeros([1, 1, 1, 2], &dev)).unwrap();
    let d_opp_y = (608_000.0f64.powi(2) + 96.0f64.powi(2) + eps64 * eps64).sqrt();
    let d_opp_ij = (1_216_000.0f64.powi(2) + eps64 * eps64).sqrt();
    let expected_opp2 = (d_opp_y - 0.5 * d_opp_ij - 0.5 * eps64) as f32;
    let opp2_val = opp2_ed.clone().into_scalar::<f32>();
    assert!(
        (opp2_val - expected_opp2).abs() <= 1e-4 && opp2_val > 0.0,
        "nearly-opposite Energy Distance cancelled: got {opp2_val}, expected {expected_opp2}"
    );
    assert!(
        vec_f32(opp2_s.grad(&opp2_ed.backward()).unwrap())
            .iter()
            .all(|v| v.is_finite())
    );

    // Noncoincident analytical Energy Distance: [1, -3] vs [2] => score=1, grads=[-1, 0].
    let ref_s = t5(vec![1.0, -3.0], [1, 2, 1, 1, 1], &dev).require_grad();
    let ref_ed = temporal_prior_energy_distance(ref_s.clone(), s4(2.0, &dev)).unwrap();
    assert!((ref_ed.clone().into_scalar::<f32>() - 1.0).abs() <= 1e-4);
    let ref_dx = vec_f32(ref_s.grad(&ref_ed.backward()).unwrap());
    assert!((ref_dx[0] + 1.0).abs() <= 1e-4 && ref_dx[1].abs() <= 1e-4);

    // Multi-block Energy Distance grouping: [1, M=2, blocks=2, 1, 1] with identical lanes
    // [0, 10] vs targets [2, 8] must equal mean of independent per-block scores & grads.
    let mb_s = t5(vec![0.0, 10.0, 0.0, 10.0], [1, 2, 2, 1, 1], &dev).require_grad();
    let mb_y = t4(vec![2.0, 8.0], [1, 2, 1, 1], &dev);
    let mb_ed = temporal_prior_energy_distance(mb_s.clone(), mb_y).unwrap();
    let b0_s = t5(vec![0.0, 0.0], [1, 2, 1, 1, 1], &dev).require_grad();
    let b1_s = t5(vec![10.0, 10.0], [1, 2, 1, 1, 1], &dev).require_grad();
    let b0_ed = temporal_prior_energy_distance(b0_s.clone(), s4(2.0, &dev)).unwrap();
    let b1_ed = temporal_prior_energy_distance(b1_s.clone(), s4(8.0, &dev)).unwrap();
    let exp_mb = 0.5 * (b0_ed.clone().into_scalar::<f32>() + b1_ed.clone().into_scalar::<f32>());
    assert!((mb_ed.clone().into_scalar::<f32>() - exp_mb).abs() <= 1e-5);
    let mb_dx = vec_f32(mb_s.grad(&mb_ed.backward()).unwrap());
    let b0_dx = vec_f32(b0_s.grad(&b0_ed.backward()).unwrap());
    let b1_dx = vec_f32(b1_s.grad(&b1_ed.backward()).unwrap());
    assert!((mb_dx[0] - 0.5 * b0_dx[0]).abs() <= 1e-5 && (mb_dx[1] - 0.5 * b1_dx[0]).abs() <= 1e-5);
    assert!((mb_dx[2] - 0.5 * b0_dx[1]).abs() <= 1e-5 && (mb_dx[3] - 0.5 * b1_dx[1]).abs() <= 1e-5);

    let mut rng_y = PriorRngState::from_seed(1);
    let mut rng_true = PriorRngState::from_seed(2);
    let mut rng_shift = PriorRngState::from_seed(3);
    let (batch, m, frames, dim) = (128usize, 8usize, 2usize, 2usize);
    let y = t4(
        rng_y.draw_standard_normal(batch * frames * dim).unwrap(),
        [batch, 1, frames, dim],
        &dev,
    );
    let s_true = t5(
        rng_true
            .draw_standard_normal(batch * m * frames * dim)
            .unwrap(),
        [batch, m, 1, frames, dim],
        &dev,
    );
    let s_collapsed = Tensor::<5>::zeros([batch, m, 1, frames, dim], &dev);
    let shifted_v = rng_shift
        .draw_standard_normal(batch * m * frames * dim)
        .unwrap()
        .into_iter()
        .map(|v| v + 1.5)
        .collect();
    let s_shifted = t5(shifted_v, [batch, m, 1, frames, dim], &dev);
    let e_true = temporal_prior_energy_distance(s_true, y.clone())
        .unwrap()
        .into_scalar::<f32>();
    let e_collapsed = temporal_prior_energy_distance(s_collapsed, y.clone())
        .unwrap()
        .into_scalar::<f32>();
    let e_shifted = temporal_prior_energy_distance(s_shifted, y)
        .unwrap()
        .into_scalar::<f32>();
    assert!(e_true < e_collapsed && e_true < e_shifted);

    // Joint temporal + cross-dimension dependence sensitivity across growing block sizes:
    // identical Rademacher (+/-1) scalar marginals differing only in joint correlation.
    for frames in [2usize, 8usize] {
        let (batch_j, m_j, dim_j) = (64usize, 8usize, 4usize);
        let mut r_y = PriorRngState::from_seed(100 + frames as u64);
        let mut r_match = PriorRngState::from_seed(200 + frames as u64);
        let mut r_ind = PriorRngState::from_seed(300 + frames as u64);
        let mut r_anti = PriorRngState::from_seed(400 + frames as u64);
        let draw_joint = |rng: &mut PriorRngState, count: usize, mode: u8| -> Vec<f32> {
            let mut out = Vec::with_capacity(count * frames * dim_j);
            for _ in 0..count {
                let signs = rng.draw_standard_normal(frames * dim_j).unwrap();
                let s0 = if signs[0] >= 0.0 { 1.0f32 } else { -1.0 };
                for f in 0..frames {
                    for d in 0..dim_j {
                        let v = match mode {
                            0 => s0,
                            1 if signs[f * dim_j + d] >= 0.0 => 1.0,
                            1 => -1.0,
                            _ if f % 2 == 0 => s0,
                            _ => -s0,
                        };
                        out.push(v);
                    }
                }
            }
            out
        };
        let y_j = t4(
            draw_joint(&mut r_y, batch_j, 0),
            [batch_j, 1, frames, dim_j],
            &dev,
        );
        let sh = [batch_j, m_j, 1, frames, dim_j];
        let s_match = t5(draw_joint(&mut r_match, batch_j * m_j, 0), sh, &dev);
        let s_ind = t5(draw_joint(&mut r_ind, batch_j * m_j, 1), sh, &dev);
        let s_anti = t5(draw_joint(&mut r_anti, batch_j * m_j, 2), sh, &dev);
        let sc_match = temporal_prior_energy_distance(s_match, y_j.clone())
            .unwrap()
            .into_scalar::<f32>();
        let sc_ind = temporal_prior_energy_distance(s_ind, y_j.clone())
            .unwrap()
            .into_scalar::<f32>();
        let sc_anti = temporal_prior_energy_distance(s_anti, y_j)
            .unwrap()
            .into_scalar::<f32>();
        assert!(sc_match < sc_ind && sc_match < sc_anti);
    }
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
struct TransposeMlpIn;

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
impl ModuleMapper for TransposeMlpIn {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 && param.lazy_shape().dims::<2>() == [16, 24] {
            param.map(|t| t.swap_dims(0, 1))
        } else {
            param
        }
    }
}

#[cfg(not(any(target_os = "macos", target_os = "android", target_os = "linux")))]
#[test]
fn checkpoint_reports_unsupported_on_non_anchored_targets() {
    use helena::{Fingerprint, RecipeFingerprint};

    let dev = crate::cpu_device();
    let cfg = tiny_config(TemporalPriorHead::DeterministicHuber);
    let prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
    let recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(Fingerprint::of(&"unsup-r").unwrap())).unwrap();
    let codec_fp = Fingerprint::of(&"unsup-codec").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let missing = dir.path().join("never-created");
    assert!(matches!(
        save_temporal_prior(&missing, &prior, "unsup", 1, recipe, codec_fp, clock()),
        Err(Error::Unsupported(_))
    ));
    assert!(!missing.exists());
    assert!(matches!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev),
        Err(Error::Unsupported(_))
    ));
}

#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
#[test]
fn checkpoint_roundtrip_and_trust_boundary_failures() {
    use helena::{Fingerprint, RecipeFingerprint};

    let dev = crate::cpu_device();
    let recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(Fingerprint::of(&"prior-r1").unwrap())).unwrap();
    let other_recipe: RecipeFingerprint =
        serde_json::from_value(serde_json::json!(Fingerprint::of(&"prior-r2").unwrap())).unwrap();
    let codec_fp = Fingerprint::of(&"frozen-vae-run08").unwrap();
    let other_codec_fp = Fingerprint::of(&"frozen-vae-other").unwrap();
    let other_clock = TimeBase::new(
        SampleRate::try_from(44_100).unwrap(),
        NonZeroU32::new(32).unwrap(),
    );

    // 1. Exact round-trip across all three heads (parallel forward + streaming rollout).
    for (idx, head) in [
        TemporalPriorHead::DeterministicHuber,
        TemporalPriorHead::DiagonalGaussian,
        TemporalPriorHead::EnergyDistance { noise_dim: 8 },
    ]
    .into_iter()
    .enumerate()
    {
        dev.seed(500 + idx as u64);
        let cfg = tiny_config(head).with_max_abs_latent(Some(12.0));
        let prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let saved_meta = save_temporal_prior(
            dir.path(),
            &prior,
            format!("prior-run-{idx}"),
            42,
            recipe,
            codec_fp,
            clock(),
        )
        .unwrap();
        let (loaded_meta, reloaded, loaded_fp) =
            load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap();
        assert_eq!(loaded_meta, saved_meta);
        assert_eq!(loaded_fp, saved_meta.weights_fingerprint);
        assert_eq!(
            TemporalPriorCheckpointMeta::load_from_dir(dir.path()).unwrap(),
            saved_meta
        );

        let seq = t4(
            deterministic_blocks(5, cfg.block_frames, cfg.latent_dim),
            [1, 5, cfg.block_frames, cfg.latent_dim],
            &dev,
        );
        let ctx_a = vec_f32(prior.forward_context(seq.clone()).unwrap());
        let ctx_b = vec_f32(reloaded.forward_context(seq).unwrap());
        assert_eq!(max_abs_diff_finite(&ctx_a, &ctx_b), 0.0);

        let mut sa = prior.open_session(clock(), 777).unwrap();
        let mut sb = reloaded.open_session(clock(), 777).unwrap();
        for _ in 0..4 {
            let ba = sa.propose_next_block().unwrap().commit().unwrap();
            let bb = sb.propose_next_block().unwrap().commit().unwrap();
            assert_eq!(ba.values(), bb.values());
        }

        // Reject wrong recipe, wrong codec artifact, wrong clock, and shape-preserving config drift.
        assert!(matches!(
            load_temporal_prior(dir.path(), &other_recipe, &codec_fp, clock(), &cfg, &dev),
            Err(Error::Checkpoint(_))
        ));
        assert!(matches!(
            load_temporal_prior(dir.path(), &recipe, &other_codec_fp, clock(), &cfg, &dev),
            Err(Error::Checkpoint(_))
        ));
        assert!(matches!(
            load_temporal_prior(dir.path(), &recipe, &codec_fp, other_clock, &cfg, &dev),
            Err(Error::ClockMismatch { .. })
        ));
        let mut altered_hist = cfg.clone();
        altered_hist.history_blocks = 1;
        assert!(matches!(
            load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &altered_hist, &dev),
            Err(Error::Checkpoint(_))
        ));
        let unbounded_cfg = cfg.clone().with_max_abs_latent(None);
        assert!(matches!(
            load_temporal_prior(
                dir.path(),
                &recipe,
                &codec_fp,
                clock(),
                &unbounded_cfg,
                &dev
            ),
            Err(Error::Checkpoint(_))
        ));
    }

    // 2. Save fails closed before touching disk on empty run_id, non-finite weights,
    //    transposed parameter shapes, or oversized sidecar (> MAX_SIDECAR_BYTES).
    let cfg = tiny_config(TemporalPriorHead::DeterministicHuber).with_max_abs_latent(Some(10.0));
    let prior = TemporalPrior::try_init(cfg.clone(), &dev).unwrap();
    let empty_dir = tempfile::tempdir().unwrap();
    let target = empty_dir.path().join("never-created");
    assert!(save_temporal_prior(&target, &prior, "", 1, recipe, codec_fp, clock()).is_err());
    assert!(!target.exists());
    let nan_prior = prior.clone().map(&mut ConstantWeights(f32::NAN));
    assert!(matches!(
        save_temporal_prior(&target, &nan_prior, "nan-run", 1, recipe, codec_fp, clock()),
        Err(Error::Checkpoint(_))
    ));
    assert!(!target.exists());
    let bad_shape_prior = prior.clone().map(&mut TransposeMlpIn);
    assert!(matches!(
        save_temporal_prior(
            &target,
            &bad_shape_prior,
            "shape-run",
            1,
            recipe,
            codec_fp,
            clock()
        ),
        Err(Error::Shape { .. })
    ));
    assert!(!target.exists());

    // 3. Reload rejects corrupted weights, forged digest with NaN weight, shape-preserving
    //    sidecar edits, oversized/undersized/excess-tensor weights, symlinks, schema & paths.
    let dir = tempfile::tempdir().unwrap();
    let meta = save_temporal_prior(
        dir.path(),
        &prior,
        "tamper-run",
        7,
        recipe,
        codec_fp,
        clock(),
    )
    .unwrap();
    // Oversized run_id (> MAX_SIDECAR_BYTES) fails closed and leaves existing checkpoint loadable.
    let huge_run_id = "x".repeat(crate::checkpoint::MAX_SIDECAR_BYTES as usize);
    assert!(matches!(
        save_temporal_prior(
            dir.path(),
            &prior,
            huge_run_id,
            8,
            recipe,
            codec_fp,
            clock()
        ),
        Err(Error::Checkpoint(_))
    ));
    assert!(load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).is_ok());

    let weights_path = dir.path().join(&meta.provenance.weights_file);
    let orig_bytes = std::fs::read(&weights_path).unwrap();

    // 3a. Single-bit flip in weights blob fails SHA-256 verification.
    let mut flipped = orig_bytes.clone();
    let last = flipped.len() - 1;
    flipped[last] ^= 0x01;
    std::fs::write(&weights_path, &flipped).unwrap();
    assert!(matches!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev),
        Err(Error::Checkpoint(_))
    ));

    // 3b. Forged sidecar with matching digest pointing to a NaN float weight fails parse_weights.
    let mut nan_bytes = orig_bytes.clone();
    let tail = nan_bytes.len() - 4;
    nan_bytes[tail..].copy_from_slice(&f32::NAN.to_le_bytes());
    std::fs::write(&weights_path, &nan_bytes).unwrap();
    let mut forged = meta.clone();
    forged.weights_fingerprint = helena::provenance::sha256_hex(&nan_bytes).parse().unwrap();
    forged
        .save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    assert!(matches!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev),
        Err(Error::Checkpoint(_))
    ));

    // 3c. Undersized weights blob (< expected_bytes) fails before parsing.
    std::fs::write(&weights_path, &orig_bytes[..16]).unwrap();
    meta.save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    let under_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&under_err, Error::Checkpoint(m) if m.contains("fewer than required")),
        "expected undersized error, got {under_err:?}"
    );

    // 3d. Sparse oversized weights file (> expected_bytes + 64 KiB envelope) fails bounded read.
    {
        let f = std::fs::File::create(&weights_path).unwrap();
        let over_cap = (cfg.parameter_elements().unwrap() * 4 + (64 << 10) + 1) as u64;
        f.set_len(over_cap).unwrap();
    }
    let over_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&over_err, Error::Checkpoint(m) if m.contains("exceeding the maximum")),
        "expected bounded-read cap error, got {over_err:?}"
    );

    // 3e. Excessive tensor record count (30 > 29) and under-count single-tensor blob (1 != 29)
    //     with matching forged digests fail before model initialization.
    let mut many_tensors = b"HELW\x00\x02".to_vec();
    many_tensors.extend_from_slice(&30u64.to_le_bytes());
    many_tensors.resize(orig_bytes.len(), 0);
    std::fs::write(&weights_path, &many_tensors).unwrap();
    let mut forged_many = meta.clone();
    forged_many.weights_fingerprint = helena::provenance::sha256_hex(&many_tensors)
        .parse()
        .unwrap();
    forged_many
        .save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    let many_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&many_err, Error::Checkpoint(m) if m.contains("exceeding the architecture limit")),
        "expected tensor-count limit error, got {many_err:?}"
    );

    let expected_elems = cfg.parameter_elements().unwrap();
    let mut one_tensor = b"HELW\x00\x02".to_vec();
    one_tensor.extend_from_slice(&1u64.to_le_bytes());
    one_tensor.extend_from_slice(&1u32.to_le_bytes());
    one_tensor.push(b'0');
    one_tensor.push(1u8);
    one_tensor.extend_from_slice(&(expected_elems as u64).to_le_bytes());
    one_tensor.resize(one_tensor.len() + expected_elems * 4, 0);
    std::fs::write(&weights_path, &one_tensor).unwrap();
    let mut forged_one = meta.clone();
    forged_one.weights_fingerprint = helena::provenance::sha256_hex(&one_tensor).parse().unwrap();
    forged_one
        .save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    let one_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&one_err, Error::Checkpoint(m) if m.contains("expected exact architecture count")),
        "expected exact tensor-count error, got {one_err:?}"
    );

    // 3e-bis. Matching record count (29) + total elements + valid digest, but renamed key
    //         ("0" -> "99") or transposed nonsquare shape ([16, 24] -> [24, 16]) fail preflight.
    let expected_shapes = super::model::expected_param_shapes(&cfg).unwrap();
    let build_blob = |mut shapes: Vec<(String, Vec<usize>)>| -> Vec<u8> {
        let mut buf = b"HELW\x00\x02".to_vec();
        buf.extend_from_slice(&(shapes.len() as u64).to_le_bytes());
        for (key, dims) in shapes.drain(..) {
            let n: usize = dims.iter().product();
            buf.extend_from_slice(&(key.len() as u32).to_le_bytes());
            buf.extend_from_slice(key.as_bytes());
            buf.push(dims.len() as u8);
            for d in dims {
                buf.extend_from_slice(&(d as u64).to_le_bytes());
            }
            buf.resize(buf.len() + n * 4, 0);
        }
        buf
    };
    let mut renamed_inv: Vec<(String, Vec<usize>)> = expected_shapes
        .iter()
        .enumerate()
        .map(|(i, s)| (i.to_string(), s.clone()))
        .collect();
    renamed_inv[0].0 = "99".to_owned();
    let renamed_blob = build_blob(renamed_inv);
    std::fs::write(&weights_path, &renamed_blob).unwrap();
    let mut forged_key = meta.clone();
    forged_key.weights_fingerprint = helena::provenance::sha256_hex(&renamed_blob)
        .parse()
        .unwrap();
    forged_key
        .save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    let key_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&key_err, Error::Checkpoint(m) if m.contains("missing expected parameter key")),
        "expected missing-key inventory error, got {key_err:?}"
    );

    let mut transposed_inv: Vec<(String, Vec<usize>)> = expected_shapes
        .iter()
        .enumerate()
        .map(|(i, s)| (i.to_string(), s.clone()))
        .collect();
    let mlp_idx = transposed_inv
        .iter()
        .position(|(_, s)| s == &[16, 24])
        .expect("mlp_in weight [16, 24]");
    transposed_inv[mlp_idx].1 = vec![24, 16];
    let transposed_blob = build_blob(transposed_inv);
    std::fs::write(&weights_path, &transposed_blob).unwrap();
    let mut forged_shape = meta.clone();
    forged_shape.weights_fingerprint = helena::provenance::sha256_hex(&transposed_blob)
        .parse()
        .unwrap();
    forged_shape
        .save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();
    let shape_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        matches!(&shape_err, Error::Checkpoint(m) if m.contains("has shape [24, 16], expected [16, 24]")),
        "expected shape-mismatch inventory error, got {shape_err:?}"
    );

    // Restore valid weights and sidecar for remaining checks.
    std::fs::write(&weights_path, &orig_bytes).unwrap();
    meta.save(dir.path().join(TEMPORAL_PRIOR_META_FILE))
        .unwrap();

    // 3f. Symlinked weights file, oversized sidecar, and symlinked sidecar are rejected.
    let sidecar_path = dir.path().join(TEMPORAL_PRIOR_META_FILE);
    let orig_sidecar_bytes = std::fs::read(&sidecar_path).unwrap();
    let mut padded_sidecar = orig_sidecar_bytes.clone();
    padded_sidecar.resize((crate::checkpoint::MAX_SIDECAR_BYTES as usize) + 1, b' ');
    std::fs::write(&sidecar_path, &padded_sidecar).unwrap();
    assert!(
        TemporalPriorCheckpointMeta::load_from_dir(dir.path()).is_err(),
        "oversized sidecar must be rejected by metadata loader"
    );
    assert!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).is_err(),
        "oversized sidecar must be rejected by full checkpoint loader"
    );
    std::fs::write(&sidecar_path, &orig_sidecar_bytes).unwrap();

    #[cfg(unix)]
    {
        let outside = tempfile::tempdir().unwrap();
        let outside_weights = outside.path().join("real.helw");
        std::fs::write(&outside_weights, &orig_bytes).unwrap();
        std::fs::remove_file(&weights_path).unwrap();
        std::os::unix::fs::symlink(&outside_weights, &weights_path).unwrap();
        assert!(load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).is_err());
        std::fs::remove_file(&weights_path).unwrap();
        std::fs::write(&weights_path, &orig_bytes).unwrap();

        let outside_sidecar = outside.path().join("real-sidecar.json");
        std::fs::write(&outside_sidecar, &orig_sidecar_bytes).unwrap();
        std::fs::remove_file(&sidecar_path).unwrap();
        std::os::unix::fs::symlink(&outside_sidecar, &sidecar_path).unwrap();
        assert!(
            TemporalPriorCheckpointMeta::load_from_dir(dir.path()).is_err(),
            "symlinked sidecar must be rejected by metadata loader"
        );
        assert!(
            load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).is_err(),
            "symlinked sidecar must be rejected by full checkpoint loader"
        );
        std::fs::remove_file(&sidecar_path).unwrap();
        std::fs::write(&sidecar_path, &orig_sidecar_bytes).unwrap();
    }

    // 3g. Sidecar edits changing history_blocks or dropping max_abs_latent fail closed.
    let sidecar_val: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&sidecar_path).unwrap()).unwrap();
    assert_eq!(sidecar_val["schema"], serde_json::json!(1));
    let mut edit_hist = sidecar_val.clone();
    edit_hist["meta"]["config"]["history_blocks"] = serde_json::json!(1);
    std::fs::write(&sidecar_path, serde_json::to_vec(&edit_hist).unwrap()).unwrap();
    assert!(matches!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev),
        Err(Error::Checkpoint(_))
    ));
    let mut drop_bound = sidecar_val.clone();
    drop_bound["meta"]["config"]
        .as_object_mut()
        .unwrap()
        .remove("max_abs_latent");
    std::fs::write(&sidecar_path, serde_json::to_vec(&drop_bound).unwrap()).unwrap();
    assert!(matches!(
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev),
        Err(Error::Checkpoint(_))
    ));

    // 3h. Wrong sidecar schema version and path traversal in weights_file fail closed.
    let mut bad_schema = sidecar_val.clone();
    bad_schema["schema"] = serde_json::json!(99);
    std::fs::write(&sidecar_path, serde_json::to_vec(&bad_schema).unwrap()).unwrap();
    assert!(load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).is_err());

    let mut bad_path = sidecar_val;
    bad_path["meta"]["provenance"]["weights_file"] = serde_json::json!("../escape.helw");
    std::fs::write(&sidecar_path, serde_json::to_vec(&bad_path).unwrap()).unwrap();
    let path_err =
        load_temporal_prior(dir.path(), &recipe, &codec_fp, clock(), &cfg, &dev).unwrap_err();
    assert!(
        !matches!(path_err, Error::Io(_)),
        "expected path-confinement validation error, not missing-file Io: {path_err:?}"
    );

    // 4. Directory path policy consistency on save & load: trailing separator, terminal '.',
    //    and symlinked destination directories fail closed on both paths.
    let trailing_sep = std::path::PathBuf::from(format!("{}/", dir.path().display()));
    let dot_dir = dir.path().join(".");
    for bad_dir in [&trailing_sep, &dot_dir] {
        assert!(matches!(
            save_temporal_prior(bad_dir, &prior, "bad-dir", 1, recipe, codec_fp, clock()),
            Err(Error::Checkpoint(_))
        ));
        assert!(matches!(
            load_temporal_prior(bad_dir, &recipe, &codec_fp, clock(), &cfg, &dev),
            Err(Error::Checkpoint(_))
        ));
    }
    #[cfg(unix)]
    {
        let link_parent = tempfile::tempdir().unwrap();
        let sym_dir = link_parent.path().join("sym-ckpt");
        std::os::unix::fs::symlink(dir.path(), &sym_dir).unwrap();
        assert!(matches!(
            save_temporal_prior(&sym_dir, &prior, "sym", 1, recipe, codec_fp, clock()),
            Err(Error::Checkpoint(_))
        ));
        assert!(matches!(
            load_temporal_prior(&sym_dir, &recipe, &codec_fp, clock(), &cfg, &dev),
            Err(Error::Checkpoint(_))
        ));
    }

    // 5. Content-addressed publication at the same step:
    //    - fresh dirs are created owner-only (0700) even under permissive umasks;
    //    - identical weights reuse the existing blob idempotently;
    //    - distinct weights retain the prior blob intact;
    //    - tampered bytes at the existing filename fail closed while preserving the active sidecar.
    let ca_parent = tempfile::tempdir().unwrap();
    let ca_dir = ca_parent.path().join("fresh-ca-ckpt");
    let meta_a =
        save_temporal_prior(&ca_dir, &prior, "ca-run", 7, recipe, codec_fp, clock()).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = std::fs::metadata(&ca_dir).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "fresh checkpoint dir must be owner-only 0700");
    }
    let meta_a_again =
        save_temporal_prior(&ca_dir, &prior, "ca-run", 7, recipe, codec_fp, clock()).unwrap();
    assert_eq!(meta_a_again, meta_a);

    let prior_b = prior.clone().map(&mut ConstantWeights(0.25));
    let meta_b =
        save_temporal_prior(&ca_dir, &prior_b, "ca-run", 7, recipe, codec_fp, clock()).unwrap();
    assert_ne!(
        meta_a.provenance.weights_file,
        meta_b.provenance.weights_file
    );
    let retained_a = std::fs::read(ca_dir.join(&meta_a.provenance.weights_file)).unwrap();
    assert_eq!(
        helena::provenance::sha256_hex(&retained_a),
        meta_a.weights_fingerprint.to_string()
    );

    // Corrupt meta_a's content-addressed blob, then attempt re-saving prior at step 7:
    // AlreadyExists digest mismatch must fail closed and leave meta_b loadable.
    let weights_a_path = ca_dir.join(&meta_a.provenance.weights_file);
    let mut bad_a = retained_a;
    bad_a[0] ^= 0xFF;
    std::fs::write(&weights_a_path, &bad_a).unwrap();
    assert!(matches!(
        save_temporal_prior(&ca_dir, &prior, "ca-run", 7, recipe, codec_fp, clock()),
        Err(Error::Checkpoint(_))
    ));
    let (still_b, _, _) =
        load_temporal_prior(&ca_dir, &recipe, &codec_fp, clock(), &cfg, &dev).unwrap();
    assert_eq!(still_b, meta_b);

    // Non-regular entry (directory, and FIFO on Unix) at the existing weights destination
    // must fail closed before reading any bytes and preserve the active meta_b sidecar.
    std::fs::remove_file(&weights_a_path).unwrap();
    std::fs::create_dir(&weights_a_path).unwrap();
    assert!(matches!(
        save_temporal_prior(&ca_dir, &prior, "ca-run", 7, recipe, codec_fp, clock()),
        Err(Error::Checkpoint(_))
    ));
    let (still_b_dir, _, _) =
        load_temporal_prior(&ca_dir, &recipe, &codec_fp, clock(), &cfg, &dev).unwrap();
    assert_eq!(still_b_dir, meta_b);
    std::fs::remove_dir(&weights_a_path).unwrap();

    #[cfg(unix)]
    {
        use std::io::{Read as _, Write as _};
        let status = std::process::Command::new("mkfifo")
            .arg(&weights_a_path)
            .status()
            .unwrap();
        assert!(status.success(), "mkfifo failed with {status}");
        let mut fifo = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&weights_a_path)
            .unwrap();
        fifo.write_all(b"keep").unwrap();
        assert!(matches!(
            save_temporal_prior(&ca_dir, &prior, "ca-run", 7, recipe, codec_fp, clock()),
            Err(Error::Checkpoint(_))
        ));
        // Read back through AnchoredDir::open_file (O_NONBLOCK) so a bug that
        // consumed the sentinel bytes fails immediately with WouldBlock instead
        // of blocking the test.
        let mut nonblocking_reader = helena_io::AnchoredDir::open(&ca_dir)
            .unwrap()
            .open_file(&meta_a.provenance.weights_file)
            .unwrap();
        let mut unread = [0u8; 4];
        nonblocking_reader.read_exact(&mut unread).unwrap();
        assert_eq!(&unread, b"keep", "save must not consume bytes from a FIFO");
        let (still_b_fifo, _, _) =
            load_temporal_prior(&ca_dir, &recipe, &codec_fp, clock(), &cfg, &dev).unwrap();
        assert_eq!(still_b_fifo, meta_b);
        drop(nonblocking_reader);
        drop(fifo);
        std::fs::remove_file(&weights_a_path).unwrap();
    }

    // 6. Directory replacement between weights commit and sidecar publication cannot split
    //    the checkpoint across directories: both writes land in the original held directory.
    let race_parent = tempfile::tempdir().unwrap();
    let orig_dir = race_parent.path().join("ckpt-live");
    let moved_dir = race_parent.path().join("ckpt-moved");
    let _ = super::checkpoint::save_temporal_prior_with_hook(
        &orig_dir,
        &prior,
        "race-run".to_owned(),
        9,
        recipe,
        codec_fp,
        clock(),
        || {
            std::fs::rename(&orig_dir, &moved_dir).unwrap();
            std::fs::create_dir(&orig_dir).unwrap();
        },
    )
    .unwrap();
    assert!(!orig_dir.join(TEMPORAL_PRIOR_META_FILE).exists());
    assert!(load_temporal_prior(&moved_dir, &recipe, &codec_fp, clock(), &cfg, &dev).is_ok());
}

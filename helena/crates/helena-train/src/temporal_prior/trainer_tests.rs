use std::num::NonZeroU32;

use burn::module::{ModuleMapper, ModuleVisitor, Param, ParamId};
use burn::prelude::*;
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use helena::RecipeFingerprint;
use helena::{
    Continuous, Error, Fingerprint, FrameSeq, Latent, SampleRate, TimeBase, provenance::sha256_hex,
};
#[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
use helena_model::load_temporal_prior;
use helena_model::{TemporalPrior, TemporalPriorConfig, TemporalPriorHead};
use proptest::prelude::{ProptestConfig, prop_assert, proptest};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use rand_distr::{Distribution, StandardNormal};

use super::{
    TemporalPriorCorpus, TemporalPriorSequence, TemporalPriorSplit, TemporalPriorTrainConfig,
    TemporalPriorTrainer, evaluate_prior,
};

struct DeterministicInit(ChaCha20Rng);

impl ModuleMapper for DeterministicInit {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        param.map(|t| {
            let dims = t.dims();
            let count: usize = dims.iter().product();
            let require_grad = t.is_require_grad();
            if D == 1 {
                let existing = t.clone().into_data().try_to_vec::<f32>().unwrap();
                let vals = if existing.iter().all(|&v| v == 1.0) {
                    vec![1.0f32; count]
                } else {
                    vec![0.0f32; count]
                };
                return Tensor::from_data(TensorData::new(vals, dims), &t.device())
                    .set_require_grad(require_grad);
            }
            let fan_in = dims[0].max(1) as f32;
            let scale = 0.8 / fan_in.sqrt();
            let vals: Vec<f32> = (0..count)
                .map(|_| {
                    let z: f32 = StandardNormal.sample(&mut self.0);
                    z * scale
                })
                .collect();
            Tensor::from_data(TensorData::new(vals, dims), &t.device())
                .set_require_grad(require_grad)
        })
    }
}

struct ZeroWeights;

impl ModuleMapper for ZeroWeights {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        param.map(|t| {
            let require_grad = t.is_require_grad();
            Tensor::zeros(t.dims(), &t.device()).set_require_grad(require_grad)
        })
    }
}

/// Clones the first square 2D projection tensor into the second square 2D
/// projection while retaining DISTINCT `ParamId`s, reproducing the shared
/// autodiff-node aliasing hazard that `from_prior` neutralizes by rebinding leaves.
struct ShareSecondSquareMatrixTensor {
    first_tensor: Option<Tensor<2>>,
    shared: bool,
}

impl ModuleMapper for ShareSecondSquareMatrixTensor {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 {
            let dims = param.val().dims();
            if dims[0] == dims[1] {
                if let Some(first) = self.first_tensor.clone() {
                    if !self.shared {
                        self.shared = true;
                        let id = param.id;
                        // Preserve the shared graph node until `from_prior`.
                        return Param::initialized(id, first.reshape(dims));
                    }
                } else {
                    self.first_tensor = Some(param.val().reshape([dims[0], dims[1]]));
                }
            }
        }
        param
    }
}

/// Casts the first float parameter tensor to `DType::F64` on an `F32`-default backend.
struct CastFirstParamF64(bool);

impl ModuleMapper for CastFirstParamF64 {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if !self.0 {
            self.0 = true;
            return param.map(|t| t.cast(burn::tensor::DType::F64));
        }
        param
    }
}

struct TransposeFirstNonSquareMatrix(bool);

impl ModuleMapper for TransposeFirstNonSquareMatrix {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 && !self.0 {
            let dims = param.val().dims();
            if dims[0] != dims[1] {
                self.0 = true;
                return param.map(|t| t.swap_dims(0, 1));
            }
        }
        param
    }
}

/// Replaces the first non-square 2D weight with a lazy parameter whose declared
/// `lazy_shape()` matches the config while its `init_mapper` transposes the
/// materialized tensor.
struct LazyTransposeFirstNonSquareMatrix(bool);

impl ModuleMapper for LazyTransposeFirstNonSquareMatrix {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 && !self.0 {
            let val = param.val();
            let dims = val.dims();
            if dims[0] != dims[1] {
                self.0 = true;
                let device = val.device();
                let require_grad = val.is_require_grad();
                return Param::uninitialized(
                    param.id,
                    move |dev, req| Tensor::zeros(dims, dev).set_require_grad(req),
                    device,
                    require_grad,
                    dims.into(),
                )
                .init_mapper(|t| t.swap_dims(0, 1));
            }
        }
        param
    }
}

/// Assigns the first square 2D projection weight's `ParamId` to the second square
/// 2D projection weight (while keeping distinct tensor values) to test duplicate-ID rejection.
struct AliasSecondSquareMatrixId {
    first_id: Option<ParamId>,
    aliased: bool,
}

impl ModuleMapper for AliasSecondSquareMatrixId {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if D == 2 {
            let dims = param.val().dims();
            if dims[0] == dims[1] {
                if let Some(id) = self.first_id {
                    if !self.aliased {
                        self.aliased = true;
                        let t = param.val();
                        return Param::initialized(id, t);
                    }
                } else {
                    self.first_id = Some(param.id);
                }
            }
        }
        param
    }
}

/// Sets `head_in` (26th & 27th float params, indices 25 & 26) to `0.0` so hidden
/// activations feeding `head_out` are `0.0` (keeping predictions `0.0`, bounded),
/// and sets `head_out.weight` (index 27) to `head_out_weight` so `d(loss)/d(head_in.bias)`
/// has magnitude proportional to `head_out_weight`.
struct LargeHeadOutWeight {
    index: usize,
    head_out_weight: f32,
}

impl ModuleMapper for LargeHeadOutWeight {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let idx = self.index;
        self.index += 1;
        let fill = match idx {
            25 | 26 | 28 => Some(0.0_f32),
            27 => Some(self.head_out_weight),
            _ => None,
        };
        if let Some(val) = fill {
            param.map(|t| {
                let rg = t.is_require_grad();
                Tensor::full(t.dims(), val, &t.device()).set_require_grad(rg)
            })
        } else {
            param
        }
    }
}

fn read_param_at_index(prior: &TemporalPrior, target_idx: usize) -> Vec<f32> {
    struct Reader {
        idx: usize,
        target: usize,
        out: Option<Vec<f32>>,
    }
    impl ModuleVisitor for Reader {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            if self.idx == self.target {
                self.out = Some(param.val().into_data().try_into_vec::<f32>().unwrap());
            }
            self.idx += 1;
        }
    }
    let mut r = Reader {
        idx: 0,
        target: target_idx,
        out: None,
    };
    prior.visit(&mut r);
    r.out.expect("target parameter index exists")
}

struct InjectFirstParamNan(bool);

impl ModuleMapper for InjectFirstParamNan {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        if !self.0 {
            self.0 = true;
            return param.map(|t| {
                let require_grad = t.is_require_grad();
                Tensor::full(t.dims(), f32::NAN, &t.device()).set_require_grad(require_grad)
            });
        }
        param
    }
}

fn corrupt_first_adam_moment(opt: &mut super::trainer::PriorOptimizer) {
    let moment = &mut opt.first_state_mut().momentum.moment_1;
    *moment = Tensor::full(moment.dims(), f32::NAN, &moment.device());
}

fn deterministic_prior(
    cfg: TemporalPriorConfig,
    seed: u64,
    dev: &burn::tensor::Device,
) -> TemporalPrior {
    let raw = TemporalPrior::try_init(cfg, dev).unwrap();
    raw.map(&mut DeterministicInit(ChaCha20Rng::seed_from_u64(seed)))
}

fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(32).unwrap(),
    )
}

fn synth_latent(frames: usize, dim: usize, phase_offset: f32, tb: TimeBase) -> Latent<Continuous> {
    let mut values = Vec::with_capacity(frames * dim);
    for t in 0..frames {
        let tf = t as f32;
        for c in 0..dim {
            let freq = 0.09 + 0.02 * (c as f32);
            let v = (tf * freq + phase_offset + 0.3 * (c as f32)).sin() * 0.6;
            values.push(v);
        }
    }
    Latent::<Continuous>::new(FrameSeq::new(frames, dim, values).unwrap(), tb)
}

fn constant_latent(frames: usize, dim: usize, value: f32, tb: TimeBase) -> Latent<Continuous> {
    Latent::<Continuous>::new(
        FrameSeq::new(frames, dim, vec![value; frames * dim]).unwrap(),
        tb,
    )
}

fn mk_seq(
    id: &str,
    sess: &str,
    split: TemporalPriorSplit,
    latent: Latent<Continuous>,
) -> TemporalPriorSequence {
    TemporalPriorSequence::new(id, sess, split, latent).unwrap()
}

fn synth_corpus(dim: usize, eval_frames: usize) -> (Fingerprint, TemporalPriorCorpus) {
    let tb = clock();
    let codec_fp: Fingerprint = sha256_hex(b"frozen-vae-codec").parse().unwrap();
    let seqs = vec![
        mk_seq(
            "train-0",
            "session-a",
            TemporalPriorSplit::Train,
            synth_latent(120, dim, 0.0, tb),
        ),
        mk_seq(
            "train-1",
            "session-b",
            TemporalPriorSplit::Train,
            synth_latent(120, dim, 1.3, tb),
        ),
        mk_seq(
            "eval-0",
            "session-c",
            TemporalPriorSplit::Eval,
            synth_latent(eval_frames, dim, 2.7, tb),
        ),
    ];
    let corpus = TemporalPriorCorpus::from_sequences(codec_fp, seqs, Some(4.0)).unwrap();
    (codec_fp, corpus)
}

fn tiny_prior_config(
    dim: usize,
    block_frames: usize,
    head: TemporalPriorHead,
) -> TemporalPriorConfig {
    TemporalPriorConfig::new(dim, block_frames, 4, head)
        .with_local_channels(8)
        .with_model_channels(16)
        .with_heads(2)
        .with_mlp_channels(32)
        .with_max_abs_latent(Some(4.0))
}

fn tiny_train_config(total_steps: u64, seed: u64) -> TemporalPriorTrainConfig {
    TemporalPriorTrainConfig {
        learning_rate: 5e-3,
        min_learning_rate: 5e-4,
        warmup_steps: 4,
        total_steps,
        batch_size: 4,
        seq_blocks: 5,
        huber_delta: 0.5,
        energy_samples: 3,
        grad_clip_norm: Some(1.0),
        seed,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]
    #[test]
    fn huber_gradient_floor_counts_the_start_block(batch in 1usize..=4, blocks in 2usize..=8) {
        let dev = helena_model::cpu_device().autodiff();
        let codec_fp = sha256_hex(b"frozen-vae-codec").parse().unwrap();
        let pcfg = tiny_prior_config(4, 4, TemporalPriorHead::DeterministicHuber);
        let elements = batch * blocks * 4 * 4;
        let build = |scale: usize| {
            let tcfg = TemporalPriorTrainConfig {
                batch_size: batch,
                seq_blocks: blocks,
                huber_delta: f32::MIN_POSITIVE * scale as f32,
                ..tiny_train_config(10, 42)
            };
            TemporalPriorTrainer::new(pcfg.clone(), tcfg, codec_fp, clock(), &dev)
        };
        prop_assert!(build(elements).is_ok());
        prop_assert!(matches!(build(elements - 1), Err(Error::Validation(msg))
            if msg.contains("Huber max per-element gradient")));
    }
}

fn zero_huber_trainer(clip: f32) -> TemporalPriorTrainer {
    let dev = helena_model::cpu_device().autodiff();
    let pcfg = tiny_prior_config(4, 4, TemporalPriorHead::DeterministicHuber);
    let prior = TemporalPrior::try_init(pcfg, &dev)
        .unwrap()
        .map(&mut ZeroWeights);
    let tcfg = TemporalPriorTrainConfig {
        grad_clip_norm: Some(clip),
        ..tiny_train_config(10, 42)
    };
    let codec_fp = sha256_hex(b"frozen-vae-codec").parse().unwrap();
    TemporalPriorTrainer::from_prior(prior, tcfg, codec_fp, clock(), &dev).unwrap()
}

#[test]
fn rebinding_frozen_parameters_survives_a_validation_round_trip() {
    let source = zero_huber_trainer(1.0);
    let mut trainer = TemporalPriorTrainer::from_prior(
        source.prior().clone().no_grad(),
        source.train_config().clone(),
        source.codec_artifact_fingerprint(),
        clock(),
        source.device(),
    )
    .unwrap();
    trainer
        .train_step(Tensor::ones([1, 5, 4, 4], source.device()))
        .unwrap();
    let restored = trainer.prior().valid().train();
    let input = Tensor::zeros([1, 2, 4, 4], source.device());
    let loss = restored.forward_deterministic(input).unwrap().sum();
    let grads = burn::optim::GradientsParams::from_grads(loss.backward(), &restored);
    assert_eq!(grads.len(), burn::module::list_param_ids(&restored).len());
}

#[test]
fn training_requires_the_same_autodiff_context_before_mutation() {
    let plain = helena_model::cpu_device();
    let ad = plain.clone().autodiff();
    let checkpointed = ad.clone().gradient_checkpointing();
    let config = tiny_prior_config(4, 4, TemporalPriorHead::DeterministicHuber);
    let train = tiny_train_config(10, 42);
    let codec = sha256_hex(b"frozen-vae-codec").parse().unwrap();
    assert!(matches!(
        TemporalPriorTrainer::new(config.clone(), train.clone(), codec, clock(), &plain),
        Err(Error::Validation(message)) if message.contains("autodiff")
    ));
    for other in [&plain, &checkpointed] {
        let prior = TemporalPrior::try_init(config.clone(), other).unwrap();
        assert!(matches!(
            TemporalPriorTrainer::from_prior(prior, train.clone(), codec, clock(), &ad),
            Err(Error::Validation(_))
        ));
        let mut trainer = zero_huber_trainer(1.0);
        let batch = Tensor::ones([1, 5, 4, 4], other);
        assert!(matches!(
            trainer.train_step(batch),
            Err(Error::Validation(_))
        ));
        assert_eq!(trainer.step(), 0);
    }

    // Adam must restore the training strategy on every updated leaf.
    let mut trainer =
        TemporalPriorTrainer::new(config, train, codec, clock(), &checkpointed).unwrap();
    let batch = Tensor::ones([1, 5, 4, 4], &checkpointed);
    trainer.train_step(batch.clone()).unwrap();
    trainer.train_step(batch).unwrap();
}

// Only the output bias has a nonzero derivative before replacing the fixture gradients.
fn zero_huber_gradients(trainer: &TemporalPriorTrainer) -> burn::optim::GradientsParams {
    let input = Tensor::zeros([1, 2, 4, 4], trainer.device());
    let loss = trainer.prior().forward_deterministic(input).unwrap().sum();
    burn::optim::GradientsParams::from_grads(loss.backward(), trainer.prior())
}

#[test]
fn clipping_uses_one_global_scale_across_parameters() {
    let trainer = zero_huber_trainer(4.0);
    let prior = trainer.prior();
    let mut grads = zero_huber_gradients(&trainer);
    let ids = burn::module::list_param_ids(prior);
    let biases = [ids[26], ids[28]];
    for (id, raw) in biases.into_iter().zip([3.0_f32, 4.0]) {
        let [size] = grads.get::<1>(id).unwrap().dims();
        let mut values = vec![0.0_f32; size];
        values[0] = raw;
        grads.register(
            id,
            Tensor::<1>::from_data(
                TensorData::new(values, [size]),
                &trainer.device().clone().inner(),
            ),
        );
    }
    super::trainer::validate_and_clip_gradients(prior, &mut grads, Some(4.0)).unwrap();
    let [a, b] = biases.map(|id| {
        let data = grads.get::<1>(id).unwrap().into_data();
        data.as_slice::<f32>().unwrap()[0]
    });
    assert!((a - 2.4).abs() < 1e-6);
    assert!((b - 3.2).abs() < 1e-6);
    assert!((a.hypot(b) - 4.0).abs() < 1e-6);
}

#[test]
fn clipping_preserves_mixed_magnitudes_against_f64_even_for_tiny_ratios() {
    let pow = |exponent| 2.0_f32.powi(exponent);
    for (big, small, clip) in [
        (pow(100), -pow(-61), pow(60)),
        (pow(110), -pow(100), pow(-70)),
        (pow(127), -pow(127), pow(-125)),
    ] {
        let trainer = zero_huber_trainer(clip);
        let prior = trainer.prior();
        let mut grads = zero_huber_gradients(&trainer);
        let id = burn::module::list_param_ids(prior)[28];
        let mut bias = [0.0_f32; 16];
        bias[..2].copy_from_slice(&[big, small]);
        grads.register(
            id,
            Tensor::<1>::from_data(bias, &trainer.device().clone().inner()),
        );
        super::trainer::validate_and_clip_gradients(prior, &mut grads, Some(clip)).unwrap();
        let clipped = grads.get::<1>(id).unwrap().into_data();
        let ratio = f64::from(clip) / f64::from(big).hypot(f64::from(small));
        for (&actual, raw) in clipped.as_slice::<f32>().unwrap().iter().zip([big, small]) {
            let expected = f64::from(raw) * ratio;
            assert!(actual.is_normal());
            assert!((f64::from(actual) / expected - 1.0).abs() < 2e-7);
        }
    }
}

fn amplified_huber_trainer(
    head_out_weight: f32,
    huber_delta: f32,
    grad_clip_norm: Option<f32>,
) -> TemporalPriorTrainer {
    let dev = helena_model::cpu_device().autodiff();
    let config = tiny_prior_config(4, 4, TemporalPriorHead::DeterministicHuber);
    let prior = deterministic_prior(config, 31, &dev).map(&mut LargeHeadOutWeight {
        index: 0,
        head_out_weight,
    });
    let config = TemporalPriorTrainConfig {
        learning_rate: 1e-2,
        min_learning_rate: 1e-2,
        warmup_steps: 0,
        total_steps: 4,
        batch_size: 1,
        seq_blocks: 2,
        huber_delta,
        energy_samples: 2,
        grad_clip_norm,
        seed: 5,
    };
    let codec = sha256_hex(b"frozen-vae-codec").parse().unwrap();
    TemporalPriorTrainer::from_prior(prior, config, codec, clock(), &dev).unwrap()
}

fn weight_bits(trainer: &TemporalPriorTrainer) -> Vec<u32> {
    let model = trainer.prior();
    (0..burn::module::list_param_ids(model).len())
        .flat_map(|i| read_param_at_index(model, i))
        .map(f32::to_bits)
        .collect()
}

#[test]
fn unclipped_adam_second_moment_overflow_rolls_back_and_retries_exactly() {
    let dev = helena_model::cpu_device().autodiff();
    let mut trainer = amplified_huber_trainer(1e22, 1.0, None);
    let mut control = amplified_huber_trainer(1e22, 1.0, None);
    let before = weight_bits(&trainer);
    // Predictions stay zero. The finite head_in bias gradient overflows when squared.
    assert!(matches!(
        trainer.train_step(Tensor::ones([1, 2, 4, 4], &dev)),
        Err(Error::NonFinite {
            context: "temporal prior Adam optimizer moments"
        })
    ));
    assert_eq!(trainer.step(), 0);
    assert_eq!(weight_bits(&trainer), before);
    let safe = Tensor::full([1, 2, 4, 4], 1e-6, &dev);
    assert_eq!(
        trainer.train_step(safe.clone()).unwrap(),
        control.train_step(safe).unwrap()
    );
    assert_ne!(weight_bits(&trainer), before);
    assert_eq!(weight_bits(&trainer), weight_bits(&control));
}

#[test]
fn clipping_rejects_an_entirely_subnormal_update_before_commit() {
    // Sixteen equal head bias gradients give a maximum of clip / 4 after clipping.
    let dev = helena_model::cpu_device().autodiff();
    let batch = Tensor::<4>::ones([1, 5, 4, 4], &dev);
    let mut trainer = zero_huber_trainer(f32::MIN_POSITIVE);
    let before = read_param_at_index(trainer.prior(), 28);
    assert!(matches!(
        trainer.train_step(batch.clone()),
        Err(Error::Validation(msg)) if msg.contains("clipped gradient maximum")
    ));
    assert_eq!(trainer.step(), 0);
    assert_eq!(read_param_at_index(trainer.prior(), 28), before);
    let mut threshold = zero_huber_trainer(4.0 * f32::MIN_POSITIVE);
    threshold.train_step(batch).unwrap();
}

#[test]
fn graph_connected_batch_matches_materialized_update_and_preserves_caller_graph() {
    let dev = helena_model::cpu_device().autodiff();
    for used_context in [false, true] {
        let mut connected = zero_huber_trainer(1.0);
        let mut control = zero_huber_trainer(1.0);
        let snapshot = connected.prior().clone();
        let probe = Tensor::<4>::zeros([1, 5, 4, 4], &dev);
        if used_context {
            // A previous backward can consume only the backbone's graph.
            let context = snapshot.forward_context(probe.clone()).unwrap();
            let _ = context.sum().backward();
        }
        let batch = snapshot
            .forward_deterministic(probe)
            .unwrap()
            .add_scalar(1.0);
        let materialized = Tensor::<4>::from_data(batch.clone().into_data(), &dev);
        let expected = control.train_step(materialized).unwrap();
        let actual = connected.train_step(batch.clone()).unwrap();
        assert_eq!(actual, expected);
        let bias = read_param_at_index(connected.prior(), 28);
        assert_eq!(bias, read_param_at_index(control.prior(), 28));
        assert!(bias.iter().any(|v| v.abs() > 1e-4));

        // Each untouched head bias contributes once per block. Previously consumed
        // backbone leaves have no such guarantee in the caller's own Burn graph.
        let grads = burn::optim::GradientsParams::from_grads(batch.sum().backward(), &snapshot);
        let ids = burn::module::list_param_ids(&snapshot);
        if !used_context {
            assert_eq!(grads.len(), ids.len());
        }
        let head_grad = grads.get::<1>(ids[28]).unwrap();
        assert_eq!(
            head_grad.into_data().try_into_vec::<f32>().unwrap(),
            [5.0; 16]
        );
    }
}

#[test]
fn short_schedules_hold_the_floor_across_corpus_runs() {
    let dev = helena_model::cpu_device().autodiff();
    let (codec, corpus) = synth_corpus(4, 96);
    let model = tiny_prior_config(4, 4, TemporalPriorHead::DeterministicHuber);
    for warmup_steps in [1, 2] {
        let mut cfg = TemporalPriorTrainConfig {
            warmup_steps,
            ..tiny_train_config(2, 42)
        };
        let base = cfg.learning_rate;
        assert_eq!(cfg.lr_at_step(1).unwrap(), base);
        for step in [2, u64::MAX] {
            assert_eq!(cfg.lr_at_step(step).unwrap(), cfg.min_learning_rate);
        }
        cfg.min_learning_rate = 0.0;
        let prior = deterministic_prior(model.clone(), 31, &dev);
        let mut trainer =
            TemporalPriorTrainer::from_prior(prior, cfg, codec, clock(), &dev).unwrap();
        let mut rates = Vec::new();
        let mut record = |m: super::TemporalPriorStepMetrics| rates.push((m.step, m.learning_rate));
        let before = weight_bits(&trainer);
        let first = trainer.train_corpus(&corpus, 1, &mut record).unwrap();
        assert_eq!(first.steps_completed, 2);
        let trained = weight_bits(&trainer);
        assert_ne!(trained, before);
        let second = trainer.train_corpus(&corpus, 1, record).unwrap();
        assert_eq!(second.steps_completed, 4);
        assert_eq!(
            rates,
            [
                (1, base / warmup_steps as f64),
                (2, base),
                (3, 0.0),
                (4, 0.0)
            ]
        );
        assert_eq!(weight_bits(&trainer), trained);
    }
}

#[test]
fn schedule_workload_shapes_ids_bounds_clipping_and_rollback() {
    let dim = 4;
    let (codec_fp, corpus) = synth_corpus(dim, 96);
    let dev = helena_model::cpu_device().autodiff();

    // 1. Schedule validation: cancellation-free long zero-floor cosine decay stays
    //    strictly positive at the penultimate step, while underflow / subnormal / reversed fail.
    let valid_cfg = tiny_train_config(20, 7);
    assert!(valid_cfg.validate().is_ok());
    assert!(valid_cfg.lr_at_step(0).unwrap() < valid_cfg.lr_at_step(3).unwrap());
    assert!((valid_cfg.lr_at_step(3).unwrap() - valid_cfg.learning_rate).abs() < 1e-12);
    assert!((valid_cfg.lr_at_step(19).unwrap() - valid_cfg.min_learning_rate).abs() < 1e-12);

    // JSON round-trip for grad_clip_norm: finite & None round-trip; NaN/Inf/null fail closed.
    let ser_some = serde_json::to_string(&valid_cfg).unwrap();
    assert_eq!(
        serde_json::from_str::<TemporalPriorTrainConfig>(&ser_some).unwrap(),
        valid_cfg
    );
    let none_clip = TemporalPriorTrainConfig {
        grad_clip_norm: None,
        ..valid_cfg.clone()
    };
    let ser_none = serde_json::to_string(&none_clip).unwrap();
    assert!(!ser_none.contains("grad_clip_norm"));
    assert_eq!(
        serde_json::from_str::<TemporalPriorTrainConfig>(&ser_none).unwrap(),
        none_clip
    );
    for invalid_clip in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 0.0] {
        let bad = TemporalPriorTrainConfig {
            grad_clip_norm: Some(invalid_clip),
            ..valid_cfg.clone()
        };
        assert!(serde_json::to_string(&bad).is_err());
    }
    let mut null_clip_val: serde_json::Value = serde_json::from_str(&ser_some).unwrap();
    null_clip_val["grad_clip_norm"] = serde_json::Value::Null;
    assert!(serde_json::from_value::<TemporalPriorTrainConfig>(null_clip_val).is_err());

    // total_steps above i32::MAX (Burn Adam's i32 counter ceiling) fails closed.
    let over_i32 = TemporalPriorTrainConfig {
        total_steps: (i32::MAX as u64) + 1,
        ..valid_cfg.clone()
    };
    assert!(over_i32.validate().is_err());

    let long_zero_floor = TemporalPriorTrainConfig {
        learning_rate: 0.001,
        min_learning_rate: 0.0,
        warmup_steps: 0,
        total_steps: 1_000_000_001,
        batch_size: 1,
        seq_blocks: 2,
        huber_delta: 1.0,
        energy_samples: 2,
        grad_clip_norm: None,
        seed: 0,
    };
    assert!(long_zero_floor.validate().is_ok());
    let penultimate_lr = long_zero_floor.lr_at_step(999_999_999).unwrap();
    assert!((penultimate_lr - 2.467_401_1e-21).abs() < 1e-26 && (penultimate_lr as f32) > 0.0);
    assert_eq!(long_zero_floor.lr_at_step(1_000_000_000).unwrap(), 0.0);

    let underflow_penultimate = TemporalPriorTrainConfig {
        learning_rate: f64::from(f32::MIN_POSITIVE),
        min_learning_rate: 0.0,
        warmup_steps: 0,
        total_steps: 10_001,
        ..long_zero_floor.clone()
    };
    assert!(underflow_penultimate.validate().is_err());

    for bad in [
        TemporalPriorTrainConfig {
            learning_rate: 1e-40,
            min_learning_rate: 0.0,
            warmup_steps: 1,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            min_learning_rate: 1e-100,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            min_learning_rate: valid_cfg.learning_rate * 2.0,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            warmup_steps: 25,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            seq_blocks: 1,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            energy_samples: 1,
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            grad_clip_norm: Some(0.0),
            ..valid_cfg.clone()
        },
        TemporalPriorTrainConfig {
            grad_clip_norm: Some(1e-40),
            ..valid_cfg.clone()
        },
    ] {
        assert!(bad.validate().is_err());
        assert!(bad.lr_at_step(0).is_err());
    }

    // Subnormal or workload-underflowing Huber delta fails closed at both config
    // construction and caller-supplied batch sizes, leaving step/weights unchanged.
    let subnormal_huber = TemporalPriorTrainConfig {
        huber_delta: 2.0f32.powi(-140),
        ..valid_cfg.clone()
    };
    assert!(subnormal_huber.validate().is_err());

    let edge_huber_pcfg = tiny_prior_config(dim, 4, TemporalPriorHead::DeterministicHuber);
    let edge_huber_tcfg = TemporalPriorTrainConfig {
        batch_size: 1,
        seq_blocks: 2,
        huber_delta: f32::MIN_POSITIVE * 32.0,
        ..valid_cfg.clone()
    };
    let edge_huber_prior = deterministic_prior(edge_huber_pcfg.clone(), 41, &dev);
    // Doubling the batch halves the maximum per-element gradient below normal f32.
    assert!(matches!(
        TemporalPriorTrainer::from_prior(
            edge_huber_prior.clone(),
            TemporalPriorTrainConfig {
                batch_size: 2,
                ..edge_huber_tcfg.clone()
            },
            codec_fp,
            clock(),
            &dev,
        ),
        Err(Error::Validation(ref msg)) if msg.contains("Huber max per-element gradient")
    ));
    let mut edge_huber_trainer = TemporalPriorTrainer::from_prior(
        edge_huber_prior,
        edge_huber_tcfg,
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();
    let edge_w_before = read_param_at_index(edge_huber_trainer.prior(), 28);
    let oversized_huber_batch = Tensor::<4>::ones([2, 2, 4, dim], &dev);
    assert!(matches!(
        edge_huber_trainer.train_step(oversized_huber_batch),
        Err(Error::Validation(ref msg)) if msg.contains("Huber max per-element gradient")
    ));
    assert_eq!(edge_huber_trainer.step(), 0);
    assert_eq!(
        read_param_at_index(edge_huber_trainer.prior(), 28),
        edge_w_before
    );

    // 2. Attention-matrix preflight and separated forward vs. energy-loss workload caps.
    let attn_prior_cfg = TemporalPriorConfig::new(1, 1, 4, TemporalPriorHead::DeterministicHuber)
        .with_local_channels(4)
        .with_model_channels(8)
        .with_heads(1)
        .with_mlp_channels(8);
    let attn_train_cfg = TemporalPriorTrainConfig {
        batch_size: 1,
        seq_blocks: 8_193,
        ..valid_cfg.clone()
    };
    assert!(matches!(
        TemporalPriorTrainer::new(
            attn_prior_cfg.clone(),
            attn_train_cfg,
            codec_fp,
            clock(),
            &dev
        ),
        Err(Error::Validation(_))
    ));
    assert!(attn_prior_cfg.validate_sequence_workload(1, 2, 2).is_err());

    let ed_large_cfg = TemporalPriorConfig::new(
        256,
        64,
        2,
        TemporalPriorHead::EnergyDistance { noise_dim: 8 },
    )
    .with_local_channels(4)
    .with_model_channels(8)
    .with_heads(1)
    .with_mlp_channels(8);
    assert!(ed_large_cfg.validate_sequence_workload(1, 2, 1).is_ok());
    assert!(ed_large_cfg.validate_training_workload(1, 2, 1).is_err());
    assert!(ed_large_cfg.validate_sequence_workload(1, 2, 64).is_ok());
    assert!(ed_large_cfg.validate_training_workload(1, 2, 64).is_err());
    let ed_forward_prior = TemporalPrior::try_init(ed_large_cfg, &dev).unwrap();
    let ed_x = Tensor::<4>::zeros([1, 2, 64, 256], &dev);
    let ed_noise = Tensor::<4>::zeros([1, 64, 2, 8], &dev);
    let ed_samples = ed_forward_prior
        .forward_energy_samples(ed_x.clone(), ed_noise)
        .unwrap();
    assert_eq!(ed_samples.dims(), [1, 64, 2, 64, 256]);
    assert!(helena_model::temporal_prior_energy_distance(ed_samples, ed_x).is_err());

    // 3. Transposed weights and duplicate Burn ParamId snapshots fail closed before forward.
    let pcfg = tiny_prior_config(dim, 4, TemporalPriorHead::EnergyDistance { noise_dim: 8 });
    let init_prior = deterministic_prior(pcfg.clone(), 11, &dev);
    let transposed_prior = init_prior
        .clone()
        .map(&mut TransposeFirstNonSquareMatrix(false));
    assert!(matches!(
        TemporalPriorTrainer::from_prior(
            transposed_prior.clone(),
            tiny_train_config(10, 42),
            codec_fp,
            clock(),
            &dev,
        ),
        Err(Error::Shape { .. })
    ));
    assert!(matches!(
        evaluate_prior(&transposed_prior.valid(), &corpus, 5, 2, 4, 0.5, 3, 7, &dev),
        Err(Error::Shape { .. })
    ));

    // Lazy parameter whose declared `lazy_shape()` matches config while its
    // `init_mapper` transposes the materialized weight must fail closed in both
    // `from_prior` and `evaluate_prior` with `Error::Shape` (never panicking in matmul).
    let mut lazy_mapper = LazyTransposeFirstNonSquareMatrix(false);
    let lazy_transposed_prior = init_prior.clone().map(&mut lazy_mapper);
    assert!(lazy_mapper.0);
    assert!(matches!(
        TemporalPriorTrainer::from_prior(
            lazy_transposed_prior.clone(),
            tiny_train_config(10, 42),
            codec_fp,
            clock(),
            &dev,
        ),
        Err(Error::Shape { .. })
    ));
    let mut lazy_eval_mapper = LazyTransposeFirstNonSquareMatrix(false);
    let lazy_transposed_eval = init_prior.valid().map(&mut lazy_eval_mapper);
    assert!(lazy_eval_mapper.0);
    assert!(matches!(
        evaluate_prior(&lazy_transposed_eval, &corpus, 5, 2, 4, 0.5, 3, 7, &dev),
        Err(Error::Shape { .. })
    ));

    let mut aliaser = AliasSecondSquareMatrixId {
        first_id: None,
        aliased: false,
    };
    let dup_id_prior = init_prior.clone().map(&mut aliaser);
    assert!(aliaser.aliased);
    assert!(matches!(
        TemporalPriorTrainer::from_prior(
            dup_id_prior,
            tiny_train_config(10, 42),
            codec_fp,
            clock(),
            &dev,
        ),
        Err(Error::Validation(ref msg)) if msg.contains("duplicate parameter IDs")
    ));

    // Selectively F64-cast parameter fails closed in BOTH `from_prior` and `evaluate_prior`.
    let f64_param_prior = init_prior.clone().map(&mut CastFirstParamF64(false));
    assert!(matches!(
        TemporalPriorTrainer::from_prior(
            f64_param_prior.clone(),
            tiny_train_config(10, 42),
            codec_fp,
            clock(),
            &dev,
        ),
        Err(Error::Validation(ref msg)) if msg.contains("expected F32")
    ));
    assert!(matches!(
        evaluate_prior(&f64_param_prior.valid(), &corpus, 5, 2, 4, 0.5, 3, 7, &dev),
        Err(Error::Validation(ref msg)) if msg.contains("expected F32")
    ));

    // Shared tracked tensor across two distinct ParamIds is rebound into independent
    // leaves by `from_prior`, updating both projections cleanly without dropped gradients.
    let mut sharer = ShareSecondSquareMatrixTensor {
        first_tensor: None,
        shared: false,
    };
    let shared_node_prior = init_prior.clone().map(&mut sharer);
    assert!(sharer.shared);
    let mut shared_trainer = TemporalPriorTrainer::from_prior(
        shared_node_prior,
        tiny_train_config(10, 42),
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();
    let mut sample_rng = rand::rngs::StdRng::seed_from_u64(55);
    let shared_batch = corpus
        .sample_batch(TemporalPriorSplit::Train, 4, 5, 2, &mut sample_rng, &dev)
        .unwrap();
    // Both projections (indices 10 and 12) must receive independent nonzero updates.
    let p10_before = read_param_at_index(shared_trainer.prior(), 10);
    let p12_before = read_param_at_index(shared_trainer.prior(), 12);
    assert_eq!(p10_before, p12_before);
    shared_trainer.train_step(shared_batch).unwrap();
    let p10_after = read_param_at_index(shared_trainer.prior(), 10);
    let p12_after = read_param_at_index(shared_trainer.prior(), 12);
    assert_ne!(p10_before, p10_after);
    assert_ne!(p12_before, p12_after);
    assert_ne!(p10_after, p12_after);

    // 4. Overflow-safe global L2 gradient clipping: finite 1e20 gradient moves
    //    `head_in.bias` cleanly (NOT zeroed by f32 grad^2 overflow), while an
    //    overflowed Inf gradient (1e38 weight) fails closed without committing.
    let mut clip_trainer = amplified_huber_trainer(1e20, 1.0, Some(1.0));
    let unit_blocks = Tensor::<4>::ones([1, 2, 4, dim], &dev);
    let bias_before = read_param_at_index(clip_trainer.prior(), 26);
    assert!(bias_before.iter().all(|&v| v == 0.0));
    clip_trainer.train_step(unit_blocks.clone()).unwrap();
    let bias_after = read_param_at_index(clip_trainer.prior(), 26);
    assert!(
        bias_after.iter().any(|&v| v.abs() > 1e-4 && v.is_finite()),
        "1e20 finite gradient must update head_in.bias after overflow-safe clipping, got {bias_after:?}"
    );

    let mut inf_trainer = amplified_huber_trainer(3e38, 100.0, Some(1.0));
    let big_blocks = Tensor::<4>::full([1, 2, 4, dim], 4.0, &dev);
    assert!(matches!(
        inf_trainer.train_step(big_blocks),
        Err(Error::NonFinite { .. })
    ));
    assert_eq!(inf_trainer.step(), 0);
    assert!(
        read_param_at_index(inf_trainer.prior(), 26)
            .iter()
            .all(|&v| v == 0.0)
    );

    // 5. Provenance enforcement (codec + clock), `train_step` max_abs_latent guard,
    //    and production staged finiteness validators roll back bit-identically.
    let bounded_pcfg =
        tiny_prior_config(dim, 4, TemporalPriorHead::EnergyDistance { noise_dim: 8 })
            .with_max_abs_latent(Some(1.0));
    let bounded_init = deterministic_prior(bounded_pcfg, 11, &dev);
    let mut trainer = TemporalPriorTrainer::from_prior(
        bounded_init.clone(),
        tiny_train_config(10, 42),
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();
    let mut control = TemporalPriorTrainer::from_prior(
        bounded_init.clone(),
        tiny_train_config(10, 42),
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();

    let other_codec: Fingerprint = sha256_hex(b"different-codec").parse().unwrap();
    let other_codec_corpus = TemporalPriorCorpus::from_sequences(
        other_codec,
        vec![
            mk_seq(
                "t",
                "s1",
                TemporalPriorSplit::Train,
                synth_latent(64, dim, 0.0, clock()),
            ),
            mk_seq(
                "e",
                "s2",
                TemporalPriorSplit::Eval,
                synth_latent(64, dim, 1.0, clock()),
            ),
        ],
        Some(1.0),
    )
    .unwrap();
    assert!(matches!(
        trainer.evaluate(&other_codec_corpus, 4, 1),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        trainer.train_corpus(&other_codec_corpus, 4, |_| {}),
        Err(Error::Validation(_))
    ));

    let other_tb = TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(64).unwrap(),
    );
    let other_clock_corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "t",
                "s1",
                TemporalPriorSplit::Train,
                synth_latent(64, dim, 0.0, other_tb),
            ),
            mk_seq(
                "e",
                "s2",
                TemporalPriorSplit::Eval,
                synth_latent(64, dim, 1.0, other_tb),
            ),
        ],
        Some(1.0),
    )
    .unwrap();
    assert!(matches!(
        trainer.evaluate(&other_clock_corpus, 4, 1),
        Err(Error::ClockMismatch { .. })
    ));

    let mut rng_a = rand::rngs::StdRng::seed_from_u64(900);
    let batch1 = corpus
        .sample_batch(TemporalPriorSplit::Train, 4, 5, 2, &mut rng_a, &dev)
        .unwrap();
    let batch2 = corpus
        .sample_batch(TemporalPriorSplit::Train, 4, 5, 2, &mut rng_a, &dev)
        .unwrap();
    let batch3 = corpus
        .sample_batch(TemporalPriorSplit::Train, 4, 5, 2, &mut rng_a, &dev)
        .unwrap();

    let m1_a = trainer.train_step(batch1.clone()).unwrap();
    let m1_b = control.train_step(batch1).unwrap();
    assert_eq!(m1_a, m1_b);

    // 5a. `train_step` enforces `max_abs_latent = Some(1.0)` before forward (2.0 rejected).
    let over_bound_batch = Tensor::<4>::full([2, 5, 4, dim], 2.0, &dev);
    assert!(matches!(
        trainer.train_step(over_bound_batch),
        Err(Error::Validation(ref msg)) if msg.contains("max_abs_latent")
    ));
    // 5b. Non-finite staged parameter caught by production `ensure_params_finite`.
    assert!(matches!(
        trainer.train_step_with_staged_hook(batch2.clone(), |prior, _| {
            *prior = prior.clone().map(&mut InjectFirstParamNan(false));
        }),
        Err(Error::NonFinite { .. })
    ));
    // 5c. Non-finite staged Adam moment caught by production `ensure_optimizer_finite`.
    assert!(matches!(
        trainer.train_step_with_staged_hook(batch2.clone(), |_, opt| {
            corrupt_first_adam_moment(opt);
        }),
        Err(Error::NonFinite { .. })
    ));
    // 5d. Simulated staged readback failure rolls back cleanly.
    assert!(matches!(
        trainer.train_step_with_validator(batch2.clone(), |_p, _opt| {
            Err(Error::validation("simulated staged readback failure"))
        }),
        Err(Error::Validation(_))
    ));
    assert_eq!(trainer.step(), control.step());

    // Subsequent stochastic updates match untouched `control` bit-for-bit.
    assert_eq!(
        trainer.train_step(batch2.clone()).unwrap(),
        control.train_step(batch2).unwrap()
    );
    assert_eq!(
        trainer.train_step(batch3.clone()).unwrap(),
        control.train_step(batch3).unwrap()
    );
    assert_eq!(
        trainer.evaluate(&corpus, 8, 77).unwrap(),
        control.evaluate(&corpus, 8, 77).unwrap()
    );

    // 5e. Only the failing step rolls back, including both RNG streams.
    let corpus_rb_cfg = TemporalPriorTrainConfig {
        learning_rate: 5e-3,
        min_learning_rate: 5e-3,
        warmup_steps: 0,
        total_steps: 3,
        batch_size: 2,
        seq_blocks: 5,
        huber_delta: 0.5,
        energy_samples: 3,
        grad_clip_norm: Some(1.0),
        seed: 77,
    };
    let mut corpus_rb_trainer = TemporalPriorTrainer::from_prior(
        bounded_init.clone(),
        corpus_rb_cfg.clone(),
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();
    // Four uninterrupted constant-LR steps must match one commit plus a full retry.
    let mut corpus_rb_control = TemporalPriorTrainer::from_prior(
        bounded_init,
        TemporalPriorTrainConfig {
            total_steps: 4,
            ..corpus_rb_cfg
        },
        codec_fp,
        clock(),
        &dev,
    )
    .unwrap();
    let mut rb_losses = Vec::new();
    // An unusable held-out split must fail before any train step or callback.
    let (_, short_eval) = synth_corpus(dim, 4 * 5 - 1);
    for (data, limit, reason) in [
        (&corpus, 0, "eval_max_windows"),
        (&short_eval, 8, "eval split"),
    ] {
        assert!(matches!(
            corpus_rb_trainer.train_corpus(data, limit, |m| rb_losses.push(m)),
            Err(Error::Validation(message)) if message.contains(reason)
        ));
        assert_eq!(corpus_rb_trainer.step(), 0);
        assert!(rb_losses.is_empty());
    }
    for fail_at in [0, 1] {
        assert!(matches!(
            corpus_rb_trainer.train_corpus_with_validator(
                &corpus,
                8,
                |m| rb_losses.push(m),
                |step_idx, _, _| {
                    if step_idx == fail_at {
                        Err(Error::validation("injected corpus failure"))
                    } else {
                        Ok(())
                    }
                },
            ),
            Err(Error::Validation(_))
        ));
        assert_eq!(corpus_rb_trainer.step(), fail_at);
        assert_eq!(rb_losses.len() as u64, fail_at);
    }
    let mut ctrl_losses = Vec::new();
    let rb_rep = corpus_rb_trainer
        .train_corpus(&corpus, 8, |m| rb_losses.push(m))
        .unwrap();
    let ctrl_rep = corpus_rb_control
        .train_corpus(&corpus, 8, |m| ctrl_losses.push(m))
        .unwrap();
    assert_eq!(rb_rep.steps_completed, 4);
    assert_eq!(rb_losses, ctrl_losses);
    assert_eq!(rb_rep.eval, ctrl_rep.eval);
    assert_eq!(
        read_param_at_index(corpus_rb_trainer.prior(), 28),
        read_param_at_index(corpus_rb_control.prior(), 28)
    );

    // 6. Undefined ratios return None on constant eval & block_frames == 1, and
    //    hand-computed 3-window (batch_size=2) weighted partial-batch metrics match exactly.
    let const_corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "t",
                "s1",
                TemporalPriorSplit::Train,
                synth_latent(64, dim, 0.0, clock()),
            ),
            mk_seq(
                "e",
                "s2",
                TemporalPriorSplit::Eval,
                constant_latent(64, dim, 0.5, clock()),
            ),
        ],
        Some(1.0),
    )
    .unwrap();
    let const_eval = trainer.evaluate(&const_corpus, 4, 7).unwrap();
    assert_eq!(const_eval.hold_last_frame_mse, 0.0);
    assert_eq!(const_eval.mse_gain_vs_hold_last_frame, None);
    assert_eq!(const_eval.block_boundary_jump_ratio, None);

    let b1_cfg = tiny_prior_config(dim, 1, TemporalPriorHead::DeterministicHuber);
    let b1_prior = deterministic_prior(b1_cfg, 19, &dev).valid();
    let b1_eval = evaluate_prior(&b1_prior, &corpus, 5, 2, 8, 0.5, 2, 7, &dev).unwrap();
    assert_eq!(b1_eval.block_boundary_jump_ratio, None);
    assert!(b1_eval.mse_gain_vs_hold_last_frame.is_some());

    let exact_cfg = TemporalPriorConfig::new(1, 2, 2, TemporalPriorHead::DeterministicHuber)
        .with_local_channels(4)
        .with_model_channels(8)
        .with_heads(2)
        .with_mlp_channels(8);
    let zero_prior = TemporalPrior::try_init(exact_cfg, &dev)
        .unwrap()
        .map(&mut ZeroWeights);
    let hand_eval_vals = vec![0.0, 1.0, 2.0, 3.0, 0.0, 2.0, 4.0, 6.0, 0.0, 3.0, 6.0, 9.0];
    let hand_corpus = TemporalPriorCorpus::from_sequences(
        codec_fp,
        vec![
            mk_seq(
                "tr",
                "s-tr",
                TemporalPriorSplit::Train,
                Latent::<Continuous>::new(FrameSeq::new(4, 1, vec![0.0; 4]).unwrap(), clock()),
            ),
            mk_seq(
                "ev",
                "s-ev",
                TemporalPriorSplit::Eval,
                Latent::<Continuous>::new(FrameSeq::new(12, 1, hand_eval_vals).unwrap(), clock()),
            ),
        ],
        Some(16.0),
    )
    .unwrap();
    let hand = evaluate_prior(&zero_prior, &hand_corpus, 2, 2, 10, 100.0, 2, 0, &dev).unwrap();
    assert_eq!(hand.windows_evaluated, 3);
    assert!((hand.causal_mse - 182.0 / 6.0).abs() < 1e-10);
    assert!((hand.repeat_prev_block_mse - 112.0 / 6.0).abs() < 1e-10);
    assert!((hand.hold_last_frame_mse - 70.0 / 6.0).abs() < 1e-10);
    assert!((hand.mse_gain_vs_hold_last_frame.unwrap() - (70.0 - 182.0) / 70.0).abs() < 1e-10);
    assert!((hand.block_boundary_jump_ratio.unwrap() - 1.0).abs() < 1e-10);
    assert_eq!(hand.huber_loss, hand.primary_loss);
    assert!((hand.primary_loss - 98.0 / 12.0).abs() < 1e-5);
}

#[test]
fn all_three_heads_train_replay_deterministically_and_roundtrip_checkpoint() {
    let dim = 4;
    let (codec_fp, corpus) = synth_corpus(dim, 96);
    #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
    let recipe: RecipeFingerprint = serde_json::from_value(serde_json::json!(
        Fingerprint::of(&"phase8-trainer-test").unwrap()
    ))
    .unwrap();
    let dev = helena_model::cpu_device().autodiff();

    for head in [
        TemporalPriorHead::DeterministicHuber,
        TemporalPriorHead::DiagonalGaussian,
        TemporalPriorHead::EnergyDistance { noise_dim: 8 },
    ] {
        let pcfg = tiny_prior_config(dim, 4, head);
        let tcfg = tiny_train_config(32, 42);
        let eval_seed = tcfg.seed ^ 0xA5A5_5A5A;
        let init_prior = deterministic_prior(pcfg.clone(), 123, &dev);

        let mut trainer_a = TemporalPriorTrainer::from_prior(
            init_prior.clone(),
            tcfg.clone(),
            codec_fp,
            clock(),
            &dev,
        )
        .unwrap();
        let eval_init = trainer_a.evaluate(&corpus, 8, eval_seed).unwrap();
        let mut losses_a = Vec::new();
        let report_a = trainer_a
            .train_corpus(&corpus, 8, |m| losses_a.push(m.loss))
            .unwrap();
        assert_eq!(report_a.steps_completed, 32);
        assert!(
            report_a.eval.primary_loss < eval_init.primary_loss,
            "head {head:?} held-out eval loss did not decrease: init={} final={}",
            eval_init.primary_loss,
            report_a.eval.primary_loss
        );
        assert!(report_a.eval.windows_evaluated > 0);
        let score = match head {
            TemporalPriorHead::DeterministicHuber => Some(report_a.eval.huber_loss),
            TemporalPriorHead::DiagonalGaussian => report_a.eval.gaussian_nll,
            TemporalPriorHead::EnergyDistance { .. } => report_a.eval.energy_distance,
        };
        assert_eq!(score, Some(report_a.eval.primary_loss));
        assert!(report_a.eval.primary_loss.is_finite());
        assert!(report_a.eval.causal_mse.is_finite());
        assert!(report_a.eval.mse_gain_vs_hold_last_frame.is_some());
        assert!(report_a.eval.block_boundary_jump_ratio.is_some());

        // Identical initial weights + seed replay bit-identically independent of global RNG.
        let mut trainer_b =
            TemporalPriorTrainer::from_prior(init_prior, tcfg.clone(), codec_fp, clock(), &dev)
                .unwrap();
        let mut losses_b = Vec::new();
        let report_b = trainer_b
            .train_corpus(&corpus, 8, |m| losses_b.push(m.loss))
            .unwrap();
        assert_eq!(losses_a, losses_b, "head {head:?} replay diverged");
        assert_eq!(report_a.eval, report_b.eval);

        #[cfg(any(target_os = "macos", target_os = "android", target_os = "linux"))]
        {
            use std::os::unix::fs::PermissionsExt as _;

            let eval_before = trainer_a.evaluate(&corpus, 8, eval_seed).unwrap();
            let ckpt_dir = tempfile::Builder::new()
                .permissions(std::fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap();
            let meta = trainer_a
                .save_checkpoint(ckpt_dir.path(), "unit-run", recipe)
                .unwrap();
            assert_eq!(meta.provenance.step, 32);
            assert_eq!(meta.codec_artifact_fingerprint, codec_fp);
            assert_eq!(meta.time_base, clock());
            let (_, reloaded, _) =
                load_temporal_prior(ckpt_dir.path(), &recipe, &codec_fp, clock(), &pcfg, &dev)
                    .unwrap();
            let eval_reloaded = evaluate_prior(
                &reloaded,
                &corpus,
                tcfg.seq_blocks,
                tcfg.batch_size,
                8,
                tcfg.huber_delta,
                tcfg.energy_samples,
                eval_seed,
                &dev,
            )
            .unwrap();
            assert_eq!(eval_before, eval_reloaded);
        }
    }
}

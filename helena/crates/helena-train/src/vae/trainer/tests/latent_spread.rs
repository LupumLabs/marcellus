use super::*;

#[test]
fn latent_spread_rejects_single_latent_observation() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &tiny_config(),
            objective_with_latent_spread(0.1, 8),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let err = t
        .train_step(&WaveformBatch::mono(vec![0.1; 8]).unwrap())
        .unwrap_err();

    assert!(
        err.to_string().contains("latent_spread"),
        "error should name the failed latent spread invariant: {err}"
    );
}

#[test]
fn latent_spread_covariance_rejects_oversized_latent_dim_at_trainer_init() {
    let device = helena_model::cpu_device().autodiff();
    let mut cfg = tiny_config();
    cfg.encoder.latent_dim = 4097;
    cfg.decoder.latent_dim = 4097;
    let obj = objective(0.0).with_latent_spread(
        VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    let Err(err) = VaeTrainerConfig::new().with_learning_rate(1e-3).init(
        &cfg,
        obj,
        VaeBetaSchedule::Constant,
        None,
        VaeStepDiagnostics::none(),
        &device,
    ) else {
        panic!("expected trainer init to reject latent_dim = 4097 with covariance enabled");
    };
    assert!(
        matches!(err, helena::Error::Validation(_)) && err.to_string().contains("workspace budget"),
        "unexpected error: {err:?}"
    );

    // Valid width (1500 <= 2048) whose objective min_signal_len (32) and encoder stride (8)
    // require at least 4 observations (2 * 1500 * 1499 * 4 = 17.99M > 16.78M) must also be
    // rejected at trainer init before allocating model weights.
    let mut cfg_infeasible = tiny_config();
    cfg_infeasible.encoder.latent_dim = 1500;
    cfg_infeasible.decoder.latent_dim = 1500;
    let obj_infeasible = VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(32, 8)], &device).unwrap(),
        ),
        0.0,
    )
    .unwrap()
    .with_latent_spread(
        VaeLatentSpread::new(0.1, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    let Err(err_infeasible) = VaeTrainerConfig::new().with_learning_rate(1e-3).init(
        &cfg_infeasible,
        obj_infeasible,
        VaeBetaSchedule::Constant,
        None,
        VaeStepDiagnostics::none(),
        &device,
    ) else {
        panic!("expected trainer init to reject infeasible minimum covariance workload");
    };
    assert!(
        matches!(err_infeasible, helena::Error::Validation(_))
            && err_infeasible.to_string().contains("workspace budget"),
        "unexpected error for infeasible minimum workload: {err_infeasible:?}"
    );
}

#[test]
fn covariance_workload_rejection_preserves_trainer_rng_for_retry() {
    let device = helena_model::cpu_device().autodiff();
    let mut cfg = tiny_config();
    cfg.encoder.latent_dim = 512;
    cfg.decoder.latent_dim = 512;
    let vae = cfg.try_init(&device).unwrap();
    let (encoder, decoder, synth) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    // Materialize Burn's lazy initializers before cloning so both trainers start with
    // bit-identical weights independent of parallel test RNG interleaving.
    let dir = tempfile::tempdir().unwrap();
    save_weights(&params, dir.path().join("init.helmlp")).unwrap();
    let make_trainer = |params: VaeParams, synth| {
        let obj = objective(0.0).with_latent_spread(
            VaeLatentSpread::new(0.1, 1.0)
                .unwrap()
                .with_covariance_weight(1.0)
                .unwrap(),
        );
        VaeTrainerConfig::new()
            .with_learning_rate(1e-3)
            .with_seed(42)
            .init_with_parts(VaeTrainerInit {
                config: &cfg,
                params,
                synth,
                objective: obj,
                beta_schedule: VaeBetaSchedule::Constant,
                smoothness: None,
                diagnostics: VaeStepDiagnostics::none(),
                device: &device,
                steps_completed: 0,
            })
            .unwrap()
    };
    let synth2 = cfg.synth.try_init(&device).unwrap();
    let mut fresh = make_trainer(params.clone(), synth);
    let mut retried = make_trainer(params, synth2);
    let stride = retried.params().encoder().total_stride();
    // 512 * 511 / 2 * 256 = 33.5M pairwise steps > 16.7M budget; must fail before RNG draw.
    let oversized_clip = WaveformBatch::mono(vec![0.1; 256 * stride]).unwrap();
    let err = retried.train_step(&oversized_clip).unwrap_err();
    assert!(
        matches!(err, helena::Error::Validation(_)) && err.to_string().contains("workspace budget"),
        "expected workload rejection before RNG draw, got {err:?}"
    );

    let valid_clip = WaveformBatch::mono(
        (0..4 * stride)
            .map(|i| (i as f32 * 0.3).sin() * 0.5)
            .collect(),
    )
    .unwrap();
    let fresh_loss = fresh.train_step(&valid_clip).unwrap().loss();
    let retried_loss = retried.train_step(&valid_clip).unwrap().loss();
    assert_eq!(
        retried_loss.to_bits(),
        fresh_loss.to_bits(),
        "rejected workload clip must not advance trainer RNG"
    );
}

#[test]
fn latent_spread_enabled_trainer_steps_stay_finite() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &tiny_config(),
            objective_with_latent_spread(0.1, 16),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let stride = t.params().encoder().total_stride();
    let clip = WaveformBatch::mono(
        (0..4 * stride)
            .map(|i| (i as f32 * 0.3).sin() * 0.5)
            .collect(),
    )
    .unwrap();

    for _ in 0..4 {
        let loss = t.train_step(&clip).unwrap().loss();
        assert!(
            loss.is_finite(),
            "latent spread step produced a non-finite loss: {loss}"
        );
    }
}

#[test]
fn covariance_gradient_overflow_aborts_step_without_mutating_params_or_step_count() {
    use burn::module::{Module, ModuleMapper, Param};

    struct DeterministicOverflowEncoder {
        row0_scale: f32,
        row1_scale: f32,
        scaled_head: bool,
    }

    impl ModuleMapper for DeterministicOverflowEncoder {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let dims = param.val().dims();
            if D == 3 && dims[0] == 4 && dims[1] == 8 {
                self.scaled_head = true;
                return param.map(|t| {
                    let device = t.device();
                    let row_len = dims[1] * dims[2];
                    let total: usize = dims.iter().product();
                    let values: Vec<f32> = (0..total)
                        .map(|idx| match idx / row_len {
                            0 => self.row0_scale,
                            1 => self.row1_scale,
                            _ => 0.0,
                        })
                        .collect();
                    Tensor::from_data(TensorData::new(values, dims), &device).require_grad()
                });
            }
            if D == 1 {
                return param.map(|t| t.zeros_like().require_grad());
            }
            param.map(|t| {
                let device = t.device();
                let total: usize = dims.iter().product();
                Tensor::from_data(TensorData::new(vec![0.1f32; total], dims), &device)
                    .require_grad()
            })
        }
    }

    struct ZeroDecoder;

    impl ModuleMapper for ZeroDecoder {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            param.map(|t| t.zeros_like().require_grad())
        }
    }

    // Verify both (a) non-finite restored gradient (> f32::MAX) and (b) finite gradient whose
    // square overflows Adam's f32 second moment (> sqrt(f32::MAX)) fail closed with diagnostics
    // disabled before mutating parameters or advancing steps_completed.
    for (case, row0_scale, row1_scale) in [
        ("non-finite gradient", 1.0e18f32, 1.0e-3f32),
        (
            "finite gradient with overflowing square",
            1.0e16f32,
            1.0e-3f32,
        ),
    ] {
        let device = helena_model::cpu_device().autodiff();
        let config = tiny_config();
        let vae = config.try_init(&device).unwrap();
        let (encoder, decoder, synth) = vae.into_parts();
        let mut head_mapper = DeterministicOverflowEncoder {
            row0_scale,
            row1_scale,
            scaled_head: false,
        };
        let encoder = encoder.map(&mut head_mapper);
        assert!(
            head_mapper.scaled_head,
            "encoder head weight must be scaled"
        );
        let decoder = decoder.map(&mut ZeroDecoder);
        let params = VaeParams::from_parts(encoder, decoder);
        let policy = VaeLatentSpread::new(0.5, 2.0)
            .unwrap()
            .with_covariance_weight(1.0e6)
            .unwrap();
        let obj = VaeObjective::new(
            VaeReconstructionObjective::spectral_only(
                MultiResolutionStftLoss::new(&[(16, 4)], &device).unwrap(),
            ),
            0.0,
        )
        .unwrap()
        .with_latent_spread(policy);
        let mut t = VaeTrainerConfig::new()
            .with_learning_rate(1e-3)
            .init_with_parts(VaeTrainerInit {
                config: &config,
                params,
                synth,
                objective: obj,
                beta_schedule: VaeBetaSchedule::Constant,
                smoothness: None,
                diagnostics: VaeStepDiagnostics::none(),
                device: &device,
                steps_completed: 0,
            })
            .unwrap();
        let before_params = params_blob(&t);
        let stride = t.params().encoder().total_stride();
        let clip = WaveformBatch::mono(
            (0..4 * stride)
                .map(|i| (i as f32 * 0.3).sin() * 0.5)
                .collect(),
        )
        .unwrap();

        let err = t.train_step(&clip).unwrap_err();
        assert!(
            matches!(err, helena::Error::Validation(_)),
            "{case}: expected validation error, got {err:?}"
        );
        assert!(
            err.to_string().contains("squared gradient is non-finite"),
            "{case}: expected gradient guard failure (not forward loss failure), got {err}"
        );
        assert_eq!(t.steps_completed, 0, "{case}: step count must not advance");
        assert_eq!(
            params_blob(&t),
            before_params,
            "{case}: parameters must remain untouched"
        );
    }
}

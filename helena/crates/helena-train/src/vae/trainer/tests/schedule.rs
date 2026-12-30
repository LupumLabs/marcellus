use super::*;

use std::num::NonZeroU64;

#[test]
fn linear_beta_warmup_advances_after_successful_steps() {
    let schedule = VaeBetaSchedule::linear_warmup(NonZeroU64::new(4).unwrap());
    let mut t = trainer_with_schedule(0.2, 1e-3, schedule);
    let batch = WaveformBatch::mono(vec![0.1; 16]).unwrap();

    assert!((t.beta_for_next_step() - 0.05).abs() < f64::EPSILON);
    t.train_step(&batch).unwrap();
    assert!((t.beta_for_next_step() - 0.1).abs() < f64::EPSILON);
    t.train_step(&batch).unwrap();
    t.train_step(&batch).unwrap();
    assert!((t.beta_for_next_step() - 0.2).abs() < f64::EPSILON);
    t.train_step(&batch).unwrap();
    assert!((t.beta_for_next_step() - 0.2).abs() < f64::EPSILON);
}

#[test]
fn cosine_lr_schedule_decays_monotonically_and_clamps_at_floor() {
    let decay = VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 1e-4).unwrap();
    let base = 1e-3;
    decay.validate_for_base_lr(base).unwrap();

    let lr0 = decay.learning_rate_for_completed_steps(base, 0).unwrap();
    let lr1 = decay.learning_rate_for_completed_steps(base, 1).unwrap();
    let lr2 = decay.learning_rate_for_completed_steps(base, 2).unwrap();
    let lr3 = decay.learning_rate_for_completed_steps(base, 3).unwrap();
    let lr4 = decay.learning_rate_for_completed_steps(base, 4).unwrap();
    let lr9 = decay.learning_rate_for_completed_steps(base, 9).unwrap();

    assert_eq!(lr0.to_bits(), base.to_bits());
    assert!((lr2 - 5.5e-4).abs() < 1e-12);
    assert!((lr4 - 1e-4).abs() < 1e-12);
    assert!((lr9 - 1e-4).abs() < 1e-12);
    assert!(lr0 > lr1 && lr1 > lr2 && lr2 > lr3 && lr3 > lr4);

    // Step 0 must return base_lr bit-for-bit even on rounding-sensitive (base, min) pairs.
    let rounding_base = 0.00010469090557307938_f64;
    let rounding_min = 0.00000106_f64;
    let rounding_decay =
        VaeLrSchedule::cosine_decay(NonZeroU64::new(10).unwrap(), rounding_min).unwrap();
    assert_eq!(
        rounding_decay
            .learning_rate_for_completed_steps(rounding_base, 0)
            .unwrap()
            .to_bits(),
        rounding_base.to_bits()
    );

    // Direct evaluation with reversed bounds (floor > base_lr) must return Err, never panic.
    let reversed = VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 1e-2).unwrap();
    assert!(
        reversed
            .learning_rate_for_completed_steps(1e-3, 0)
            .unwrap_err()
            .to_string()
            .contains("must not exceed base learning_rate")
    );

    // Penultimate step on a long schedule must retain its positive f32-representable rate.
    let long_decay =
        VaeLrSchedule::cosine_decay(NonZeroU64::new(1_000_000_000).unwrap(), 0.0).unwrap();
    let penult = long_decay
        .learning_rate_for_completed_steps(1e-3, 999_999_999)
        .unwrap();
    assert!(
        penult > 2.0e-21 && penult < 3.0e-21 && (penult as f32) > 0.0,
        "penultimate rate on 1e9 schedule lost precision: {penult:e}"
    );
    assert_eq!(
        long_decay
            .learning_rate_for_completed_steps(1e-3, 1_000_000_000)
            .unwrap(),
        0.0
    );

    // Intermediate positive penultimate rate that underflows f32 must fail validation.
    let underflow_decay =
        VaeLrSchedule::cosine_decay(NonZeroU64::new(10_000).unwrap(), 0.0).unwrap();
    let underflow_err = underflow_decay.validate_for_base_lr(2e-38).unwrap_err();
    assert!(
        underflow_err.to_string().contains("underflows nonzero f32"),
        "expected penultimate f32 underflow error, got: {underflow_err}"
    );

    // Serialization round-trip and validation rejections.
    let json = serde_json::to_value(decay).unwrap();
    assert_eq!(
        json,
        serde_json::json!({ "type": "cosine_decay", "decay_steps": 4, "min_learning_rate": 1e-4 })
    );
    assert_eq!(
        serde_json::from_value::<VaeLrSchedule>(json).unwrap(),
        decay
    );

    assert!(VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), -1e-5).is_err());
    assert!(VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), f64::NAN).is_err());
    assert!(
        VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 1e-100).is_err(),
        "underflowing positive min_learning_rate must be rejected"
    );
    assert!(
        (VaeLrSchedule::CosineDecay {
            decay_steps: NonZeroU64::new(4).unwrap(),
            min_learning_rate: 1e-100,
        })
        .validate_for_base_lr(base)
        .is_err(),
        "direct CosineDecay construction with f32-underflowing floor must fail validation"
    );
    assert!(
        serde_json::from_str::<VaeLrSchedule>(
            r#"{"type":"cosine_decay","decay_steps":4,"min_learning_rate":1e-100}"#
        )
        .is_err(),
        "deserialized f32-underflowing positive floor must fail closed"
    );
    assert!(VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 0.0).is_ok());
    assert!(decay.validate_for_base_lr(5e-5).is_err());
    assert!(
        serde_json::from_str::<VaeLrSchedule>(
            r#"{"type":"cosine_decay","decay_steps":0,"min_learning_rate":0.0}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<VaeLrSchedule>(
            r#"{"type":"cosine_decay","decay_steps":4,"min_learning_rate":0.0,"extra":1}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<VaeLrSchedule>(
            r#"{"type":"constant","decay_steps":4,"min_learning_rate":0.0}"#
        )
        .is_err(),
        "constant lr_schedule must reject extra decay fields"
    );

    // Legacy VaeTrainerConfig payloads omitting lr_schedule/logvar_clamp must still deserialize,
    // while misspelled fields fail closed.
    let legacy: VaeTrainerConfig =
        serde_json::from_str(r#"{"learning_rate":0.001,"seed":7}"#).unwrap();
    assert_eq!(legacy.learning_rate, 0.001);
    assert_eq!(legacy.seed, 7);
    assert_eq!(legacy.lr_schedule, VaeLrSchedule::Constant);
    assert_eq!(legacy.logvar_clamp, None);
    let legacy_seq: VaeTrainerConfig = serde_json::from_str(r#"[0.001, 7]"#).unwrap();
    assert_eq!(legacy_seq, legacy);
    assert!(legacy.to_string().contains("\"learning_rate\""));
    let legacy_out = serde_json::to_value(&legacy).unwrap();
    assert!(legacy_out.get("lr_schedule").is_none());
    assert!(legacy_out.get("logvar_clamp").is_none());
    assert!(
        serde_json::from_str::<VaeTrainerConfig>(
            r#"{"learning_rate":0.001,"seed":7,"logvar_clamp":null}"#
        )
        .is_err(),
        "explicit null logvar_clamp on VaeTrainerConfig must fail closed"
    );
    assert!(
        serde_json::from_str::<VaeTrainerConfig>(r#"{"learning_rae":0.001,"seed":7}"#).is_err(),
        "misspelled learning_rate on VaeTrainerConfig must fail closed"
    );
    assert!(
        serde_json::from_str::<VaeTrainerConfig>(
            r#"{"learning_rate":0.001,"logvar_clmp":{"min":-2.0,"max":-1.0}}"#
        )
        .is_err(),
        "misspelled logvar_clamp on VaeTrainerConfig must fail closed"
    );
}

#[test]
fn logvar_clamp_validates_bounds_and_bounds_trainer_posterior_logvar() {
    let clamp = VaeLogvarClamp::new(-2.0, -1.0).unwrap();
    let json = serde_json::to_value(clamp).unwrap();
    assert_eq!(json, serde_json::json!({ "min": -2.0, "max": -1.0 }));
    assert_eq!(
        serde_json::from_value::<VaeLogvarClamp>(json).unwrap(),
        clamp
    );

    for (min, max) in [
        (-1.0, -1.0),
        (0.0, -1.0),
        (MIN_LOGVAR_CLAMP_BOUND - 1.0, 0.0),
        (-1.0, MAX_LOGVAR_CLAMP_BOUND + 1.0),
        (f32::NAN, 1.0),
        (-1.0, f32::INFINITY),
    ] {
        assert!(VaeLogvarClamp::new(min, max).is_err());
    }
    // Sub-ULP f64 difference must fail closed once rounded to f32.
    assert!(
        serde_json::from_str::<VaeLogvarClamp>(r#"{"min":-12.0,"max":-11.999999999}"#).is_err()
    );
    assert!(serde_json::from_str::<VaeLogvarClamp>(r#"{"min":-12.0,"max":null}"#).is_err());
    assert!(
        serde_json::from_str::<VaeLogvarClamp>(r#"{"min":-12.0,"max":4.0,"extra":1}"#).is_err()
    );

    // Trainer applies both cosine LR schedule (down to an exact 0.0 floor) and logvar clamp,
    // verifying actual parameter updates, weight freeze at lr == 0.0, and clamped KL evaluation.
    let cfg = tiny_config();
    let device = helena_model::cpu_device().autodiff();
    let obj = VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
        ),
        0.01,
    )
    .unwrap();
    let lr_schedule = VaeLrSchedule::cosine_decay(NonZeroU64::new(1).unwrap(), 0.0).unwrap();
    let diagnostics = VaeStepDiagnostics::none()
        .with_objective_components(true)
        .with_posterior_stats(true);
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-2)
        .with_lr_schedule(lr_schedule)
        .with_logvar_clamp(Some(clamp))
        .init(
            &cfg,
            obj,
            VaeBetaSchedule::Constant,
            None,
            diagnostics,
            &device,
        )
        .unwrap();
    let batch = WaveformBatch::mono(vec![0.1; 16]).unwrap();

    // Compute pre-step clamped vs unclamped analytic KL on the exact same input to prove
    // VaeObjective::forward_with_beta scores the clamped posterior (not only diagnostics).
    let input = burn::tensor::Tensor::<3>::from_data(
        burn::tensor::TensorData::new(batch.channel_major_samples(), [1, 1, 16]),
        &device,
    );
    let raw_posterior = t.params().encoder().forward(input).unwrap();
    let unclamped_kl: f32 = raw_posterior
        .kl_divergence()
        .unwrap()
        .sum()
        .into_scalar::<f32>();
    let clamped_posterior = helena_model::Posterior {
        mean: raw_posterior.mean,
        logvar: raw_posterior.logvar.clamp(clamp.min(), clamp.max()),
    };
    let expected_clamped_kl: f32 = clamped_posterior
        .kl_divergence()
        .unwrap()
        .sum()
        .into_scalar::<f32>();
    assert!(
        (unclamped_kl - expected_clamped_kl).abs() > 1e-2,
        "test fixture should exercise an active clamp: unclamped={unclamped_kl}, clamped={expected_clamped_kl}"
    );

    let snapshot_weights = |params: &helena_model::VaeParams| -> Vec<u8> {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("w.helw");
        helena_model::save_weights(params, &path).unwrap();
        std::fs::read(&path).unwrap()
    };

    let w_before = snapshot_weights(t.params());
    let m0 = t.train_step(&batch).unwrap();
    let w_after_step0 = snapshot_weights(t.params());
    assert!((m0.scalars()["vae.learning_rate"] - 1e-2).abs() < 1e-12);
    assert!(m0.scalars()["vae.logvar_min"] >= -2.0 - 1e-6);
    assert!(m0.scalars()["vae.logvar_max"] <= -1.0 + 1e-6);
    assert!(
        (m0.scalars()["vae.kl_loss"] - f64::from(expected_clamped_kl)).abs() < 1e-4,
        "recorded KL {} must equal clamped analytic KL {}",
        m0.scalars()["vae.kl_loss"],
        expected_clamped_kl
    );
    assert_ne!(
        w_before, w_after_step0,
        "step 0 at lr=1e-2 must update model parameters"
    );

    // Step 1 reaches decay_steps = 1 -> lr == 0.0 -> optimizer leaves weights bit-identical.
    let m1 = t.train_step(&batch).unwrap();
    let w_after_step1 = snapshot_weights(t.params());
    assert_eq!(m1.scalars()["vae.learning_rate"], 0.0);
    assert_eq!(
        w_after_step0, w_after_step1,
        "step at 0.0 learning-rate floor must leave parameters unchanged"
    );

    // Intermediate positive cosine rate must drive different parameter updates than constant base LR.
    let run_two_steps = |schedule: VaeLrSchedule| -> Vec<u8> {
        device.seed(19);
        let obj = VaeObjective::new(
            VaeReconstructionObjective::spectral_only(
                MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
            ),
            0.01,
        )
        .unwrap();
        let mut tr = VaeTrainerConfig::new()
            .with_learning_rate(1e-2)
            .with_lr_schedule(schedule)
            .with_seed(11)
            .init(
                &cfg,
                obj,
                VaeBetaSchedule::Constant,
                None,
                VaeStepDiagnostics::none(),
                &device,
            )
            .unwrap();
        tr.train_step(&batch).unwrap();
        tr.train_step(&batch).unwrap();
        snapshot_weights(tr.params())
    };
    let w_const = run_two_steps(VaeLrSchedule::Constant);
    let w_mid =
        run_two_steps(VaeLrSchedule::cosine_decay(NonZeroU64::new(2).unwrap(), 1e-4).unwrap());
    assert_ne!(
        w_const, w_mid,
        "intermediate positive cosine LR at step 1 must change Adam parameter updates vs constant base LR"
    );

    // Verify reparameterization consumes the clamped logvar (not raw logvar): with beta=0,
    // two identically initialized/seeded trainers differing only in clamp range must produce
    // different reconstruction losses, and each must match a direct forward pass using the
    // exact same seeded epsilon and clamped logvar.
    let recon_with_clamp = |clamp: VaeLogvarClamp| -> (f64, f64) {
        device.seed(42);
        let obj = VaeObjective::new(
            VaeReconstructionObjective::spectral_only(
                MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
            ),
            0.0,
        )
        .unwrap();
        let diag = VaeStepDiagnostics::none().with_objective_components(true);
        let mut tr = VaeTrainerConfig::new()
            .with_learning_rate(1e-3)
            .with_logvar_clamp(Some(clamp))
            .with_seed(99)
            .init(&cfg, obj, VaeBetaSchedule::Constant, None, diag, &device)
            .unwrap();
        // Compute reference reconstruction loss from the exact clamped posterior + same RNG draw.
        let mut rng = <rand::rngs::StdRng as rand::SeedableRng>::seed_from_u64(99);
        let x = burn::tensor::Tensor::<3>::from_data(
            burn::tensor::TensorData::new(batch.channel_major_samples(), [1, 1, 16]),
            &device,
        );
        let post = tr.params().encoder().forward(x.clone()).unwrap();
        let clamped_lv = post.logvar.clamp(clamp.min(), clamp.max());
        let dims = post.mean.dims();
        let eps_vals: Vec<f32> = (0..dims[0] * dims[1] * dims[2])
            .map(|_| rand::Rng::sample(&mut rng, rand_distr::StandardNormal))
            .collect();
        let eps = burn::tensor::Tensor::<3>::from_data(
            burn::tensor::TensorData::new(eps_vals, dims),
            &device,
        );
        let z_ref = post.mean + clamped_lv.mul_scalar(0.5).exp().mul(eps);
        let recon_ref = tr
            .params()
            .decoder()
            .forward(z_ref)
            .unwrap()
            .into_waveform(&cfg.synth.try_init(&device).unwrap())
            .unwrap();
        let mrstft = MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap();
        let expected_recon: f32 = mrstft
            .forward_channels(recon_ref, x)
            .unwrap()
            .into_scalar::<f32>();
        let step_metrics = tr.train_step(&batch).unwrap();
        (
            step_metrics.scalars()["vae.reconstruction_loss"],
            f64::from(expected_recon),
        )
    };
    let (low_got, low_want) = recon_with_clamp(VaeLogvarClamp::new(-20.0, -19.0).unwrap());
    let (high_got, high_want) = recon_with_clamp(VaeLogvarClamp::new(2.0, 3.0).unwrap());
    assert!(
        (low_got - low_want).abs() < 1e-4,
        "clamped low-variance reparameterization mismatch: got {low_got}, want {low_want}"
    );
    assert!(
        (high_got - high_want).abs() < 1e-4,
        "clamped high-variance reparameterization mismatch: got {high_got}, want {high_want}"
    );
    assert!(
        (low_got - high_got).abs() > 1e-3,
        "distinct logvar clamps must alter reparameterized reconstruction: low={low_got}, high={high_got}"
    );

    // Non-finite squared gradients with finite forward loss (beta=1e22 -> loss ~1e22 finite,
    // grad^2 ~1e44 overflows f32) must trip the gradient guard independently for BOTH
    // clamp-only and cosine-only policies, leaving parameters and steps_completed untouched.
    let assert_gradient_guard =
        |label: &str, lr_schedule: VaeLrSchedule, clamp_opt: Option<VaeLogvarClamp>| {
            device.seed(7);
            let beta_obj = VaeObjective::new(
                VaeReconstructionObjective::spectral_only(
                    MultiResolutionStftLoss::new(&[(8, 4)], &device).unwrap(),
                ),
                1e22,
            )
            .unwrap();
            let mut guarded_tr = VaeTrainerConfig::new()
                .with_learning_rate(1e-2)
                .with_lr_schedule(lr_schedule)
                .with_logvar_clamp(clamp_opt)
                .init(
                    &cfg,
                    beta_obj,
                    VaeBetaSchedule::Constant,
                    None,
                    VaeStepDiagnostics::none(),
                    &device,
                )
                .unwrap();
            let w_before = snapshot_weights(guarded_tr.params());
            let steps_before = guarded_tr.steps_completed;
            let grad_err = guarded_tr.train_step(&batch).unwrap_err();
            assert!(
                grad_err
                    .to_string()
                    .contains("VAE parameter gradient or squared gradient is non-finite"),
                "{label}: expected gradient-finiteness guard error, got: {grad_err}"
            );
            assert_eq!(
                w_before,
                snapshot_weights(guarded_tr.params()),
                "{label}: failed step must leave parameters untouched"
            );
            assert_eq!(
                steps_before, guarded_tr.steps_completed,
                "{label}: failed step must not advance steps_completed"
            );
        };
    assert_gradient_guard(
        "clamp-only",
        VaeLrSchedule::Constant,
        Some(VaeLogvarClamp::new(-2.0, 0.0).unwrap()),
    );
    assert_gradient_guard(
        "cosine-only",
        VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 1e-4).unwrap(),
        None,
    );
}

#[test]
fn runtime_rejects_invalid_lr_schedule_before_reading_missing_resume_dir() {
    let cfg = tiny_config();
    let batch = WaveformBatch::mono(vec![0.1; 16]).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let missing_resume = dir.path().join("does-not-exist");
    let recipe: helena::RecipeFingerprint =
        serde_json::from_value(serde_json::json!(format!("sha256:{}", "a".repeat(64)))).unwrap();
    let checkpoints =
        crate::CheckpointSchedule::new(dir.path().join("out"), NonZeroU64::new(1).unwrap(), recipe)
            .unwrap();
    let bad_schedule = VaeLrSchedule::cosine_decay(NonZeroU64::new(4).unwrap(), 1e-2).unwrap();
    let err = crate::train_vae(crate::VaeTrainSpec {
        config: &cfg,
        data: &[batch],
        trainer: VaeTrainerConfig::new()
            .with_learning_rate(1e-3)
            .with_lr_schedule(bad_schedule),
        beta: 0.01,
        beta_schedule: VaeBetaSchedule::Constant,
        latent_spread: None,
        free_bits: None,
        reconstruction: crate::VaeReconstructionSpec::spectral(&[(8, 4)]),
        smoothness: None,
        diagnostics: VaeStepDiagnostics::none(),
        max_steps: NonZeroU64::new(1).unwrap(),
        log_every: NonZeroU64::new(1).unwrap(),
        step_timing_warmup_steps: None,
        seed: 0,
        backend: crate::VaeTrainingBackend::Cpu,
        checkpoints,
        resume_from: Some(crate::VaeResumeSpec {
            checkpoint_dir: &missing_resume,
            recipe: &recipe,
        }),
        run_id: "invalid-lr-early".to_owned(),
    })
    .unwrap_err();
    assert!(
        err.to_string().contains("min_learning_rate"),
        "invalid lr_schedule must fail before touching missing resume dir, got: {err}"
    );
}

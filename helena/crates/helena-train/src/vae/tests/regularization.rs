use burn::tensor::Device;
use helena_model::{VaeFreeBits, VaeLatentSpread};

use super::*;

#[test]
fn latent_spread_penalizes_collapsed_posterior_mean() {
    let obj = objective(0.0).with_latent_spread(VaeLatentSpread::new(0.5, 2.0).unwrap());
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(8, 256, &device)),
            with_channel(wave(9, 256, &device)),
            &posterior(0.0, 0.0, [1, 3, 4]),
        )
        .unwrap();

    assert!(
        loss.latent_spread.into_scalar::<f32>() > 0.49,
        "collapsed posterior mean should carry a spread penalty"
    );
}

#[test]
fn latent_spread_accepts_sufficient_posterior_mean_variance() {
    let obj = objective(0.0).with_latent_spread(VaeLatentSpread::new(0.5, 2.0).unwrap());
    let device = helena_model::cpu_device();
    let loss = obj
        .forward(
            with_channel(wave(10, 256, &device)),
            with_channel(wave(11, 256, &device)),
            &posterior_from_mean(vec![-1.0, 1.0, -1.0, 1.0, -2.0, 2.0, -2.0, 2.0], [1, 2, 4]),
        )
        .unwrap();

    assert!(
        loss.latent_spread.into_scalar::<f32>() <= 1e-8,
        "posterior means above the floor should not be penalized"
    );
}

fn cov_obj(w: f32, device: &Device) -> VaeObjective {
    VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(32, 8)], device).unwrap(),
        ),
        0.0,
    )
    .unwrap()
    .with_latent_spread(
        VaeLatentSpread::new(0.5, 2.0)
            .unwrap()
            .with_covariance_weight(w)
            .unwrap(),
    )
}

fn score_spread(obj: &VaeObjective, x: &Tensor<3>, data: Vec<f32>, shape: [usize; 3]) -> f32 {
    obj.forward(x.clone(), x.clone(), &posterior_from_mean(data, shape))
        .unwrap()
        .latent_spread
        .into_scalar::<f32>()
}

#[test]
fn latent_spread_covariance_penalizes_collinear_and_accepts_orthogonal_axes() {
    let device = helena_model::cpu_device();
    let obj = cov_obj(1.5, &device);
    let x = with_channel(wave(12, 256, &device));

    // Collinear axes above min_std: dim 0 == dim 1 = [-1, 1, -1, 1], N = 4, C_01 = 4/3.
    let expected = (1.5 * 16.0 / 9.0) as f32;
    let collinear_loss = score_spread(
        &obj,
        &x,
        vec![-1.0, 1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0],
        [1, 2, 4],
    );
    assert!(
        (collinear_loss - expected).abs() < 1e-4,
        "expected {expected}, got {collinear_loss}"
    );

    // Orthogonal axes above min_std: dim 0 = [-1, 1, -1, 1], dim 1 = [-1, -1, 1, 1].
    let orthogonal_data = vec![-1.0, 1.0, -1.0, 1.0, -1.0, -1.0, 1.0, 1.0];
    assert!(score_spread(&obj, &x, orthogonal_data.clone(), [1, 2, 4]) <= 1e-6);

    // Asymmetric multi-batch [2, 2, 2]: omitting batch/latent swap yields C_01 = 2/3 not 4/3.
    let batched_loss = score_spread(
        &obj,
        &x,
        vec![-1.0, 1.0, 0.0, 2.0, -1.0, 1.0, -2.0, 0.0],
        [2, 2, 2],
    );
    assert!(
        (batched_loss - expected).abs() < 1e-4,
        "batched {batched_loss} != {expected}"
    );

    // Large finite orthogonal axes (disjoint 1e10 and overlapping 2^43 with denom = 3).
    let k = (1u64 << 43) as f32;
    for data in [
        vec![1.0e10, -1.0e10, 0.0, 0.0, 0.0, 0.0, 1.0, -1.0],
        vec![
            -10.0 * k,
            -4.0 * k,
            6.0 * k,
            8.0 * k,
            -5.0 * k,
            8.0 * k,
            -3.0 * k,
            0.0,
        ],
    ] {
        let loss = score_spread(&obj, &x, data, [1, 2, 4]);
        assert!(loss.is_finite() && loss <= 1e-6, "got {loss}");
    }

    // Large finite collinear axes whose raw C^2 overflows f32 but weighted loss (4.44e37) fits.
    let large_collinear = score_spread(
        &cov_obj(0.01, &device),
        &x,
        vec![1.0e10, -1.0e10, 0.0, 0.0, 1.0e10, -1.0e10, 0.0, 0.0],
        [1, 2, 4],
    );
    let expected_large = (0.01 * (2.0e20_f64 / 3.0).powi(2)) as f32;
    assert!(
        large_collinear.is_finite()
            && ((large_collinear - expected_large) / expected_large).abs() < 1e-4,
        "expected {expected_large:e}, got {large_collinear:e}"
    );

    // Non-zero global means (+10, -7) center out to zero off-diagonal penalty.
    assert!(
        score_spread(
            &obj,
            &x,
            vec![9.0, 11.0, 9.0, 11.0, -8.0, -8.0, -6.0, -6.0],
            [1, 2, 4],
        ) <= 1e-6
    );

    // Pre-scaled dot product with N = 8, denom = 7, p = 4, and min weight 1e-6.
    let min_loss = score_spread(
        &cov_obj(1.0e-6, &device),
        &x,
        vec![
            1.0e10, -1.0e10, 1.0e10, -1.0e10, 1.0e10, -1.0e10, 1.0e10, -1.0e10, 1.0e10, -1.0e10,
            1.0e10, -1.0e10, 1.0e10, -1.0e10, 1.0e10, -1.0e10,
        ],
        [2, 2, 4],
    );
    let expected_min = (1.0e-6 * (8.0 * 1.0e20_f64 / 7.0).powi(2)) as f32;
    assert!(
        min_loss.is_finite() && ((min_loss - expected_min) / expected_min).abs() < 1e-4,
        "expected {expected_min:e}, got {min_loss:e}"
    );

    // Finite forward loss (~1.44e36) with >f32::MAX analytical gradient + max weight orthogonality.
    let max_obj = cov_obj(1.0e6, &device);
    let ovf_fwd = score_spread(
        &max_obj,
        &x,
        vec![
            1.0e18, -1.0e18, 1.0e18, -1.0e18, 1.0e18, -1.0e18, 1.0e-3, -1.0e-3, 1.0e-3, -1.0e-3,
            1.0e-3, -1.0e-3,
        ],
        [1, 2, 6],
    );
    assert!(ovf_fwd.is_finite() && ((ovf_fwd - 1.44e36) / 1.44e36).abs() < 1e-3);
    let max_ortho = score_spread(&max_obj, &x, orthogonal_data, [1, 2, 4]);
    assert!(max_ortho.is_finite() && max_ortho <= 1e-6);

    // 3D mixed variance deficit on dim 2 + collinear dims 0/1 (C_01 = 4/3, D = 3).
    let mixed_3d = score_spread(
        &obj,
        &x,
        vec![
            -1.0, 1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0,
        ],
        [1, 3, 4],
    );
    let expected_3d = (2.0 * 0.25 / 3.0 + 1.5 * 2.0 * (16.0 / 9.0) / 3.0) as f32;
    assert!((mixed_3d - expected_3d).abs() < 1e-4);

    // Single latent dim has no off-diagonal entries.
    assert!(score_spread(&obj, &x, vec![-1.0, 1.0, -1.0, 1.0], [1, 1, 4]) <= 1e-6);

    // Oversized width, oversized workload, and single-observation posteriors fail closed.
    for shape in [[1, 65_536, 2], [1, 512, 256]] {
        let oversized = Posterior {
            mean: Tensor::<3>::zeros(shape, &device),
            logvar: Tensor::<3>::zeros(shape, &device),
        };
        let Err(err) = obj.forward(x.clone(), x.clone(), &oversized) else {
            panic!("expected workspace budget validation error for {shape:?}");
        };
        assert!(
            matches!(err, helena::Error::Validation(_))
                && err.to_string().contains("workspace budget"),
            "expected workspace budget validation error for {shape:?}, got {err:?}"
        );
    }
    for shape in [[1, 2, 1], [1, 1, 1]] {
        let single_obs = Posterior {
            mean: Tensor::<3>::zeros(shape, &device),
            logvar: Tensor::<3>::zeros(shape, &device),
        };
        let Err(err) = obj.forward(x.clone(), x.clone(), &single_obs) else {
            panic!("expected single-observation validation error for {shape:?}");
        };
        assert!(
            matches!(err, helena::Error::Validation(_))
                && err.to_string().contains("at least 2 latent observations"),
            "expected single-observation validation error for {shape:?}, got {err:?}"
        );
    }
}

#[test]
fn latent_spread_covariance_supplies_nonzero_autodiff_gradients() {
    let device = helena_model::cpu_device().autodiff();
    let x = with_channel(wave(13, 256, &device));
    let score_and_grad = |w: f32, data: Vec<f32>, shape: [usize; 3]| -> (f32, Vec<f32>) {
        let obj = cov_obj(w, &device);
        let mean = Tensor::<3>::from_data(TensorData::new(data, shape), &device).require_grad();
        let post = Posterior {
            mean: mean.clone(),
            logvar: Tensor::<3>::zeros(shape, &device),
        };
        let loss = obj.forward(x.clone(), x.clone(), &post).unwrap();
        let val = loss.latent_spread.clone().into_scalar::<f32>();
        let grads = loss.total.backward();
        let g = mean
            .grad(&grads)
            .expect("covariance penalty must backprop to posterior mean")
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        (val, g)
    };

    // Identical axes alternating ±0.75 across 6 observations (denom = 5, C_01 = 0.675).
    let (_, values) = score_and_grad(
        1.0e6,
        vec![
            -0.75, 0.75, -0.75, 0.75, -0.75, 0.75, -0.75, 0.75, -0.75, 0.75, -0.75, 0.75,
        ],
        [1, 2, 6],
    );
    let expected_mag = (2.0 * 1.0e6 * 0.675 * 0.75 / 5.0) as f32;
    assert!(values.iter().all(|v| v.is_finite()));
    for (idx, &v) in values.iter().enumerate() {
        let expected = if idx % 2 == 0 {
            -expected_mag
        } else {
            expected_mag
        };
        assert!(((v - expected) / expected).abs() < 1e-4, "g[{idx}]={v}");
    }

    // Asymmetric alternating axes ±1e18 / ±5e-4 (denom = 5): L = 3.6e35, |g1| = 2.4e38.
    let (asym_val, asym_g) = score_and_grad(
        1.0e6,
        vec![
            1.0e18, -1.0e18, 1.0e18, -1.0e18, 1.0e18, -1.0e18, 5.0e-4, -5.0e-4, 5.0e-4, -5.0e-4,
            5.0e-4, -5.0e-4,
        ],
        [1, 2, 6],
    );
    assert!(asym_val.is_finite() && asym_g.iter().all(|v| v.is_finite()));
    for (t, &g0) in asym_g[..6].iter().enumerate() {
        let exp0 = if t % 2 == 0 { 1.2e17f32 } else { -1.2e17f32 };
        assert!(((g0 - exp0) / exp0).abs() < 1e-3, "g0[{t}]={g0:e}");
    }
    for (t, &g1) in asym_g[6..].iter().enumerate() {
        let exp1 = if t % 2 == 0 { 2.4e38f32 } else { -2.4e38f32 };
        assert!(((g1 - exp1) / exp1).abs() < 1e-3, "g1[{t}]={g1:e}");
    }

    // Grouped-sign multi-batch [2, 2, 4] ([+++-, +---], 1e18 and 7e-4, denom = 7):
    // L = 6.4e35, |g1| = 16e38/7 ~= 2.2857e38; avoids centering partial-sum overflow.
    let signs_b0 = [1.0f32, 1.0, 1.0, -1.0];
    let signs_b1 = [1.0f32, -1.0, -1.0, -1.0];
    let mut grouped = Vec::with_capacity(16);
    for signs in [signs_b0, signs_b1] {
        grouped.extend(signs.iter().map(|&s| s * 1.0e18));
        grouped.extend(signs.iter().map(|&s| s * 7.0e-4));
    }
    let (grp_val, grp_g) = score_and_grad(1.0e6, grouped, [2, 2, 4]);
    assert!(grp_val.is_finite() && ((grp_val - 6.4e35) / 6.4e35).abs() < 1e-3);
    assert!(grp_g.iter().all(|v| v.is_finite()), "got {grp_g:?}");
    let exp_g0 = (2.0 * 1.0e6 * 8.0e14 * 7.0e-4 / 7.0) as f32;
    let exp_g1 = (2.0 * 1.0e6 * 8.0e14 * 1.0e18 / 7.0) as f32;
    for (batch_idx, signs) in [signs_b0, signs_b1].iter().enumerate() {
        let base = batch_idx * 8;
        for (t, &s) in signs.iter().enumerate() {
            assert!(((grp_g[base + t] - s * exp_g0) / exp_g0).abs() < 1e-3);
            assert!(((grp_g[base + 4 + t] - s * exp_g1) / exp_g1).abs() < 1e-3);
        }
    }

    // Finite forward loss (~1.44e36) whose restored gradient (~4.8e38) exceeds f32::MAX.
    let (ovf_val, ovf_g) = score_and_grad(
        1.0e6,
        vec![
            1.0e18, -1.0e18, 1.0e18, -1.0e18, 1.0e18, -1.0e18, 1.0e-3, -1.0e-3, 1.0e-3, -1.0e-3,
            1.0e-3, -1.0e-3,
        ],
        [1, 2, 6],
    );
    assert!(ovf_val.is_finite() && ((ovf_val - 1.44e36) / 1.44e36).abs() < 1e-3);
    assert!(ovf_g[6..].iter().all(|v| !v.is_finite()));

    // Min accepted weight (1e-6) on 17 observations (denom = 16): exact gradient ±1.25e11.
    let mut row = Vec::with_capacity(34);
    for _ in 0..2 {
        for _ in 0..8 {
            row.push(1.0e6f32);
            row.push(-1.0e6f32);
        }
        row.push(0.0);
    }
    let (_, min_g) = score_and_grad(1.0e-6, row, [1, 2, 17]);
    assert!(min_g.iter().all(|v| v.is_finite()));
    assert!(((min_g[0] - 1.25e11) / 1.25e11).abs() < 1e-3);

    // Large translated orthogonal rows (2^23 + [0,0,1,1] and [0,1,0,1]): second-pass centering
    // removes the f32 mean rounding residual so both loss and gradient stay zero.
    let base = 8_388_608.0f32;
    let (trans_val, trans_g) = score_and_grad(
        1.5,
        vec![
            base,
            base,
            base + 1.0,
            base + 1.0,
            base,
            base + 1.0,
            base,
            base + 1.0,
        ],
        [1, 2, 4],
    );
    assert!(
        trans_val.is_finite() && trans_val <= 1e-6,
        "got {trans_val}"
    );
    assert!(
        trans_g.iter().all(|v| v.is_finite() && v.abs() <= 1e-6),
        "got {trans_g:?}"
    );

    // Poorly conditioned offset where f32 centering erases the difference between 0 and 1:
    // rows [0, 1, 2^27] and [-1, 1, 0] have exact C_01 = 0.5, L = 0.25 at w = 1.0, and
    // analytical gradients [-0.5, 0.5, 0.0] and [-22_369_621.5, -22_369_621.0, 44_739_242.5].
    let (cond_val, cond_g) = score_and_grad(
        1.0,
        vec![0.0, 1.0, 134_217_728.0, -1.0, 1.0, 0.0],
        [1, 2, 3],
    );
    assert!(
        (cond_val - 0.25).abs() < 1e-5,
        "poorly conditioned covariance loss expected 0.25, got {cond_val}"
    );
    assert!((cond_g[0] + 0.5).abs() < 1e-4 && (cond_g[1] - 0.5).abs() < 1e-4);
    assert!(cond_g[2].abs() < 1e-4);
    assert!(
        ((cond_g[5] - 44_739_242.5) / 44_739_242.5).abs() < 1e-4,
        "got cond_g={cond_g:?}"
    );

    // Non-dyadic mean on huge orthogonal rows ([0, k, 3k] and [2k, -3k, k] with k = 2^40):
    // integer-scaled double-double centering keeps both loss and gradient exact zero.
    let k40 = (1u64 << 40) as f32;
    let (orth40_val, orth40_g) = score_and_grad(
        1.0,
        vec![0.0, k40, 3.0 * k40, 2.0 * k40, -3.0 * k40, k40],
        [1, 2, 3],
    );
    assert!(
        orth40_val.is_finite() && orth40_val <= 1e-6,
        "huge non-dyadic orthogonal rows must yield zero penalty, got {orth40_val:e}"
    );
    assert!(
        orth40_g.iter().all(|v| v.is_finite() && v.abs() <= 1e-6),
        "huge non-dyadic orthogonal rows must yield zero gradient, got {orth40_g:?}"
    );

    // Representable normal small gradient (2^-118) with inactive marginal deficit:
    // rows [1, -1] and [2^-60, -2^-60], w = 1.0 -> exact first-axis gradient ±2^-118.
    let tiny_obj = VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(32, 8)], &device).unwrap(),
        ),
        0.0,
    )
    .unwrap()
    .with_latent_spread(
        VaeLatentSpread::new(1.0e-20, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    let s60 = 2.0_f32.powi(-60);
    let tiny_mean = Tensor::<3>::from_data(
        TensorData::new(vec![1.0f32, -1.0, s60, -s60], [1, 2, 2]),
        &device,
    )
    .require_grad();
    let tiny_post = Posterior {
        mean: tiny_mean.clone(),
        logvar: Tensor::<3>::zeros([1, 2, 2], &device),
    };
    let tiny_grads = tiny_obj
        .forward(x.clone(), x.clone(), &tiny_post)
        .unwrap()
        .total
        .backward();
    let tiny_g = tiny_mean
        .grad(&tiny_grads)
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    let exp_tiny = 2.0_f32.powi(-118);
    assert!(
        ((tiny_g[0] - exp_tiny) / exp_tiny).abs() < 1e-4
            && ((tiny_g[1] + exp_tiny) / exp_tiny).abs() < 1e-4,
        "small representable gradient expected ±{exp_tiny:e}, got {:?}",
        &tiny_g[..2]
    );

    // Extreme cancellation (K = 2^58): rows [K, 1, 0] and [K, -3, 2K] have exact C_01 = -1,
    // L = 1.0 at w = 1.0; exact Shewchuk expansion retains the residual through subtraction.
    let k58 = (1u64 << 58) as f32;
    let (cancel_val, cancel_g) =
        score_and_grad(1.0, vec![k58, 1.0, 0.0, k58, -3.0, 2.0 * k58], [1, 2, 3]);
    assert!(
        (cancel_val - 1.0).abs() < 1e-4,
        "extreme cancellation loss expected 1.0, got {cancel_val}"
    );
    assert!(
        cancel_g.iter().all(|v| v.is_finite()) && cancel_g[5].abs() > 1.0e15,
        "extreme cancellation must retain non-zero gradient, got {cancel_g:?}"
    );

    // Mixed-magnitude gradient without post-hoc mean cancellation: rows [-1, 1, -1, -1]
    // and [K, 1, -K, -1] (K = 2^58, w = 1.0) have C_01 = 2/3 and exact small gradients
    // +4/9 and -4/9 on row 0 entries 1 and 3.
    let (_, mixed_g) = score_and_grad(
        1.0,
        vec![-1.0, 1.0, -1.0, -1.0, k58, 1.0, -k58, -1.0],
        [1, 2, 4],
    );
    let four_ninths = 4.0_f32 / 9.0;
    assert!(
        (mixed_g[1] - four_ninths).abs() < 1e-4 && (mixed_g[3] + four_ninths).abs() < 1e-4,
        "mixed-magnitude small gradients expected ±4/9, got {:?}",
        &mixed_g[..4]
    );

    // Non-f32 posterior precision (e.g. f64) fails closed with a validation error when
    // covariance regularization is enabled so every f32 product stays overflow-free in f64.
    use burn::tensor::DType;
    let dev64 = helena_model::cpu_device().autodiff();
    let policy64 = VaeLatentSpread::new(0.25, 1.0)
        .unwrap()
        .with_covariance_weight(1.0)
        .unwrap();
    let mean64 = Tensor::<3>::from_data(
        TensorData::new(vec![1.0_f64, -1.0, 1.0, -1.0], [1, 2, 2]),
        (&dev64, DType::F64),
    );
    let Err(err64) = super::objective::latent_spread_penalty(&mean64, policy64) else {
        panic!("expected f64 posterior to be rejected when covariance is enabled");
    };
    assert!(
        matches!(err64, helena::Error::Validation(_))
            && err64.to_string().contains("f32 posterior precision"),
        "unexpected error for f64 posterior: {err64:?}"
    );

    // Three-axis equal-covariance cancellation (K = 2^58, w = 1.0, D = 3, N = 6): both C_01
    // and C_02 are 1/5, and row 0's first gradient preserves the exact residual -4/225.
    let (_, tri_g) = score_and_grad(
        1.0,
        vec![
            0.0, 0.0, 0.0, 0.0, 1.0, -1.0, k58, -k58, 0.0, 0.0, 1.0, 0.0, -k58, -k58, k58, k58,
            1.0, 0.0,
        ],
        [1, 3, 6],
    );
    let exp_tri = -4.0_f32 / 225.0;
    assert!(
        ((tri_g[0] - exp_tri) / exp_tri).abs() < 1e-4,
        "three-axis cancellation gradient[0] expected {exp_tri}, got {}",
        tri_g[0]
    );

    // Three-axis unequal-covariance cancellation (K = 2^58, w = 1.0, D = 3, N = 8):
    // C_01 = 2/7 and C_02 = 10/7; 5K*(2/7) - K*(10/7) cancels exactly to 0 without
    // rounding C_01/C_02 before combining across axes.
    let uneq_obj = VaeObjective::new(
        VaeReconstructionObjective::spectral_only(
            MultiResolutionStftLoss::new(&[(32, 8)], &device).unwrap(),
        ),
        0.0,
    )
    .unwrap()
    .with_latent_spread(
        VaeLatentSpread::new(0.25, 1.0)
            .unwrap()
            .with_covariance_weight(1.0)
            .unwrap(),
    );
    let uneq_mean = Tensor::<3>::from_data(
        TensorData::new(
            vec![
                0.0,
                0.0,
                0.0,
                0.0,
                1.0,
                -1.0,
                0.0,
                0.0,
                5.0 * k58,
                -5.0 * k58,
                0.0,
                0.0,
                1.0,
                -1.0,
                0.0,
                0.0,
                -k58,
                -k58,
                k58,
                k58,
                5.0,
                -5.0,
                0.0,
                0.0,
            ],
            [1, 3, 8],
        ),
        &device,
    )
    .require_grad();
    let uneq_post = Posterior {
        mean: uneq_mean.clone(),
        logvar: Tensor::<3>::zeros([1, 3, 8], &device),
    };
    let uneq_grads = uneq_obj
        .forward(x.clone(), x.clone(), &uneq_post)
        .unwrap()
        .total
        .backward();
    let uneq_g = uneq_mean
        .grad(&uneq_grads)
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert!(
        uneq_g[0].is_finite() && uneq_g[0].abs() <= 1e-6,
        "unequal-covariance cross-axis cancellation expected 0, got {}",
        uneq_g[0]
    );

    // Directed autodiff workload boundary: 512x128 (2 * 512 * 511 * 128 = 66.98M > 16.78M)
    // fails closed before readback on autodiff scoring.
    let over_ad = Posterior {
        mean: Tensor::<3>::zeros([1, 512, 128], &device),
        logvar: Tensor::<3>::zeros([1, 512, 128], &device),
    };
    let Err(err_ad) = uneq_obj.forward(x.clone(), x, &over_ad) else {
        panic!("expected 512x128 autodiff workload to exceed directed iteration budget");
    };
    assert!(
        matches!(err_ad, helena::Error::Validation(_))
            && err_ad.to_string().contains("workspace budget"),
        "unexpected error for 512x128 autodiff workload: {err_ad:?}"
    );
}

#[test]
fn free_bits_floors_collapsed_kl() {
    let obj = objective(0.0).with_free_bits(VaeFreeBits::new(0.1).unwrap());
    let device = helena_model::cpu_device();
    let x = with_channel(wave(6, 256, &device));
    let loss = obj
        .forward(x.clone(), x, &posterior(0.0, 0.0, [1, 8, 1]))
        .unwrap();
    let kl = loss.kl.into_scalar::<f32>();
    assert!(
        (kl - 0.8).abs() < 1e-4,
        "free bits floor eight collapsed dims to 0.1 nats each, got {kl}"
    );
}

#[test]
fn free_bits_leaves_informative_kl_untouched() {
    let device = helena_model::cpu_device();
    let x = with_channel(wave(7, 256, &device));
    let post = posterior(1.0, 0.0, [1, 8, 1]);
    let plain = objective(0.0)
        .forward(x.clone(), x.clone(), &post)
        .unwrap()
        .kl
        .into_scalar::<f32>();
    let floored = objective(0.0)
        .with_free_bits(VaeFreeBits::new(0.1).unwrap())
        .forward(x.clone(), x, &post)
        .unwrap()
        .kl
        .into_scalar::<f32>();
    assert!(
        (plain - 4.0).abs() < 1e-4,
        "plain KL is 0.5 nats/dim × 8, got {plain}"
    );
    assert!(
        (floored - plain).abs() < 1e-6,
        "a below-floor free-bits allowance leaves KL untouched, got {floored} vs {plain}"
    );
}

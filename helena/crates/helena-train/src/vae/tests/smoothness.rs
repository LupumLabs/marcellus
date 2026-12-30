use super::*;

fn interp(weight: f64, perturbation: f64) -> InterpolationConsistency {
    InterpolationConsistency::new(
        MultiResolutionStftLoss::new(&[(16, 4)], &helena_model::cpu_device()).unwrap(),
        weight,
        perturbation,
    )
    .unwrap()
}

#[test]
fn interpolation_rejects_mixed_points_before_concatenation() {
    let x = with_channel(wave(1, 32, &helena_model::cpu_device()));
    let loss = interp(1.0, 0.5);
    let bad = x.clone().autodiff();
    assert!(loss.forward(x.clone(), bad.clone(), x.clone()).is_err());
    assert!(loss.forward(x.clone(), x, bad).is_err());
}

#[test]
fn interpolation_consistency_vanishes_for_a_constant_path() {
    let x = with_channel(wave(1, 256, &helena_model::cpu_device()));
    let penalty = interp(1.0, 0.5)
        .forward(x.clone(), x.clone(), x)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        penalty.abs() < 1e-6,
        "constant path is smooth, got {penalty}"
    );
}

#[test]
fn interpolation_consistency_penalizes_a_kinked_midpoint() {
    let x = with_channel(wave(2, 256, &helena_model::cpu_device()));
    let y = with_channel(wave(3, 256, &helena_model::cpu_device()));
    let p1 = interp(1.0, 0.5)
        .forward(x.clone(), y.clone(), x.clone())
        .unwrap()
        .into_scalar::<f32>();
    assert!(p1 > 0.0, "a kinked midpoint must be penalized, got {p1}");
    let p2 = interp(2.0, 0.5)
        .forward(x.clone(), y, x)
        .unwrap()
        .into_scalar::<f32>();
    assert!(
        (p2 - 2.0 * p1).abs() < 1e-4,
        "penalty is linear in the weight: {p2} vs 2·{p1}"
    );
}

#[test]
fn interpolation_consistency_gradient_reaches_all_three_decodes() {
    let device = helena_model::cpu_device().autodiff();
    let ic = InterpolationConsistency::new(
        MultiResolutionStftLoss::new(&[(16, 4)], &device).unwrap(),
        1.0,
        0.5,
    )
    .unwrap();
    let y0 = with_channel(wave(4, 256, &device)).require_grad();
    let y_mid = with_channel(wave(5, 256, &device)).require_grad();
    let y1 = with_channel(wave(6, 256, &device)).require_grad();
    let grads = ic
        .forward(y0.clone(), y_mid.clone(), y1.clone())
        .unwrap()
        .backward();
    let reaches = |t: &Tensor<3>| {
        t.grad(&grads)
            .expect("gradient exists")
            .into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| *v != 0.0)
    };
    assert!(reaches(&y0), "gradient must reach the anchor decode y0");
    assert!(reaches(&y_mid), "gradient must reach the midpoint decode");
    assert!(reaches(&y1), "gradient must reach the endpoint decode y1");
}

#[test]
fn batched_interpolation_matches_separate_value_and_gradients() {
    let evaluate = |batched: bool| {
        let device = helena_model::cpu_device().autodiff();
        let ic = InterpolationConsistency::new(
            MultiResolutionStftLoss::new(&[(16, 4), (32, 8)], &device).unwrap(),
            0.7,
            0.5,
        )
        .unwrap();
        let y0 = with_channel(wave(7, 256, &device)).require_grad();
        let y_mid = with_channel(wave(8, 256, &device)).require_grad();
        let y1 = with_channel(wave(9, 256, &device)).require_grad();
        let loss = if batched {
            ic.forward(y0.clone(), y_mid.clone(), y1.clone()).unwrap()
        } else {
            ic.forward_separate_reference(y0.clone(), y_mid.clone(), y1.clone())
                .unwrap()
        };
        let value = loss.clone().into_scalar::<f32>();
        let grads = loss.backward();
        let gradient = |tensor: &Tensor<3>| {
            tensor
                .grad(&grads)
                .expect("gradient exists")
                .into_data()
                .try_to_vec::<f32>()
                .unwrap()
        };
        (value, [gradient(&y0), gradient(&y_mid), gradient(&y1)])
    };

    let (batched_value, batched_gradients) = evaluate(true);
    let (separate_value, separate_gradients) = evaluate(false);
    assert!((batched_value - separate_value).abs() <= 1e-6);
    for (batched, separate) in batched_gradients.into_iter().zip(separate_gradients) {
        let max_abs = batched
            .into_iter()
            .zip(separate)
            .map(|(left, right)| (left - right).abs())
            .fold(0.0_f32, f32::max);
        assert!(max_abs <= 1e-6, "gradient max-abs difference {max_abs}");
    }
}

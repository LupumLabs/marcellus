use super::*;
use burn::tensor::TensorData;
use proptest::prelude::*;

use crate::vae::Posterior;

#[test]
fn posterior_rejects_incompatible_parts_before_sampling_or_kl() {
    let device = crate::cpu_device().autodiff();
    let mean = Tensor::<3>::zeros([1, 2, 3], &device);
    for logvar in [
        Tensor::<3>::zeros([1, 2, 3], &crate::cpu_device()),
        Tensor::<3>::zeros([1, 2, 3], &device.clone().gradient_checkpointing()),
        mean.clone().cast(burn::tensor::DType::F64),
    ] {
        let invalid = Posterior {
            mean: mean.clone(),
            logvar,
        };
        assert!(matches!(
            invalid.sample(),
            Err(helena::Error::Validation(_))
        ));
        assert!(matches!(
            invalid.kl_divergence(),
            Err(helena::Error::Validation(_))
        ));
    }
    let mismatched = Posterior {
        mean: Tensor::<3>::zeros([1, 2, 0], &device),
        logvar: mean,
    };
    for result in [
        mismatched.sample().map(drop),
        mismatched.kl_divergence().map(drop),
    ] {
        assert!(
            matches!(result, Err(helena::Error::Shape { expected, actual })
            if expected == [1, 2, 0] && actual == [1, 2, 3])
        );
    }
}

fn empty_posteriors() -> [Posterior; 3] {
    let device = crate::cpu_device();
    [[1, 2, 0], [0, 2, 3], [1, 0, 3]].map(|dims| {
        let mean = Tensor::<3>::zeros(dims, &device);
        Posterior {
            logvar: mean.clone(),
            mean,
        }
    })
}

#[test]
fn sampling_rejects_empty_posterior_axes() {
    for p in empty_posteriors() {
        assert!(
            matches!(p.sample(), Err(helena::Error::Validation(msg)) if msg.contains("nonempty"))
        );
    }
}

#[test]
fn kl_rejects_empty_posterior_axes() {
    for p in empty_posteriors() {
        assert!(
            matches!(p.kl_divergence(), Err(helena::Error::Validation(msg)) if msg.contains("nonempty"))
        );
    }
}

#[test]
fn reparameterization_gradients_reach_mean_and_logvar() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);

    let mean = Tensor::<3>::from_data(
        TensorData::new(vec![0.5f32, -0.5, 1.0, 0.0, 2.0, -1.0], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let logvar = Tensor::<3>::from_data(
        TensorData::new(vec![0.1f32, -0.2, 0.0, 0.3, -0.1, 0.2], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let posterior = Posterior {
        mean: mean.clone(),
        logvar: logvar.clone(),
    };

    let z = posterior.sample().unwrap();
    let loss = z.clone().mul(z).sum();
    let grads = loss.backward();

    let gm = mean.grad(&grads).expect("mean gradient exists");
    let gl = logvar.grad(&grads).expect("logvar gradient exists");
    assert!(
        gm.into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| v.abs() > 0.0),
        "gradient must reach the posterior mean"
    );
    assert!(
        gl.into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| v.abs() > 0.0),
        "gradient must reach the posterior log-variance"
    );
}

#[test]
fn kl_vanishes_for_standard_normal_posterior() {
    let device = crate::cpu_device();
    let zeros = Tensor::<3>::zeros([2, 3, 4], &device);
    let kl = Posterior {
        mean: zeros.clone(),
        logvar: zeros,
    }
    .kl_divergence()
    .unwrap();
    assert_eq!(kl.dims(), [3]);
    let values = kl.into_data().try_to_vec::<f32>().unwrap();
    assert!(
        values.iter().all(|v| v.abs() < 1e-6),
        "standard-normal KL must vanish, got {values:?}"
    );
}

#[test]
fn kl_matches_closed_form_per_dimension() {
    let device = crate::cpu_device();
    let mean = Tensor::<3>::from_data(TensorData::new(vec![1.0f32, 2.0], [1, 2, 1]), &device);
    let logvar = Tensor::<3>::from_data(TensorData::new(vec![0.0f32, 2.0], [1, 2, 1]), &device);
    let got = Posterior { mean, logvar }
        .kl_divergence()
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();

    let closed = |mu: f64, lv: f64| 0.5 * (mu * mu + lv.exp() - 1.0 - lv);
    assert!(
        (got[0] as f64 - closed(1.0, 0.0)).abs() < 1e-5,
        "dim0 {}",
        got[0]
    );
    assert!(
        (got[1] as f64 - closed(2.0, 2.0)).abs() < 1e-5,
        "dim1 {}",
        got[1]
    );
}

#[test]
fn kl_averages_over_batch_and_frames() {
    let device = crate::cpu_device();
    let means = vec![0.0f32, 1.0, 2.0, 3.0];
    let logvars = vec![0.0f32, 0.5, -0.5, 1.0];
    let kl = Posterior {
        mean: Tensor::<3>::from_data(TensorData::new(means.clone(), [2, 1, 2]), &device),
        logvar: Tensor::<3>::from_data(TensorData::new(logvars.clone(), [2, 1, 2]), &device),
    }
    .kl_divergence()
    .unwrap();
    assert_eq!(kl.dims(), [1]);

    let closed = |mu: f64, lv: f64| 0.5 * (mu * mu + lv.exp() - 1.0 - lv);
    let expected: f64 = means
        .iter()
        .zip(&logvars)
        .map(|(&m, &l)| closed(m as f64, l as f64))
        .sum::<f64>()
        / 4.0;
    let got = kl.into_data().try_to_vec::<f32>().unwrap()[0] as f64;
    assert!((got - expected).abs() < 1e-5, "got {got}, want {expected}");
}

#[test]
fn kl_gradients_reach_mean_and_logvar() {
    let device = crate::cpu_device().autodiff();
    let mean = Tensor::<3>::from_data(
        TensorData::new(vec![0.5f32, -0.5, 1.0, 0.0, 2.0, -1.0], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let logvar = Tensor::<3>::from_data(
        TensorData::new(vec![0.1f32, -0.2, 0.0, 0.3, -0.1, 0.2], [1, 2, 3]),
        &device,
    )
    .require_grad();
    let posterior = Posterior {
        mean: mean.clone(),
        logvar: logvar.clone(),
    };

    let grads = posterior.kl_divergence().unwrap().sum().backward();
    let gm = mean.grad(&grads).expect("mean gradient exists");
    let gl = logvar.grad(&grads).expect("logvar gradient exists");
    assert!(
        gm.into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| *v != 0.0),
        "gradient must reach the posterior mean"
    );
    assert!(
        gl.into_data()
            .try_to_vec::<f32>()
            .unwrap()
            .iter()
            .any(|v| *v != 0.0),
        "gradient must reach the posterior log-variance"
    );
}

proptest! {
    #[test]
    fn kl_is_non_negative(
        means in prop::collection::vec(-5.0f32..5.0, 6),
        logvars in prop::collection::vec(-4.0f32..4.0, 6),
    ) {
        let device = crate::cpu_device();
        let kl = Posterior {
            mean: Tensor::<3>::from_data(TensorData::new(means, [2, 3, 1]), &device),
            logvar: Tensor::<3>::from_data(TensorData::new(logvars, [2, 3, 1]), &device),
        }
        .kl_divergence().unwrap();
        for v in kl.into_data().try_to_vec::<f32>().unwrap() {
            prop_assert!(v >= -1e-6, "per-dimension KL must be non-negative, got {v}");
        }
    }
}

use super::*;

fn report(rows: &[[f64; 2]], energy_fraction: f64, mean_kl: [f64; 2]) -> ActiveRankReport {
    let observations: Vec<f64> = rows.iter().flatten().copied().collect();
    report_from_observations(
        &observations,
        rows.len(),
        2,
        mean_kl.to_vec(),
        vec![1.0; 2],
        EncoderLatentLayout::Shared,
        ActiveRankConfig::new(energy_fraction).unwrap(),
    )
    .unwrap()
}

fn hadamard(n: usize) -> Vec<f64> {
    assert!(n.is_power_of_two());
    let mut h = vec![1.0f64];
    let mut size = 1;
    while size < n {
        let mut next = vec![0.0; size * size * 4];
        for row in 0..size {
            for col in 0..size {
                let value = h[row * size + col];
                next[row * 2 * size + col] = value;
                next[row * 2 * size + col + size] = value;
                next[(row + size) * 2 * size + col] = value;
                next[(row + size) * 2 * size + col + size] = -value;
            }
        }
        h = next;
        size *= 2;
    }
    let scale = (n as f64).sqrt();
    for value in &mut h {
        *value /= scale;
    }
    h
}

fn dense_scatter_from_eigenvalues(eigenvalues: &[f64]) -> Vec<f64> {
    let n = eigenvalues.len();
    let q = hadamard(n);
    let mut scatter = vec![0.0f64; n * n];
    for row in 0..n {
        for col in 0..n {
            scatter[row * n + col] = (0..n)
                .map(|axis| q[row * n + axis] * eigenvalues[axis] * q[col * n + axis])
                .sum();
        }
    }
    scatter
}

fn energy_rank(values: &[f64], threshold: f64) -> usize {
    let total: f64 = values.iter().sum();
    let mut cumulative = 0.0;
    for (idx, value) in values.iter().enumerate() {
        cumulative += *value;
        if cumulative / total >= threshold {
            return idx + 1;
        }
    }
    values.len()
}

#[test]
fn line_data_has_one_active_axis() {
    let report = report(&[[-1.0, 0.0], [0.0, 0.0], [1.0, 0.0]], 0.99, [0.4, 0.1]);

    assert_eq!(report.observation_count(), 3);
    assert_eq!(report.checkpoint(), None);
    assert!(
        serde_json::to_value(&report)
            .unwrap()
            .get("checkpoint")
            .is_none()
    );
    assert_eq!(report.latent_dim(), 2);
    assert_eq!(report.active_rank(), 1);
    assert_eq!(report.kl_rank_order(), &[0, 1]);
    assert!(report.singular_values()[0] > 0.0);
    assert!(report.singular_values()[1].abs() < 1e-10);
    assert!((report.active_components()[0][0].abs() - 1.0).abs() < 1e-10);
    assert!(report.active_components()[0][1].abs() < 1e-10);
}

#[test]
fn eigensolver_converges_for_dense_32d_scatter() {
    let expected: Vec<f64> = (1..=32).rev().map(|v| v as f64).collect();
    let scatter = dense_scatter_from_eigenvalues(&expected);

    let got = sorted_eigenpairs(scatter, expected.len()).unwrap();
    let recovered: Vec<f64> = got.iter().map(|(value, _)| *value).collect();

    for (actual, expected) in recovered.iter().zip(&expected) {
        assert!(
            (actual - expected).abs() < 1e-7,
            "eigenvalue mismatch: got {actual}, expected {expected}"
        );
    }
    assert_eq!(
        energy_rank(&recovered, 0.9),
        energy_rank(&expected, 0.9),
        "active-rank decisions must match the known spectrum"
    );
}

#[test]
fn energy_threshold_can_keep_the_second_axis() {
    let rows = [[-3.0, -1.0], [3.0, -1.0], [-3.0, 1.0], [3.0, 1.0]];

    let rank_one = report(&rows, 0.89, [0.0, 0.0]);
    let rank_two = report(&rows, 0.95, [0.0, 0.0]);

    assert_eq!(rank_one.active_rank(), 1);
    assert_eq!(rank_two.active_rank(), 2);
    assert!((rank_two.explained_variance()[0] - 0.9).abs() < 1e-10);
    assert!((rank_two.explained_variance()[1] - 0.1).abs() < 1e-10);
}

#[test]
fn constant_data_exposes_no_axes() {
    let report = report(&[[2.0, -1.0], [2.0, -1.0], [2.0, -1.0]], 0.99, [0.0, 0.0]);

    assert_eq!(report.active_rank(), 0);
    assert!(report.active_components().is_empty());
    assert!(report.explained_variance().iter().all(|v| *v == 0.0));
}

#[test]
fn residual_split_reports_local_rank_and_posterior_signal_to_noise() {
    let mut observations = Vec::new();
    for body_wide in [-1.0, 1.0] {
        for body_narrow in [-1.0, 1.0] {
            for residual in [-1.0, 1.0] {
                observations.extend([
                    3.0 * body_wide,
                    body_narrow,
                    10.0 * residual,
                    10.0 * residual,
                ]);
            }
        }
    }
    let report = report_from_observations(
        &observations,
        8,
        4,
        vec![0.1, 0.2, 0.3, 0.4],
        vec![1.0, 1.0, 4.0, 4.0],
        EncoderLatentLayout::ResidualSplit { residual_dim: 2 },
        ActiveRankConfig::new(0.95).unwrap(),
    )
    .unwrap();

    let ActiveRankLatentLayout::ResidualSplit { body, residual } = report.latent_layout() else {
        panic!("expected residual-split diagnostics");
    };
    assert_eq!((body.start_dim(), body.latent_dim()), (0, 2));
    assert_eq!((residual.start_dim(), residual.latent_dim()), (2, 2));
    assert_eq!(body.active_rank(), 2);
    assert_eq!(residual.active_rank(), 1);
    assert!((body.posterior_mean_variance() - 10.0).abs() < 1e-10);
    assert!((residual.posterior_mean_variance() - 200.0).abs() < 1e-10);
    assert!((body.signal_to_noise_ratio().unwrap() - 5.0).abs() < 1e-10);
    assert!((residual.signal_to_noise_ratio().unwrap() - 25.0).abs() < 1e-10);
    assert!((body.mean_kl() - 0.3).abs() < 1e-10);
    assert!((residual.mean_kl() - 0.7).abs() < 1e-10);
    assert!(residual.dominant_component_mass().unwrap() > 0.999);
    assert!(
        (body.variance_fraction().unwrap() + residual.variance_fraction().unwrap() - 1.0).abs()
            < 1e-10
    );
    report
        .latent_layout()
        .validate(report.latent_dim())
        .unwrap();
}

#[test]
fn rejects_bad_thresholds_and_degenerate_inputs() {
    assert!(ActiveRankConfig::new(0.0).is_err());
    assert!(ActiveRankConfig::new(1.01).is_err());
    assert!(ActiveRankConfig::new(f64::NAN).is_err());
    assert!(
        report_from_observations(
            &[0.0, 1.0],
            1,
            2,
            vec![0.0, 0.0],
            vec![1.0, 1.0],
            EncoderLatentLayout::Shared,
            ActiveRankConfig::default()
        )
        .is_err()
    );
    assert!(
        report_from_observations(
            &[0.0, f64::NAN, 1.0, 2.0],
            2,
            2,
            vec![0.0, 0.0],
            vec![1.0, 1.0],
            EncoderLatentLayout::Shared,
            ActiveRankConfig::default()
        )
        .is_err()
    );
}

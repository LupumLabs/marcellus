use super::*;

use burn::tensor::TensorData;

fn scalar_stats(values: &[f64]) -> ActiveRankStats {
    let observation_count = values.len();
    let mean = values.iter().sum::<f64>() / observation_count as f64;
    let scatter = values
        .iter()
        .map(|value| {
            let centered = value - mean;
            centered * centered
        })
        .sum();
    ActiveRankStats::from_parts(
        observation_count,
        vec![mean],
        vec![scatter],
        vec![0.0],
        vec![observation_count as f64],
        1,
        "test scalar stats",
    )
    .unwrap()
}

#[test]
fn sufficient_stats_match_flat_observation_report() {
    let rows = [[-2.0, 1.0], [0.5, 3.0], [4.0, -1.0], [2.0, 2.0]];
    let latent_dim = 2;
    let observation_count = rows.len();
    let mut mean = vec![0.0f64; latent_dim];
    let mut centered_scatter = vec![0.0f64; latent_dim * latent_dim];
    let observations: Vec<f64> = rows.iter().flatten().copied().collect();
    for row in rows {
        for dim in 0..latent_dim {
            mean[dim] += row[dim] / observation_count as f64;
        }
    }
    for row in rows {
        for i in 0..latent_dim {
            let di = row[i] - mean[i];
            for j in 0..latent_dim {
                centered_scatter[i * latent_dim + j] += di * (row[j] - mean[j]);
            }
        }
    }
    let weighted_kl_sum = vec![1.2, 0.4];
    let config = ActiveRankConfig::new(0.95).unwrap();
    let expected = report_from_observations(
        &observations,
        observation_count,
        latent_dim,
        weighted_kl_sum
            .iter()
            .map(|sum| sum / observation_count as f64)
            .collect(),
        vec![0.7, 1.3],
        EncoderLatentLayout::Shared,
        config,
    )
    .unwrap();
    let stats = ActiveRankStats::from_parts(
        observation_count,
        mean,
        centered_scatter,
        weighted_kl_sum,
        vec![2.8, 5.2],
        latent_dim,
        "test stats",
    )
    .unwrap();
    let actual =
        report_from_sufficient_stats(stats, latent_dim, EncoderLatentLayout::Shared, config)
            .unwrap();

    assert_eq!(actual.active_rank(), expected.active_rank());
    assert_report_stats_close(&actual, &expected, 1e-10);
}

#[test]
fn sufficient_stats_preserve_small_variance_around_offset() {
    let group_a: Vec<f64> = (0..12_000)
        .map(|idx| {
            if idx % 2 == 0 {
                1.0 + 1.0e-4
            } else {
                1.0 - 1.0e-4
            }
        })
        .collect();
    let group_b: Vec<f64> = (0..12_000)
        .map(|idx| {
            if idx % 2 == 0 {
                1.0 - 1.0e-4
            } else {
                1.0 + 1.0e-4
            }
        })
        .collect();
    let mut observations = Vec::with_capacity(group_a.len() + group_b.len());
    observations.extend(&group_a);
    observations.extend(&group_b);

    let config = ActiveRankConfig::default();
    let expected = report_from_observations(
        &observations,
        observations.len(),
        1,
        vec![0.0],
        vec![1.0],
        EncoderLatentLayout::Shared,
        config,
    )
    .unwrap();
    let mut stats = ActiveRankStats::zero(1).unwrap();
    stats.add_assign(scalar_stats(&group_a), 1).unwrap();
    stats.add_assign(scalar_stats(&group_b), 1).unwrap();
    let actual =
        report_from_sufficient_stats(stats, 1, EncoderLatentLayout::Shared, config).unwrap();

    assert_eq!(actual.active_rank(), 1);
    assert!(actual.singular_values()[0] > 0.01);
    assert_report_stats_close(&actual, &expected, 1e-12);
}

#[test]
fn weighted_kl_roundoff_tolerance_scales_with_observations() {
    let accepted = tensor_kl_vec_exact(
        TensorData::new(vec![-1.2e-4f32], [1]),
        1,
        "test weighted KL",
        24_000,
    )
    .unwrap();
    assert_eq!(accepted, vec![0.0]);

    assert!(
        tensor_kl_vec_exact(
            TensorData::new(vec![-0.1f32], [1]),
            1,
            "test weighted KL",
            24_000,
        )
        .is_err()
    );
}

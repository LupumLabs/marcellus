use super::*;

use crate::vae::WaveformBatch;
use proptest::prelude::*;
use proptest::test_runner::Config as ProptestConfig;
use std::num::NonZeroUsize;

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn combining_batch_fragments_matches_flat_report(
        batches in proptest::collection::vec(
            (
                proptest::collection::vec(
                    proptest::collection::vec(-5.0f64..5.0, 3),
                    1..5
                ),
                proptest::collection::vec(0.0f64..4.0, 3)
            ),
            1..6
        ),
        energy_percent in 1u8..=100
    ) {
        let latent_dim = 3;
        let total_rows: usize = batches.iter().map(|(rows, _)| rows.len()).sum();
        prop_assume!(total_rows >= 2);

        let mut flat_observations = Vec::with_capacity(total_rows * latent_dim);
        let mut flat_kl_sum = vec![0.0f64; latent_dim];
        let mut encoded = Vec::with_capacity(batches.len());
        for (rows, mean_kl) in batches {
            let observation_count = rows.len();
            let observations: Vec<f64> = rows.into_iter().flatten().collect();
            flat_observations.extend(&observations);
            let weighted_kl_sum: Vec<f64> = mean_kl
                .into_iter()
                .map(|value| value * observation_count as f64)
                .collect();
            for (sum, value) in flat_kl_sum.iter_mut().zip(&weighted_kl_sum) {
                *sum += *value;
            }
            encoded.push(EncodedActiveRankBatch {
                observations,
                observation_count,
                weighted_kl_sum,
                posterior_variance_sum: vec![observation_count as f64; latent_dim],
            });
        }

        let combined = combine_active_rank_batches(encoded, latent_dim);
        prop_assert_eq!(&combined.observations, &flat_observations);
        prop_assert_eq!(combined.observation_count, total_rows);
        prop_assert_eq!(&combined.weighted_kl_sum, &flat_kl_sum);
        prop_assert_eq!(
            &combined.posterior_variance_sum,
            &vec![total_rows as f64; latent_dim]
        );

        let config = ActiveRankConfig::new(energy_percent as f64 / 100.0).unwrap();
        let mean_kl: Vec<f64> = flat_kl_sum
            .iter()
            .map(|sum| *sum / total_rows as f64)
            .collect();
        let direct = report_from_observations(
            &flat_observations,
            total_rows,
            latent_dim,
            mean_kl.clone(),
            vec![1.0; latent_dim],
            EncoderLatentLayout::Shared,
            config,
        )
        .unwrap();
        let combined_mean_kl: Vec<f64> = combined
            .weighted_kl_sum
            .iter()
            .map(|sum| *sum / combined.observation_count as f64)
            .collect();
        let reduced = report_from_observations(
            &combined.observations,
            combined.observation_count,
            latent_dim,
            combined_mean_kl,
            vec![1.0; latent_dim],
            EncoderLatentLayout::Shared,
            config,
        )
        .unwrap();

        prop_assert_eq!(reduced, direct);
    }

    #[test]
    fn parallel_batch_encoding_matches_serial_for_generated_waveforms(
        batches in proptest::collection::vec(
            proptest::collection::vec(-1.0f32..1.0, 16),
            1..4
        )
    ) {
        let device = helena_model::cpu_device();
        let vae = tiny_config().try_init(&device).unwrap();
        let data: Vec<_> = batches
            .into_iter()
            .map(|samples| WaveformBatch::mono(samples).unwrap())
            .collect();
        let latent_dim = vae.encoder().latent_dim();

        validate_active_rank_batches(
            &data,
            vae.encoder().in_channels(),
            vae.encoder().total_stride(),
        )
        .unwrap();
        let parallel =
            encode_active_rank_batches(&vae, &data, latent_dim, &device, &NoActiveRankProgress)
                .unwrap();
        let serial = encode_active_rank_batches_serial(&vae, &data, latent_dim, &device).unwrap();
        let batched = encode_active_rank_batches_batched(
            &vae,
            &data,
            latent_dim,
            NonZeroUsize::new(2).unwrap(),
            &device,
            &NoActiveRankProgress,
        )
        .unwrap();

        prop_assert_eq!(&parallel, &serial);
        prop_assert_eq!(
            combine_active_rank_batches(batched, latent_dim),
            combine_active_rank_batches(serial, latent_dim)
        );
    }
}

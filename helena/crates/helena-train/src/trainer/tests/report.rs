use super::*;

use crate::inspect::AudioLatentStats;

/// Build a continuous [`TrainBatch`] from a `z_global` row and a `[frames, dim]` target.
fn continuous_batch(global: Vec<f32>, frames: usize, dim: usize, values: Vec<f32>) -> TrainBatch {
    let cond_dim = global.len();
    let global = GlobalLatent::new(Tensor::new([1, cond_dim], global).unwrap()).unwrap();
    let target =
        Latent::<Continuous>::new(FrameSeq::new(frames, dim, values).unwrap(), time_base());
    TrainBatch {
        conditioning: Conditioning::new().with_global(global),
        target,
    }
}

#[test]
fn run_report_logs_fr051_latent_statistics() {
    let mut model = DecayModel { loss: 1.0 };
    let data = vec![batch()];
    let metrics = Trainer::new(nz(3), nz(1))
        .run(&mut model, &data, "run_0")
        .unwrap();

    let input = metrics.input_latents.as_ref().expect("input stats logged");
    assert_eq!(input.z_global.as_ref().unwrap().count, 2);
    assert!(input.z_temporal.is_none());

    // Targets are continuous by type now, so the pooled output summary is continuous.
    assert!(matches!(
        metrics.output_latents.as_ref().unwrap(),
        AudioLatentStats::Continuous(s) if s.count == 6
    ));

    let json = metrics.to_json_string().unwrap();
    assert!(
        json.contains("input_latents"),
        "report carries inputs: {json}"
    );
    assert!(
        json.contains("output_latents"),
        "report carries outputs: {json}"
    );
}

#[test]
fn run_pools_statistics_across_all_examples() {
    // `z_global` is a `GlobalLatent` — finite by type now — so both rows are finite and
    // the pool tallies zero non-finite values. (Non-finite tallying still exists in
    // `LatentStats`, but only the raw untyped conditioning slots can carry NaN; the
    // inspect unit tests cover that path.)
    let data = vec![
        continuous_batch(vec![1.0, 0.0], 1, 2, vec![0.1, 0.2]),
        continuous_batch(vec![-1.0, 5.0], 1, 2, vec![0.3, 0.4]),
    ];
    let mut model = DecayModel { loss: 1.0 };
    let metrics = Trainer::new(nz(2), nz(100))
        .run(&mut model, &data, "run_0")
        .unwrap();

    let z_global = metrics
        .input_latents
        .as_ref()
        .unwrap()
        .z_global
        .as_ref()
        .unwrap();
    assert_eq!(z_global.count, 4);
    assert_eq!(z_global.non_finite, 0);

    // The two continuous targets pool into one continuous summary over all 4 values.
    let AudioLatentStats::Continuous(stats) = metrics.output_latents.as_ref().unwrap() else {
        panic!("continuous target");
    };
    assert_eq!(stats.count, 4);
}

// The old `run_tolerates_mixed_target_kinds_skipping_output_stats` test is DELETED as
// unrepresentable: `TrainBatch::target` is a `Latent<Continuous>` now, so a dataset that
// mixes continuous and token *targets* cannot be constructed. The two-tier metrics policy
// (a pooling error is best-effort and never fails the run) survives structurally in the
// runner's `if let Err(..) { tracing::warn!(..) }` path; there is simply no longer a
// TrainBatch-level way to provoke a kind-mixing pooling error.

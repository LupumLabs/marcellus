//! Objective-bakeoff *decision criteria* (roadmap EVAL-6; PRD §16.4;
//! `docs/lit-review/objective-design-scarce-data-latent-diffusion-prior.md`).
//!
//! The companion `objective_bakeoff` test pins the *thesis* (L2 collapses, diffusion
//! recovers diversity). This one exercises the two metrics that make the A/B/C arm
//! comparison *decisive*, computed on a real trained diffusion prior and driven
//! through the reusable [`helena_train::bakeoff`] harness (the consumer the EVAL-6
//! note deferred the extraction for is now the `helena bakeoff` CLI):
//!
//! * the *per-SNR clean-target loss curve* ([`per_snr_loss_curve`]), the
//!   discriminator for the scarce-data brief's hypothesis H1. Driving the trained
//!   denoiser across the SNR range and binning the recovered-`x0` loss by signal
//!   variance shows where accuracy concentrates. At `gamma = 1` the noisy sample *is*
//!   the target, so the top bin's loss is exactly zero: high-SNR cleanup is free,
//!   which is precisely why the unweighted v-MSE (Arm A) overspends there and Min-SNR
//!   weighting (Arm B) is the fix.
//! * the *few-step gap* ([`few_step_gap_curve`]), which scores how far a 4/8/16-step
//!   sample sits from a many-step reference at matched seeds. helena samples in 4-16
//!   steps, not a many-step regime, so this is the operative quality axis; the gap
//!   shrinks as the budget grows because more steps integrate the same seeded path
//!   more finely.
//!
//! The reads are structural, not fit-dependent: the `gamma = 1` loss is zero by the
//! recovery algebra, and the step ordering follows from the sampler's discretization,
//! so the test is decisive and reproducible (training and sampling are fully seeded).

use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};

use helena::diffusion::CosineSchedule;
use helena::eval::ClusterBootstrap;
use helena::{
    ClipDuration, Conditioning, Continuous, FrameSeq, GenerationParams, GlobalLatent,
    GuidanceScale, Latent, LatentNorm, SampleRate, Seed, SeedPolicy, Temperature, Tensor, TimeBase,
};
use helena_train::{
    DiffusionPrior, DiffusionTrainerConfig, TrainBatch, Trainer, few_step_gap_curve,
    per_snr_loss_curve,
};

const COND_DIM: usize = 2;
const LATENT_DIM: usize = 2;
const FRAMES: usize = 2;

fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}

/// The codec latent clock: 2 frames per second, so a one-second clip is two frames.
fn latent_clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(2).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

/// Identity normalization: the targets are their own standardized form, so the
/// curve reflects the objective, not fitted statistics.
fn identity_norm(dim: usize) -> LatentNorm {
    LatentNorm::new(vec![0.0; dim], vec![1.0; dim], LatentNorm::DEFAULT_EPS).unwrap()
}

fn cond(values: &[f32]) -> Conditioning {
    let global =
        GlobalLatent::new(Tensor::new([1, values.len()], values.to_vec()).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn batch(cond_values: &[f32], target: &[f32]) -> TrainBatch {
    TrainBatch {
        conditioning: cond(cond_values),
        target: Latent::<Continuous>::new(
            FrameSeq::new(FRAMES, LATENT_DIM, target.to_vec()).unwrap(),
            latent_clock(),
        ),
    }
}

#[test]
fn bakeoff_decision_metrics_describe_a_trained_prior() {
    let device = helena_model::cpu_device().autodiff();
    let data = vec![
        batch(&[1.0, -1.0], &[0.7, -0.3, 0.4, 0.1]),
        batch(&[-1.0, 1.0], &[-0.6, 0.5, -0.2, -0.5]),
    ];

    device.seed(0);
    let mut diffusion = DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16)
        .with_learning_rate(1e-2)
        .with_cond_dropout_prob(0.0)
        .with_seed(0)
        .init(
            identity_norm(LATENT_DIM),
            CosineSchedule::default(),
            &device,
        )
        .unwrap();
    Trainer::new(nz(300), nz(100))
        .run(&mut diffusion, &data, "bakeoff-decision")
        .unwrap();

    // One reloaded prior drives both decision metrics.
    let prior = DiffusionPrior {
        denoiser: diffusion.trained_denoiser().unwrap(),
        normalization: diffusion.normalization().clone(),
        schedule: diffusion.schedule(),
        time_base: latent_clock(),
    };

    // ---- Per-SNR clean-target loss curve (the H1 discriminator). ----
    // gamma = 1.0 lands alone in the top of five bins ([0.8, 1.0]); 0.7 falls in [0.6, 0.8).
    let gammas = [0.1f32, 0.3, 0.5, 0.7, 1.0];
    let boot = ClusterBootstrap::new(NonZeroUsize::new(512).unwrap(), 0.95, 0).unwrap();
    // Each training example is a distinct conditioning item, so the per-SNR drive groups
    // them one window per item (the bootstrap clusters by item, the curve pools all).
    let per_snr_items: Vec<Vec<TrainBatch>> = data.iter().cloned().map(|b| vec![b]).collect();
    let (curve, intervals) = per_snr_loss_curve(
        &prior,
        &per_snr_items,
        &gammas,
        NonZeroUsize::new(5).unwrap(),
        0,
        &boot,
    )
    .unwrap();
    assert_eq!(curve.observation_count(), data.len() * gammas.len());
    let bins = curve.bins();
    // High-SNR recovery is free: at gamma = 1 the noise coefficient is zero, so the
    // recovered x0 is the input regardless of the velocity. This is the cleanup the
    // few-step sampler skips and the unweighted v-MSE nonetheless overspends on.
    assert_eq!(bins[4].mean_loss(), Some(0.0));
    // The real reconstruction error lives at low SNR, where the model must invent x0
    // from near-pure noise.
    let low = bins[0].mean_loss().unwrap();
    assert!(
        low > 1e-4,
        "low-SNR clean-target loss should be substantive, got {low}"
    );
    // Each populated bin carries an interval centered on its reported mean; the free
    // top bin's interval collapses to zero (every resample of zeros is zero).
    assert_eq!(intervals.len(), bins.len());
    for (bin, ci) in bins.iter().zip(&intervals) {
        match (bin.mean_loss(), ci) {
            (Some(mean), Some(ci)) => {
                assert!((ci.point() - mean).abs() < 1e-9, "{} vs {mean}", ci.point());
                assert!(ci.lo() <= ci.point() && ci.point() <= ci.hi());
            }
            (None, None) => {}
            other => panic!("bin/interval populated-ness disagree: {other:?}"),
        }
    }
    assert_eq!(intervals[4].unwrap().width(), 0.0);

    // ---- Few-step gap toward a many-step reference. ----
    let conditions = [cond(&[1.0, -1.0]), cond(&[-1.0, 1.0])];
    let seeds = [Seed(1), Seed(2), Seed(3)];
    let stochastic = GenerationParams {
        duration: ClipDuration::new(1.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(0),
            temperature: Temperature::new(1.0).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    };
    let budgets = [
        NonZeroUsize::new(4).unwrap(),
        NonZeroUsize::new(8).unwrap(),
        NonZeroUsize::new(16).unwrap(),
    ];
    let (gap_curve, gap_intervals) = few_step_gap_curve(
        &prior,
        &conditions,
        &seeds,
        &stochastic,
        &budgets,
        NonZeroUsize::new(64).unwrap(),
        &boot,
    )
    .unwrap();
    assert_eq!(gap_curve.reference_steps().get(), 64);
    let gaps = gap_curve.gaps();
    assert_eq!(gaps.len(), 3);
    // More steps integrate the same seeded path more finely, so the 16-step output
    // sits closer to the 64-step reference than the 4-step output does.
    assert!(
        gaps.first().unwrap().gap() > gaps.last().unwrap().gap(),
        "4-step gap {} should exceed 16-step gap {}",
        gaps.first().unwrap().gap(),
        gaps.last().unwrap().gap()
    );
    // One interval per budget, ordered to match the gaps and centered on each gap.
    assert_eq!(gap_intervals.len(), gaps.len());
    for (gap, (steps, ci)) in gaps.iter().zip(&gap_intervals) {
        assert_eq!(
            gap.steps(),
            *steps,
            "intervals must align with gaps by budget"
        );
        assert!(
            (ci.point() - gap.gap() as f64).abs() < 1e-6,
            "interval point {} should bracket gap {}",
            ci.point(),
            gap.gap()
        );
    }
}

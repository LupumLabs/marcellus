use std::num::NonZeroUsize;

use helena::eval::{ConfidenceInterval, PerSnrLossCurve, StepGapCurve};
use serde::Serialize;

use super::{BootstrapReport, ConfidenceIntervalReport};

/// The objective-bakeoff decision report over one trained prior: the per-SNR
/// clean-target loss curve (the scarce-data brief's H1 weighting-vs-parameterization
/// discriminator) and the few-step gap to a many-step reference (the operative
/// quality axis for a 4-16-step sampler). Both are read off the raw denoiser, not a
/// decode, so there is no reference-audio axis here (that is [`super::EvaluateReport`]).
#[derive(Debug, Serialize)]
pub(crate) struct BakeoffReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    pub duration_seconds: f32,
    /// Manifest items driven: one clip conditioning each.
    pub items: usize,
    /// Windowed per-SNR targets: each item's reference is segmented per
    /// `target_audio.segmentation`, so this is the total `(item, window)` count the
    /// per-SNR arm scored (`>= items`).
    pub per_snr_targets: usize,
    pub checkpoint: String,
    pub config_hash: String,
    pub per_snr: PerSnrCurveReport,
    pub few_step: StepGapReport,
    /// The clustered bootstrap behind every interval below, recorded so each reported
    /// interval reproduces exactly (`EVAL-8`).
    pub bootstrap: BootstrapReport,
}

/// Clean-target reconstruction loss binned by signal variance. An arm that only drives
/// the loss down in the top bins is overspending on cleanup the few-step sampler skips.
#[derive(Debug, Serialize)]
pub(crate) struct PerSnrCurveReport {
    /// Seed of the Gaussian noise stream the drive used, recorded so the curve
    /// reproduces exactly.
    pub snr_seed: u64,
    /// The exact signal-variance points evaluated, in sweep order.
    pub gammas: Vec<f32>,
    pub observation_count: usize,
    pub bins: Vec<SnrBinReport>,
}

/// One signal-variance bin of the per-SNR curve, covering `gamma in [lo, hi)`.
#[derive(Debug, Serialize)]
pub(crate) struct SnrBinReport {
    pub lo: f32,
    pub hi: f32,
    pub count: usize,
    /// Mean clean-target loss in the bin, or `None` when empty.
    pub mean_loss: Option<f64>,
    /// Clustered-bootstrap interval of the bin mean, or `None` for an empty bin.
    pub ci: Option<ConfidenceIntervalReport>,
}

/// Few-step sampling gap to a many-step reference at matched seeds.
#[derive(Debug, Serialize)]
pub(crate) struct StepGapReport {
    pub reference_steps: usize,
    /// Whether the gap shrinks (non-strictly) as the budget grows.
    pub is_converging: bool,
    /// The seed grid drawn per condition, in order.
    pub seeds: Vec<u64>,
    pub gaps: Vec<StepGapPointReport>,
}

/// The gap to the reference at one candidate step budget.
#[derive(Debug, Serialize)]
pub(crate) struct StepGapPointReport {
    pub steps: usize,
    pub gap: f32,
    /// Clustered-bootstrap interval of the gap.
    pub ci: ConfidenceIntervalReport,
}

impl PerSnrCurveReport {
    /// Build the report from the scored curve, per-bin intervals, and run seed.
    pub fn new(
        curve: &PerSnrLossCurve,
        intervals: &[Option<ConfidenceInterval>],
        snr_seed: u64,
        gammas: Vec<f32>,
    ) -> Self {
        Self {
            snr_seed,
            gammas,
            observation_count: curve.observation_count(),
            bins: curve
                .bins()
                .iter()
                .zip(intervals)
                .map(|(b, ci)| {
                    let (lo, hi) = b.range();
                    SnrBinReport {
                        lo,
                        hi,
                        count: b.count(),
                        mean_loss: b.mean_loss(),
                        ci: ci.as_ref().map(ConfidenceIntervalReport::new),
                    }
                })
                .collect(),
        }
    }
}

impl StepGapReport {
    /// Build the report from the scored curve, per-budget intervals, and seed grid.
    pub fn new(
        curve: &StepGapCurve,
        intervals: &[(NonZeroUsize, ConfidenceInterval)],
        seeds: Vec<u64>,
    ) -> Self {
        Self {
            reference_steps: curve.reference_steps().get(),
            is_converging: curve.is_converging(),
            seeds,
            gaps: curve
                .gaps()
                .iter()
                .zip(intervals)
                .map(|(g, (steps, ci))| {
                    debug_assert_eq!(g.steps(), *steps, "interval/gap budgets must align");
                    StepGapPointReport {
                        steps: g.steps().get(),
                        gap: g.gap(),
                        ci: ConfidenceIntervalReport::new(ci),
                    }
                })
                .collect(),
        }
    }
}

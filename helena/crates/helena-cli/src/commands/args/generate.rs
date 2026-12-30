use std::num::NonZeroUsize;
use std::path::PathBuf;

use clap::Args;
use helena::diffusion::{GuidanceInterval, GuidanceSchedule};

#[derive(Debug, Args)]
pub struct GenerateArgs {
    /// Experiment config (`.toml` or `.json`).
    #[arg(short, long)]
    pub config: PathBuf,
    /// Dataset manifest. Defaults to `source_data.path` relative to the config.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Root used to resolve manifest item paths. Defaults to the manifest's parent.
    #[arg(long)]
    pub root: Option<PathBuf>,
    /// Trained checkpoint directory (the output of `train`).
    #[arg(long)]
    pub checkpoint: PathBuf,
    /// Directory for generated WAVs and artifact sidecars.
    #[arg(short, long)]
    pub out: PathBuf,
    /// Diffusion sampler steps. Defaults to 16; ignored by the `mlp` baseline.
    #[arg(long)]
    pub steps: Option<NonZeroUsize>,
    /// Generation seed for reproducibility. Omit for a fresh stochastic draw.
    #[arg(long)]
    pub seed: Option<u64>,
    /// Clip duration in seconds. Defaults to `clip_duration_seconds` from config.
    #[arg(long)]
    pub duration: Option<f32>,
    /// Stochastic spread of the draw. Overrides `generation.temperature` from
    /// config without re-hashing it, so a checkpoint stays loadable across
    /// temperature settings. `0.0` is the deterministic draw (seed-independent);
    /// larger values widen the sampler's noise. Applies to both paths, like `--seed`.
    #[arg(long)]
    pub temperature: Option<f32>,
    /// Classifier-free guidance strength. Overrides `generation.guidance_scale`
    /// from config without re-hashing it, so a checkpoint stays loadable across
    /// guidance settings. `1.0` disables guidance (the diffusion path only).
    #[arg(long)]
    pub guidance_scale: Option<f32>,
    /// Classifier-free guidance schedule over the sampling chain (diffusion only):
    /// `constant` (default), `monotone`, or `interval:LO,HI` for full guidance
    /// inside the signal-variance band `[LO, HI]` and neutral outside. Shapes
    /// `--guidance-scale`, so it has no effect only when that is exactly `1.0`
    /// (neutral CFG). An inference-time knob, not part of the checkpoint hash.
    #[arg(long, value_parser = parse_guidance_schedule)]
    pub guidance_schedule: Option<GuidanceSchedule>,
}

/// Parse a [`GuidanceSchedule`] from the CLI mini-language: `constant`,
/// `monotone`, or `interval:LO,HI`. The single-string form makes an interval band
/// inseparable from selecting the interval arm, so a band without its arm (or an
/// arm without its band) is unrepresentable; the bounds route through
/// [`GuidanceInterval::new`], reusing its `0 <= lo < hi <= 1` validation.
pub(in crate::commands) fn parse_guidance_schedule(
    spec: &str,
) -> std::result::Result<GuidanceSchedule, String> {
    match spec.split_once(':') {
        None if spec == "constant" => Ok(GuidanceSchedule::Constant),
        None if spec == "monotone" => Ok(GuidanceSchedule::Monotone),
        Some(("interval", band)) => {
            let (lo, hi) = band.split_once(',').ok_or_else(|| {
                format!("guidance interval must be `interval:LO,HI`, got {spec:?}")
            })?;
            let bound = |s: &str, name| {
                s.trim()
                    .parse::<f32>()
                    .map_err(|_| format!("guidance interval {name} {s:?} is not a number"))
            };
            let band = GuidanceInterval::new(bound(lo, "lo")?, bound(hi, "hi")?)
                .map_err(|e| e.to_string())?;
            Ok(GuidanceSchedule::Interval(band))
        }
        _ => Err(format!(
            "unknown guidance schedule {spec:?}; expected `constant`, `monotone`, or `interval:LO,HI`"
        )),
    }
}

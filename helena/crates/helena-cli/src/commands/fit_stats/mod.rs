use std::io::Write;

use helena::{LatentNorm, Result};
use helena_infer::write_normalization;

use crate::commands::FitStatsArgs;
use crate::commands::shared::write_json;

mod data;
mod report;

use data::load_fit_stats_latents;
use report::{FitStatsReportSpec, fit_stats_report};

/// Fit per-dimension normalization over encoded continuous latents.
pub(super) fn fit_stats(args: FitStatsArgs, stdout: &mut impl Write) -> Result<()> {
    let eps = args.eps.unwrap_or(LatentNorm::DEFAULT_EPS);
    LatentNorm::validate_eps(eps)?;
    let data = load_fit_stats_latents(&args.latents)?;
    let normalization = LatentNorm::fit(data.latents.iter().map(|latent| latent.repr()), eps)?;

    write_normalization(&normalization, &args.out)?;

    let report = fit_stats_report(FitStatsReportSpec {
        latents_dir: &args.latents,
        out: &args.out,
        normalization: &normalization,
        sidecars: data.sidecar_count,
        eps,
    });
    write_json(stdout, &report)
}

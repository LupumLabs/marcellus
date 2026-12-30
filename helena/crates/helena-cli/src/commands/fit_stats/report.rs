use std::path::Path;

use helena::LatentNorm;

use crate::commands::shared::path_string;
use crate::reports::FitStatsReport;

pub(super) struct FitStatsReportSpec<'a> {
    pub(super) latents_dir: &'a Path,
    pub(super) out: &'a Path,
    pub(super) normalization: &'a LatentNorm,
    pub(super) sidecars: usize,
    pub(super) eps: f32,
}

pub(super) fn fit_stats_report(spec: FitStatsReportSpec<'_>) -> FitStatsReport {
    FitStatsReport {
        latents_dir: path_string(spec.latents_dir),
        out: path_string(spec.out),
        latent_dim: spec.normalization.dim(),
        sidecars: spec.sidecars,
        eps: spec.eps,
    }
}

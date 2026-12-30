mod eigen;
mod report;
mod types;

pub use types::{
    ActiveRankCheckpoint, ActiveRankConfig, ActiveRankLatentLayout, ActiveRankReport,
    ActiveRankSubspaceReport,
};

#[cfg(test)]
pub(super) use eigen::sorted_eigenpairs;
pub(super) use report::{report_from_observations, report_from_sufficient_stats};

const EIGEN_EPS: f64 = 1e-12;

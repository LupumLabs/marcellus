use std::path::Path;

use helena::eval::{BradleyTerry, Reliability};

use crate::commands::shared::path_string;
use crate::reports::{BradleyTerryReport, JudgeReport, ReliabilityReport};

pub(super) struct JudgeReportSpec<'a> {
    pub(super) judgments: &'a Path,
    pub(super) systems: &'a [String],
    pub(super) items: usize,
    pub(super) raters: usize,
    pub(super) judgment_count: usize,
    pub(super) bradley_terry: &'a BradleyTerry,
    pub(super) reliability: &'a Reliability,
}

pub(super) fn judge_report(spec: JudgeReportSpec<'_>) -> JudgeReport {
    JudgeReport {
        judgments: path_string(spec.judgments),
        systems: spec.systems.to_vec(),
        items: spec.items,
        raters: spec.raters,
        judgment_count: spec.judgment_count,
        bradley_terry: BradleyTerryReport::new(spec.systems, spec.bradley_terry),
        reliability: ReliabilityReport::from(spec.reliability),
    }
}

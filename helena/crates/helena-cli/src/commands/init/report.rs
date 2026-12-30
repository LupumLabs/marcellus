use crate::commands::shared::path_string;
use crate::reports::InitReport;

use super::project::InitPlan;

pub(super) fn init_report(plan: &InitPlan) -> InitReport {
    InitReport {
        project_dir: path_string(plan.project_dir()),
        config: path_string(plan.config()),
        manifest: path_string(plan.manifest()),
    }
}

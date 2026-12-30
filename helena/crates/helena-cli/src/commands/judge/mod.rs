use std::io::Write;

use helena::Result;
use helena::eval::{BradleyTerry, Reliability};

use crate::commands::JudgeArgs;
use crate::commands::judgment_input::load_judgments;
use crate::commands::shared::write_json;

mod report;

use report::{JudgeReportSpec, judge_report};

pub(super) fn judge(args: JudgeArgs, stdout: &mut impl Write) -> Result<()> {
    let loaded = load_judgments(&args.judgments)?;
    let bradley_terry = BradleyTerry::fit(loaded.system_count(), &loaded.judgments)?;
    let reliability = Reliability::krippendorff_alpha(&loaded.judgments)?;
    let report = judge_report(JudgeReportSpec {
        judgments: &args.judgments,
        systems: &loaded.systems,
        items: loaded.items.len(),
        raters: loaded.raters.len(),
        judgment_count: loaded.judgments.len(),
        bradley_terry: &bradley_terry,
        reliability: &reliability,
    });
    write_json(stdout, &report)
}

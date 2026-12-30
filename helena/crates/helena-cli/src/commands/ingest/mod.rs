use std::io::Write;

use helena::{Result, SourceEncoder};
use helena_data::{DatasetProfile, read_source_batch};

use crate::commands::IngestArgs;
use crate::commands::shared::{ResolvedContext, write_json};

mod report;

use report::{IngestReportSpec, ingest_report};

pub(super) fn ingest(args: IngestArgs, stdout: &mut impl Write) -> Result<()> {
    let ctx = ResolvedContext::load(&args.config, args.manifest.as_deref(), args.root.as_deref())?;
    let batch = read_source_batch(&ctx.manifest, &ctx.root)?;
    let profile = DatasetProfile::compute(&ctx.manifest, &batch);
    let conditioning = ctx.encoder.encode(&batch)?;

    let report = ingest_report(IngestReportSpec {
        ctx: &ctx,
        conditioning: &conditioning,
        profile,
    });
    write_json(stdout, &report)
}

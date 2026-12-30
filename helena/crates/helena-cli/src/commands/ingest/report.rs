use helena::Conditioning;
use helena_data::DatasetProfile;

use crate::commands::shared::{ResolvedContext, codec_report};
use crate::reports::{ConditioningReport, IngestReport, ManifestReport};

pub(super) struct IngestReportSpec<'a> {
    pub(super) ctx: &'a ResolvedContext,
    pub(super) conditioning: &'a Conditioning,
    pub(super) profile: DatasetProfile,
}

pub(super) fn ingest_report(spec: IngestReportSpec<'_>) -> IngestReport {
    IngestReport {
        project: spec.ctx.spec.project().to_owned(),
        experiment_name: spec.ctx.spec.experiment_name().to_owned(),
        manifest: ManifestReport::new(&spec.ctx.manifest),
        encoder: spec.ctx.encoder.kind().to_owned(),
        codec: codec_report(&spec.ctx.codec),
        conditioning: ConditioningReport::new(spec.conditioning),
        profile: spec.profile,
    }
}

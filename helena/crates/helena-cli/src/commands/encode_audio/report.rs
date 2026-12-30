use std::path::Path;

use crate::commands::shared::{ResolvedContext, codec_report, path_string};
use crate::reports::{EncodeAudioReport, LatentFileReport, ManifestReport};

pub(super) struct EncodeAudioReportSpec<'a> {
    pub(super) ctx: &'a ResolvedContext,
    pub(super) output_dir: &'a Path,
    pub(super) files: Vec<LatentFileReport>,
}

pub(super) fn encode_audio_report(spec: EncodeAudioReportSpec<'_>) -> EncodeAudioReport {
    EncodeAudioReport {
        project: spec.ctx.spec.project().to_owned(),
        experiment_name: spec.ctx.spec.experiment_name().to_owned(),
        manifest: ManifestReport::new(&spec.ctx.manifest),
        codec: codec_report(&spec.ctx.codec),
        output_dir: path_string(spec.output_dir),
        files: spec.files,
    }
}

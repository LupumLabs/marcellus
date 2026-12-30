use std::fs;
use std::path::Path;

use helena::diffusion::GuidanceSchedule;
use helena::{
    ConfigFingerprint, Continuous, Error, GenerationParams, LatentGenerator, ManifestItem, Result,
    SourceBatch,
};
use helena_data::{BuiltinCodec, BuiltinEncoder};
use helena_infer::{ArtifactContext, GenerationPipeline, write_artifact, write_wav};

use crate::commands::shared::conditioning_width;
use crate::reports::GeneratedFileReport;

type GeneratePipeline = GenerationPipeline<
    BuiltinEncoder,
    Box<dyn LatentGenerator<Continuous>>,
    BuiltinCodec,
    Continuous,
>;

pub(super) struct GenerateExportSpec<'a> {
    pub(super) out_dir: &'a Path,
    pub(super) project: &'a str,
    pub(super) run_id: &'a str,
    pub(super) checkpoint: &'a str,
    pub(super) config: ConfigFingerprint,
    pub(super) guidance_schedule: GuidanceSchedule,
    pub(super) cond_dim: usize,
}

pub(super) fn export_generated_items(
    pipeline: &GeneratePipeline,
    source: &SourceBatch,
    items: &[ManifestItem],
    params: &GenerationParams,
    spec: GenerateExportSpec<'_>,
) -> Result<Vec<GeneratedFileReport>> {
    reject_conditioning_width_mismatch(pipeline, source, spec.cond_dim)?;

    fs::create_dir_all(spec.out_dir)?;
    let codec_name = pipeline.decoder.kind().to_owned();
    let mut outputs = Vec::with_capacity(items.len());
    for (item_index, item) in items.iter().enumerate() {
        let single = SourceBatch::new(vec![source.items()[item_index].clone()]);
        let context = ArtifactContext {
            project: spec.project.to_owned(),
            run_id: spec.run_id.to_owned(),
            source_item_id: item.id().to_owned(),
            model_checkpoint: spec.checkpoint.to_owned(),
            config: spec.config,
            codec_name: codec_name.clone(),
            codec_version: env!("CARGO_PKG_VERSION").to_owned(),
            guidance_schedule: spec.guidance_schedule,
        };
        let run = pipeline.generate_run(&single, params, context)?;

        let wav = spec.out_dir.join(format!("{item_index:06}.wav"));
        let artifact = spec.out_dir.join(format!("{item_index:06}.artifact.json"));
        write_artifact(&run.artifact, &artifact)?;
        write_wav(&run.pcm, &wav)?;
        outputs.push(GeneratedFileReport::new(
            item.id(),
            &wav,
            &artifact,
            &run.pcm,
        ));
    }
    Ok(outputs)
}

fn reject_conditioning_width_mismatch(
    pipeline: &GeneratePipeline,
    source: &SourceBatch,
    cond_dim: usize,
) -> Result<()> {
    if let Some(actual) = conditioning_width(&pipeline.encode(source)?)
        && actual != cond_dim
    {
        return Err(Error::shape(vec![cond_dim], vec![actual]));
    }
    Ok(())
}

use helena::eval::{ClusterBootstrap, GenerationDiagnostics, generate_grid, sample_dispersion};
use helena::{
    Conditioning, Continuous, Error, GenerationParams, LatentGenerator, ManifestItem, Result,
    SourceBatch,
};
use helena_data::{BuiltinCodec, BuiltinEncoder};
use helena_infer::GenerationPipeline;

use crate::commands::shared::{SeedGrid, conditioning_width};
use crate::reports::{ConfidenceIntervalReport, DiversityItemReport};

type DiversityPipeline = GenerationPipeline<
    BuiltinEncoder,
    Box<dyn LatentGenerator<Continuous>>,
    BuiltinCodec,
    Continuous,
>;

pub(super) struct DiversityMeasurementSpec<'a> {
    pub(super) items: &'a [ManifestItem],
    pub(super) cond_dim: usize,
    pub(super) seeds: &'a SeedGrid,
    pub(super) bootstrap: &'a ClusterBootstrap,
}

pub(super) struct DiversityMeasurements {
    pub(super) diagnostics: GenerationDiagnostics,
    pub(super) mean_dispersion: ConfidenceIntervalReport,
    pub(super) outputs: Vec<DiversityItemReport>,
}

pub(super) fn measure_diversity(
    pipeline: &DiversityPipeline,
    source: &SourceBatch,
    spec: DiversityMeasurementSpec<'_>,
    params: &GenerationParams,
) -> Result<DiversityMeasurements> {
    let conditionings = item_conditionings(pipeline, source, spec.items.len(), spec.cond_dim)?;
    let grid = generate_grid(
        &pipeline.generator,
        &conditionings,
        spec.seeds.as_slice(),
        params,
    )?;
    let diagnostics = GenerationDiagnostics::measure(&grid)?;

    let mut outputs = Vec::with_capacity(spec.items.len());
    for (item, samples) in spec.items.iter().zip(&grid) {
        outputs.push(DiversityItemReport {
            item_id: item.id().to_owned(),
            dispersion: sample_dispersion(samples)?,
            samples: samples.len(),
        });
    }

    let clusters: Vec<Vec<f64>> = outputs
        .iter()
        .map(|output| vec![output.dispersion as f64])
        .collect();
    let mean_dispersion = ConfidenceIntervalReport::new(&spec.bootstrap.measure(&clusters)?);

    Ok(DiversityMeasurements {
        diagnostics,
        mean_dispersion,
        outputs,
    })
}

fn item_conditionings(
    pipeline: &DiversityPipeline,
    source: &SourceBatch,
    items: usize,
    cond_dim: usize,
) -> Result<Vec<Conditioning>> {
    reject_conditioning_width_mismatch(pipeline, source, cond_dim)?;

    let mut conditionings = Vec::with_capacity(items);
    for item_index in 0..items {
        let single = SourceBatch::new(vec![source.items()[item_index].clone()]);
        conditionings.push(pipeline.encode(&single)?);
    }
    Ok(conditionings)
}

fn reject_conditioning_width_mismatch(
    pipeline: &DiversityPipeline,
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

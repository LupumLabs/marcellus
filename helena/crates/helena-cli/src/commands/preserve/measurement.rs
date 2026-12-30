use helena::eval::{CorrelationPreservation, NeighborhoodPreservation};
use helena::{Continuous, Error, GenerationParams, LatentGenerator, Result, SourceBatch};
use helena_data::{BuiltinCodec, BuiltinEncoder};
use helena_infer::GenerationPipeline;

use crate::commands::shared::conditioning_width;

use super::latent::{latent_mean, latent_profile};
use super::limits::{PreserveControlDim, PreserveItemCount, PreserveNeighbors};

type PreservePipeline = GenerationPipeline<
    BuiltinEncoder,
    Box<dyn LatentGenerator<Continuous>>,
    BuiltinCodec,
    Continuous,
>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PreservationMeasurementSpec {
    pub(super) item_count: PreserveItemCount,
    pub(super) control_dim: PreserveControlDim,
    pub(super) neighbors: PreserveNeighbors,
    pub(super) cond_dim: usize,
    pub(super) latent_dim: usize,
}

pub(super) struct PreservationMeasurements {
    pub(super) correlation: CorrelationPreservation,
    pub(super) neighborhood: NeighborhoodPreservation,
}

pub(super) fn measure_preservation(
    pipeline: &PreservePipeline,
    source: &SourceBatch,
    spec: PreservationMeasurementSpec,
    params: &GenerationParams,
) -> Result<PreservationMeasurements> {
    reject_conditioning_width_mismatch(pipeline, source, spec.cond_dim)?;

    let items = spec.item_count.get();
    let mut source_attribute = Vec::with_capacity(items);
    let mut output_summary = Vec::with_capacity(items);
    let mut source_embedding = Vec::with_capacity(items);
    let mut output_embedding = Vec::with_capacity(items);

    for item_index in 0..items {
        let single = SourceBatch::new(vec![source.items()[item_index].clone()]);
        let conditioning = pipeline.encode(&single)?;
        let global = conditioning.global().ok_or_else(|| {
            Error::validation(
                "preserve needs clip-level z_global conditioning to correlate against",
            )
        })?;
        let cond = global.tensor().data();
        let attribute = *cond
            .get(spec.control_dim.get())
            .ok_or_else(|| Error::shape(vec![spec.cond_dim], vec![cond.len()]))?;
        source_attribute.push(attribute);
        source_embedding.push(cond.to_vec());

        let latent = pipeline.generator.generate(&conditioning, params)?;
        let seq = latent.repr();
        let profile = latent_profile(seq, spec.latent_dim)?;
        output_summary.push(latent_mean(seq));
        output_embedding.push(profile);
    }

    Ok(PreservationMeasurements {
        correlation: CorrelationPreservation::measure(&source_attribute, &output_summary)?,
        neighborhood: NeighborhoodPreservation::measure(
            &source_embedding,
            &output_embedding,
            spec.neighbors.get(),
        )?,
    })
}

fn reject_conditioning_width_mismatch(
    pipeline: &PreservePipeline,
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

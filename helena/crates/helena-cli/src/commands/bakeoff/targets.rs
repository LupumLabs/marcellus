use helena::{AudioEncoder, Conditioning, Error, Result, SourceBatch, SourceEncoder};
use helena_data::read_source_batch;
use helena_train::TrainBatch;

use crate::audio::read_audio;
use crate::commands::shared::{ResolvedContext, conditioning_width};

pub(super) struct BakeoffTargets {
    pub(super) item_batches: Vec<Vec<TrainBatch>>,
    pub(super) conditions: Vec<Conditioning>,
}

pub(super) fn bakeoff_targets(ctx: &ResolvedContext, cond_dim: usize) -> Result<BakeoffTargets> {
    let source = read_source_batch(&ctx.manifest, &ctx.root)?;
    if let Some(actual) = conditioning_width(&ctx.encoder.encode(&source)?)
        && actual != cond_dim
    {
        return Err(Error::shape(vec![cond_dim], vec![actual]));
    }

    let segmentation = ctx.spec.target_audio().segmentation();
    let mut item_batches = Vec::with_capacity(ctx.manifest.items().len());
    let mut conditions = Vec::with_capacity(ctx.manifest.items().len());
    for (item_index, item) in ctx.manifest.items().iter().enumerate() {
        let audio_path = item.audio_path().map(|p| p.join(&ctx.root)).ok_or_else(|| {
            Error::validation(format!(
                "item {} has no audio_path; the per-SNR arm scores against the reference target",
                item.id()
            ))
        })?;
        let reference = read_audio(&audio_path)?;
        let reference = helena_data::audio::resample(&reference, ctx.spec.sample_rate())?;
        let windows = helena_data::audio::segment(
            &reference,
            segmentation.window_seconds(),
            segmentation.overlap_seconds(),
        )?;
        if windows.is_empty() {
            return Err(Error::validation(format!(
                "item {} produced no full audio windows",
                item.id()
            )));
        }

        let single = SourceBatch::new(vec![source.items()[item_index].clone()]);
        let conditioning = ctx.encoder.encode(&single)?;
        let mut windowed_targets = Vec::with_capacity(windows.len());
        for window in &windows {
            windowed_targets.push(TrainBatch {
                conditioning: conditioning.clone(),
                target: ctx.codec.encode(window)?,
            });
        }
        item_batches.push(windowed_targets);
        conditions.push(conditioning);
    }

    Ok(BakeoffTargets {
        item_batches,
        conditions,
    })
}

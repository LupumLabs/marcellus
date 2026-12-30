use helena::{AudioDecoder, AudioEncoder, Error, Pcm, Result};

use crate::audio::read_audio;
use crate::commands::shared::ResolvedContext;

pub(super) fn codec_roundtrip_targets(ctx: &ResolvedContext) -> Result<Vec<Pcm>> {
    let mut targets = Vec::with_capacity(ctx.manifest.items().len());
    for item in ctx.manifest.items() {
        let audio_path = item
            .audio_path()
            .map(|p| p.join(&ctx.root))
            .ok_or_else(|| {
                Error::validation(format!(
                    "item {} has no audio_path; eval-baselines needs paired target audio",
                    item.id()
                ))
            })?;
        let target = read_audio(&audio_path)?;
        let target = helena_data::audio::resample(&target, ctx.spec.sample_rate())?;
        let latent = ctx.codec.encode(&target).map_err(|err| {
            Error::validation(format!(
                "item {} target audio cannot pass the configured codec round trip: {err}",
                item.id()
            ))
        })?;
        targets.push(ctx.codec.decode(&latent)?);
    }
    Ok(targets)
}

pub(super) fn target_audio_frame_counts(ctx: &ResolvedContext) -> Result<Vec<usize>> {
    let mut counts = Vec::with_capacity(ctx.manifest.items().len());
    for item in ctx.manifest.items() {
        let audio_path = item.audio_path().map(|p| p.join(&ctx.root)).ok_or_else(|| {
            Error::validation(format!(
                "item {} has no audio_path; rule-based sonification cannot align to target length",
                item.id()
            ))
        })?;
        let target = read_audio(&audio_path)?;
        counts.push(helena_data::audio::resample(&target, ctx.spec.sample_rate())?.frames());
    }
    Ok(counts)
}

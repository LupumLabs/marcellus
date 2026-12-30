use std::num::NonZeroUsize;
use std::path::Path;

use helena::eval::{WaveformQuality, noise_floor};
use helena::{Error, ManifestItem, Pcm, Result, SampleRate};

use crate::audio::read_audio;
use crate::reports::{EvaluatedItemReport, WaveformQualityReport};

use super::aggregate::{EvaluateAggregateAccumulator, EvaluatedFrameCounts};

pub(super) fn load_reference_audio(
    item: &ManifestItem,
    root: &Path,
    sample_rate: SampleRate,
) -> Result<Pcm> {
    let audio_path = item
        .audio_path()
        .map(|path| path.join(root))
        .ok_or_else(|| {
            Error::validation(format!(
                "item {} has no audio_path; evaluate scores against paired reference audio",
                item.id()
            ))
        })?;
    let reference = read_audio(&audio_path)?;
    helena_data::audio::resample(&reference, sample_rate)
}

pub(super) fn score_evaluated_item(
    item_id: &str,
    reference: &Pcm,
    generated: &Pcm,
    noise_window: NonZeroUsize,
    aggregate: &mut EvaluateAggregateAccumulator,
) -> Result<EvaluatedItemReport> {
    if reference.channels() != generated.channels() {
        return Err(Error::validation(format!(
            "item {item_id} reference has {} channels but the generator emits {}; \
             channel count must match to score",
            reference.channels(),
            generated.channels()
        )));
    }

    // `Pcm` owns shape and finiteness; the metric rejects empty clips.
    let generated_quality = WaveformQuality::measure(generated)?;
    let reference_quality = WaveformQuality::measure(reference)?;

    let generated_frames = generated.frames();
    let reference_frames = reference.frames();
    let frame_counts = EvaluatedFrameCounts::new(generated_frames, reference_frames)?;

    let window = NonZeroUsize::new(noise_window.get().min(generated_frames))
        .expect("generated clip has at least one frame");
    let floor = noise_floor(generated, window)?;

    // Score only the STFT windows that fit the common prefix; an absent set
    // yields no spectral term rather than failing the whole run.
    let spectral = aggregate.measure_spectral(reference, generated, frame_counts)?;
    aggregate.record_item(&generated_quality, frame_counts);

    Ok(EvaluatedItemReport {
        item_id: item_id.to_owned(),
        generated_frames,
        reference_frames,
        compared_frames: frame_counts.compared(),
        channels: generated.channels() as u16,
        generated: WaveformQualityReport::from(&generated_quality),
        reference: WaveformQualityReport::from(&reference_quality),
        noise_floor: floor,
        noise_window_frames: window.get(),
        spectral,
    })
}

#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::num::NonZeroUsize;

use helena::{Error, Manifest, Pcm, Result, SampleRate};
use helena_data::audio;

use crate::{TrainingBatchSource, WaveformBatch};

mod selection;

pub use selection::{WaveformBatchSelection, WaveformFrameRange, WaveformFrameRegions};
use selection::{select_eligible_waveform_window_order, select_waveform_window_order};

/// A decoded target waveform tagged with its manifest-order item index.
#[derive(Clone, Debug)]
pub struct TargetWaveform {
    pub item_index: usize,
    pub pcm: Pcm,
}

impl TargetWaveform {
    /// A decoded waveform for manifest item `item_index`.
    pub fn new(item_index: usize, pcm: Pcm) -> Self {
        Self { item_index, pcm }
    }
}

/// Windowing and model-shape constraints for VAE waveform batches.
///
/// Takes the window/overlap seconds directly rather than a core `Segmentation`: the
/// frame arithmetic it needs is exactly [`audio::SegmentFrames`], and taking the two
/// durations keeps this backend-free preparation decoupled from the config crate's
/// `Segmentation` typestate (the CLI passes `spec.segmentation().window_seconds()` /
/// `overlap_seconds()`).
#[derive(Clone, Copy, Debug)]
pub struct WaveformBatchConfig {
    sample_rate: SampleRate,
    window_seconds: f32,
    overlap_seconds: f32,
    total_stride: NonZeroUsize,
    min_samples: NonZeroUsize,
    segment_frames: audio::SegmentFrames,
}

impl WaveformBatchConfig {
    /// Validate the segmentation against the VAE's reconstruction constraints.
    ///
    /// `total_stride` is the encoder decimation product; every emitted clip must have a
    /// length divisible by it so the VAE reconstruction regains the target length.
    /// `min_samples` is the largest objective analysis window.
    pub fn new(
        sample_rate: SampleRate,
        window_seconds: f32,
        overlap_seconds: f32,
        total_stride: NonZeroUsize,
        min_samples: NonZeroUsize,
    ) -> Result<Self> {
        let segment_frames =
            audio::SegmentFrames::new(sample_rate, window_seconds, overlap_seconds)?;
        let window_frames = segment_frames.window_frames().get();
        if window_frames < min_samples.get() {
            return Err(Error::validation(format!(
                "VAE waveform window length {window_frames} is shorter than the objective's \
                 minimum signal length {}",
                min_samples.get()
            )));
        }
        if !window_frames.is_multiple_of(total_stride.get()) {
            return Err(Error::validation(format!(
                "VAE waveform window length {window_frames} must be a multiple of encoder \
                 total stride {}",
                total_stride.get()
            )));
        }

        Ok(Self {
            sample_rate,
            window_seconds,
            overlap_seconds,
            total_stride,
            min_samples,
            segment_frames,
        })
    }

    pub fn sample_rate(&self) -> SampleRate {
        self.sample_rate
    }

    /// Window length in seconds.
    pub fn window_seconds(&self) -> f32 {
        self.window_seconds
    }

    /// Overlap between consecutive windows, in seconds.
    pub fn overlap_seconds(&self) -> f32 {
        self.overlap_seconds
    }

    pub fn total_stride(&self) -> NonZeroUsize {
        self.total_stride
    }

    pub fn min_samples(&self) -> NonZeroUsize {
        self.min_samples
    }

    pub fn window_frames(&self) -> NonZeroUsize {
        self.segment_frames.window_frames()
    }

    pub fn hop_frames(&self) -> NonZeroUsize {
        self.segment_frames.hop_frames()
    }

    /// Number of full waveform windows this clip will emit after sample-rate
    /// normalization. Mirrors [`assemble_waveform_batches`] without allocating
    /// segmented clips, so CLI smoke caps can bound I/O before loading a whole
    /// manifest.
    pub fn window_count(&self, pcm: &Pcm) -> Result<usize> {
        let frames = audio::resampled_frame_count(pcm.frames(), pcm.rate(), self.sample_rate)?;
        let window_frames = self.segment_frames.window_frames().get();
        let hop = self.segment_frames.hop_frames().get();
        if frames < window_frames {
            Ok(0)
        } else {
            Ok(1 + (frames - window_frames) / hop)
        }
    }
}

/// Assemble self-supervised VAE batches from decoded paired target audio.
///
/// The caller owns file decoding; this boundary owns the deterministic, model-aware
/// transform: exact manifest coverage, manifest-order output, resampling to the VAE
/// sample rate, fixed segmentation, finite samples, and stride-aligned
/// [`WaveformBatch`] construction. Channel-count compatibility is owned by
/// [`crate::vae::VaeTrainer`], because it depends on the selected VAE config.
pub fn assemble_waveform_batches(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    waveforms: impl IntoIterator<Item = TargetWaveform>,
) -> Result<Vec<WaveformBatch>> {
    assemble_waveform_batches_selected(manifest, config, waveforms, WaveformBatchSelection::All)
}

/// Assemble self-supervised VAE batches with an explicit bounded-selection policy.
///
/// Bounded selection is round-robin by manifest item, then by that item's window order.
/// This keeps small evidence runs from collapsing onto the first long file while
/// preserving deterministic item/window coverage under a fixed cap.
pub fn assemble_waveform_batches_selected(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    waveforms: impl IntoIterator<Item = TargetWaveform>,
    selection: WaveformBatchSelection,
) -> Result<Vec<WaveformBatch>> {
    if !manifest.paired_audio() {
        return Err(Error::validation(
            "VAE waveform training requires a paired-audio manifest",
        ));
    }
    if manifest.sample_rate() != config.sample_rate {
        return Err(Error::validation(format!(
            "manifest sample_rate {} does not match VAE sample_rate {}",
            manifest.sample_rate().get(),
            config.sample_rate.get()
        )));
    }

    let mut by_item = vec![None; manifest.items().len()];
    for target in waveforms {
        if target.item_index >= manifest.items().len() {
            return Err(Error::validation(format!(
                "target waveform references item {} but manifest has {} item(s)",
                target.item_index,
                manifest.items().len()
            )));
        }
        if by_item[target.item_index].is_some() {
            return Err(Error::validation(format!(
                "duplicate target waveform for manifest item {}",
                target.item_index
            )));
        }
        by_item[target.item_index] = Some(target.pcm);
    }

    match selection {
        WaveformBatchSelection::All => assemble_all_waveform_batches(manifest, config, by_item),
        WaveformBatchSelection::Bounded(limit) => {
            assemble_bounded_waveform_batches(manifest, config, by_item, limit)
        }
    }
}

/// Assemble bounded batches whose complete sample support lies in eligible regions.
///
/// Region membership is decided in the resampled source timeline before any window is
/// materialized. A window crossing a region boundary is absent rather than truncated.
pub fn assemble_waveform_batches_in_regions(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    waveforms: impl IntoIterator<Item = TargetWaveform>,
    regions: &WaveformFrameRegions,
    limit: NonZeroUsize,
) -> Result<Vec<WaveformBatch>> {
    validate_waveform_inputs(manifest, config, regions.item_count())?;
    let by_item = waveforms_by_item(manifest, waveforms)?;
    let mut eligible_by_item = Vec::with_capacity(manifest.items().len());
    for (item_index, (item, pcm)) in manifest.items().iter().zip(&by_item).enumerate() {
        let pcm = pcm.as_ref().ok_or_else(|| {
            Error::validation(format!(
                "missing target waveform for manifest item {} ({})",
                item_index,
                item.id()
            ))
        })?;
        let frames = audio::resampled_frame_count(pcm.frames(), pcm.rate(), config.sample_rate)?;
        let ranges = regions
            .ranges_for_item(item_index)
            .expect("region item count was validated");
        if let Some(range) = ranges.iter().find(|range| range.end_frame() > frames) {
            return Err(Error::validation(format!(
                "waveform frame range end {} exceeds item {item_index} length {frames}",
                range.end_frame()
            )));
        }
        let window_frames = config.window_frames().get();
        let hop_frames = config.hop_frames().get();
        let window_count = config.window_count(pcm)?;
        let mut eligible = vec![Vec::new(); ranges.len()];
        for window_index in 0..window_count {
            let start_frame = window_index
                .checked_mul(hop_frames)
                .ok_or_else(|| Error::validation("VAE waveform window start overflows usize"))?;
            let end_frame = start_frame
                .checked_add(window_frames)
                .ok_or_else(|| Error::validation("VAE waveform window end overflows usize"))?;
            if let Some(region_index) = ranges
                .iter()
                .position(|range| range.contains(start_frame, end_frame))
            {
                eligible[region_index].push(window_index);
            }
        }
        if eligible.iter().all(Vec::is_empty) {
            return Err(Error::validation(format!(
                "item {item_index} ({}) has no full waveform window in its eligible regions",
                item.id()
            )));
        }
        eligible_by_item.push(eligible);
    }

    let window_order = select_eligible_waveform_window_order(&eligible_by_item, limit);
    materialize_selected_waveform_batches(config, &by_item, &window_order)
}

fn validate_waveform_inputs(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    region_items: usize,
) -> Result<()> {
    if !manifest.paired_audio() {
        return Err(Error::validation(
            "VAE waveform training requires a paired-audio manifest",
        ));
    }
    if manifest.sample_rate() != config.sample_rate {
        return Err(Error::validation(format!(
            "manifest sample_rate {} does not match VAE sample_rate {}",
            manifest.sample_rate().get(),
            config.sample_rate.get()
        )));
    }
    if region_items != manifest.items().len() {
        return Err(Error::validation(format!(
            "waveform frame regions describe {region_items} item(s), but the manifest has {}",
            manifest.items().len()
        )));
    }
    Ok(())
}

fn waveforms_by_item(
    manifest: &Manifest,
    waveforms: impl IntoIterator<Item = TargetWaveform>,
) -> Result<Vec<Option<Pcm>>> {
    let mut by_item = vec![None; manifest.items().len()];
    for target in waveforms {
        if target.item_index >= manifest.items().len() {
            return Err(Error::validation(format!(
                "target waveform references item {} but manifest has {} item(s)",
                target.item_index,
                manifest.items().len()
            )));
        }
        if by_item[target.item_index].is_some() {
            return Err(Error::validation(format!(
                "duplicate target waveform for manifest item {}",
                target.item_index
            )));
        }
        by_item[target.item_index] = Some(target.pcm);
    }
    Ok(by_item)
}

fn assemble_all_waveform_batches(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    by_item: Vec<Option<Pcm>>,
) -> Result<Vec<WaveformBatch>> {
    let mut batches_by_item = Vec::with_capacity(manifest.items().len());
    for (item_index, (item, pcm)) in manifest.items().iter().zip(by_item).enumerate() {
        let pcm = pcm.ok_or_else(|| {
            Error::validation(format!(
                "missing target waveform for manifest item {} ({})",
                item_index,
                item.id()
            ))
        })?;
        let pcm = audio::resample(&pcm, config.sample_rate)?;

        let windows = audio::segment(&pcm, config.window_seconds, config.overlap_seconds)?;
        if windows.is_empty() {
            return Err(Error::validation(format!(
                "item {} ({}) produced no full waveform windows",
                item_index,
                item.id()
            )));
        }

        let mut item_batches = Vec::with_capacity(windows.len());
        for (window_index, window) in windows.into_iter().enumerate() {
            validate_window_frames(window.frames(), config, item_index, window_index)?;
            let start_frame = window_index
                .checked_mul(config.hop_frames().get())
                .ok_or_else(|| Error::validation("VAE waveform window start overflows usize"))?;
            item_batches.push(waveform_batch_from_pcm(
                &window,
                item_index,
                window_index,
                start_frame,
            )?);
        }
        batches_by_item.push(item_batches);
    }
    Ok(batches_by_item.into_iter().flatten().collect())
}

fn assemble_bounded_waveform_batches(
    manifest: &Manifest,
    config: &WaveformBatchConfig,
    by_item: Vec<Option<Pcm>>,
    limit: NonZeroUsize,
) -> Result<Vec<WaveformBatch>> {
    let mut window_counts = Vec::with_capacity(manifest.items().len());
    for (item_index, (item, pcm)) in manifest.items().iter().zip(&by_item).enumerate() {
        let pcm = pcm.as_ref().ok_or_else(|| {
            Error::validation(format!(
                "missing target waveform for manifest item {} ({})",
                item_index,
                item.id()
            ))
        })?;
        let windows = config.window_count(pcm)?;
        if windows == 0 {
            return Err(Error::validation(format!(
                "item {} ({}) produced no full waveform windows",
                item_index,
                item.id()
            )));
        }
        window_counts.push(windows);
    }

    let window_order = select_waveform_window_order(&window_counts, limit);
    materialize_selected_waveform_batches(config, &by_item, &window_order)
}

fn materialize_selected_waveform_batches(
    config: &WaveformBatchConfig,
    by_item: &[Option<Pcm>],
    window_order: &[(usize, usize)],
) -> Result<Vec<WaveformBatch>> {
    let mut windows_by_item = vec![Vec::new(); by_item.len()];
    for &(item_index, window_index) in window_order {
        windows_by_item[item_index].push(window_index);
    }

    let mut batches_by_item = Vec::with_capacity(by_item.len());
    for (item_index, pcm) in by_item.iter().enumerate() {
        let pcm = pcm
            .as_ref()
            .expect("bounded window counts validated every item");
        let mut item_batches = Vec::with_capacity(windows_by_item[item_index].len());
        if !windows_by_item[item_index].is_empty() {
            let pcm = pcm_at_sample_rate(pcm, config.sample_rate)?;
            for &window_index in &windows_by_item[item_index] {
                item_batches.push(materialize_waveform_batch(
                    pcm.as_ref(),
                    config,
                    item_index,
                    window_index,
                )?);
            }
        }
        batches_by_item.push(item_batches);
    }

    let mut offsets = vec![0usize; by_item.len()];
    let mut selected = Vec::with_capacity(window_order.len());
    for &(item_index, _window_index) in window_order {
        let offset = offsets[item_index];
        selected.push(batches_by_item[item_index][offset].clone());
        offsets[item_index] += 1;
    }
    Ok(selected)
}

fn pcm_at_sample_rate(pcm: &Pcm, sample_rate: SampleRate) -> Result<Cow<'_, Pcm>> {
    if pcm.rate() == sample_rate {
        Ok(Cow::Borrowed(pcm))
    } else {
        Ok(Cow::Owned(audio::resample(pcm, sample_rate)?))
    }
}

fn materialize_waveform_batch(
    pcm: &Pcm,
    config: &WaveformBatchConfig,
    item_index: usize,
    window_index: usize,
) -> Result<WaveformBatch> {
    let channels = pcm.channels();
    let window_frames = config.segment_frames.window_frames().get();
    let hop = config.segment_frames.hop_frames().get();
    let start = window_index
        .checked_mul(hop)
        .ok_or_else(|| Error::validation("VAE waveform window start overflows usize"))?;
    let end_frame = start
        .checked_add(window_frames)
        .ok_or_else(|| Error::validation("VAE waveform window end overflows usize"))?;
    if end_frame > pcm.frames() {
        return Err(Error::validation(format!(
            "VAE waveform window {item_index:06}_{window_index:04} exceeds the waveform length"
        )));
    }
    let begin = start
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("VAE waveform sample offset overflows usize"))?;
    let end = end_frame
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("VAE waveform sample offset overflows usize"))?;
    let samples = &pcm.samples()[begin..end];
    validate_window_frames(window_frames, config, item_index, window_index)?;
    validate_finite(samples, item_index, window_index)?;
    Ok(
        WaveformBatch::new(channels as u16, samples.to_vec())?.with_source(
            TrainingBatchSource::waveform_window(item_index, window_index, start),
        ),
    )
}

fn waveform_batch_from_pcm(
    window: &Pcm,
    item_index: usize,
    window_index: usize,
    start_frame: usize,
) -> Result<WaveformBatch> {
    validate_finite(window.samples(), item_index, window_index)?;
    Ok(
        WaveformBatch::new(window.channels() as u16, window.samples().to_vec())?.with_source(
            TrainingBatchSource::waveform_window(item_index, window_index, start_frame),
        ),
    )
}

fn validate_window_frames(
    frames: usize,
    config: &WaveformBatchConfig,
    item_index: usize,
    window_index: usize,
) -> Result<()> {
    if frames < config.min_samples.get() {
        return Err(Error::validation(format!(
            "VAE waveform window {item_index:06}_{window_index:04} has {frames} \
             samples, shorter than minimum {}",
            config.min_samples.get()
        )));
    }
    if !frames.is_multiple_of(config.total_stride.get()) {
        return Err(Error::validation(format!(
            "VAE waveform window {item_index:06}_{window_index:04} has {frames} \
             samples, not a multiple of encoder total stride {}",
            config.total_stride.get()
        )));
    }
    Ok(())
}

fn validate_finite(samples: &[f32], item_index: usize, window_index: usize) -> Result<()> {
    if let Some(pos) = samples.iter().position(|x| !x.is_finite()) {
        return Err(Error::validation(format!(
            "VAE waveform window {item_index:06}_{window_index:04} contains a \
             non-finite sample at index {pos}"
        )));
    }
    Ok(())
}

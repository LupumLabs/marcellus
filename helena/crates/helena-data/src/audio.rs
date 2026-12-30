//! Audio preprocessing: segmentation and sample-rate normalization
//! (PRD §11.2, FR-010, FR-011).
//!
//! Both operations work on [`Pcm`]: rates are
//! [`SampleRate`]s (nonzero by construction), so the
//! degenerate zero-rate cases the previous `u32`-typed API had to guard against
//! are unrepresentable. The windowing and band-limited-sinc mathematics are
//! carried over unchanged; only the boundary types moved to the domain
//! vocabulary.

use std::{f64::consts::PI, num::NonZeroUsize};

use helena::{Error, Pcm, Result, SampleRate};

/// Sinc zero-crossings per side at unit cutoff: the kernel's quality-vs-cost
/// knob. Wider support sharpens the transition band at a higher per-output cost;
/// 16 lobes is a common high-quality default. The support widens further when
/// downsampling, since the cutoff drops to band-limit against aliasing.
const SINC_LOBES: f64 = 16.0;

/// Resource budget for one band-limited resample.
#[derive(Clone, Copy, Debug)]
pub struct ResampleBudget {
    maximum_output_samples: NonZeroUsize,
    maximum_kernel_taps: NonZeroUsize,
    maximum_weighted_samples: NonZeroUsize,
}

impl ResampleBudget {
    /// Construct a budget over output allocation, per-frame support, and total work.
    pub const fn new(
        maximum_output_samples: NonZeroUsize,
        maximum_kernel_taps: NonZeroUsize,
        maximum_weighted_samples: NonZeroUsize,
    ) -> Self {
        Self {
            maximum_output_samples,
            maximum_kernel_taps,
            maximum_weighted_samples,
        }
    }

    const fn unbounded() -> Self {
        Self::new(NonZeroUsize::MAX, NonZeroUsize::MAX, NonZeroUsize::MAX)
    }
}

/// Checked allocation and interpolation-work charge for one resample.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResampleWork {
    output_samples: usize,
    weighted_sample_bound: usize,
}

impl ResampleWork {
    /// Number of samples allocated for the normalized output.
    pub const fn output_samples(self) -> usize {
        self.output_samples
    }

    /// Upper bound on sample-weight applications during interpolation.
    pub const fn weighted_sample_bound(self) -> usize {
        self.weighted_sample_bound
    }
}

/// Frame counts implied by a segmentation request.
///
/// This is the single source of truth for converting `f32` duration knobs into
/// integer frame counts. Callers that preflight segmentation must use this type
/// rather than recomputing with a different floating-point precision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SegmentFrames {
    window_frames: NonZeroUsize,
    overlap_frames: usize,
    hop_frames: NonZeroUsize,
}

impl SegmentFrames {
    /// Convert seconds to frame counts and validate that each hop advances.
    ///
    /// The sample rate is a [`SampleRate`] (nonzero), so the only rejections
    /// left are a non-finite or negative duration, a window that rounds to zero
    /// frames, and an overlap that is not smaller than the window.
    pub fn new(sample_rate: SampleRate, window_seconds: f32, overlap_seconds: f32) -> Result<Self> {
        let window_frames = rounded_segment_frames(window_seconds, sample_rate, "window_seconds")?;
        let overlap_frames =
            rounded_segment_frames(overlap_seconds, sample_rate, "overlap_seconds")?;
        let window_frames = NonZeroUsize::new(window_frames)
            .ok_or_else(|| Error::validation("window_seconds is too small for the sample rate"))?;
        if overlap_frames >= window_frames.get() {
            return Err(Error::validation(
                "overlap_seconds must be smaller than window_seconds",
            ));
        }
        let hop_frames = NonZeroUsize::new(window_frames.get() - overlap_frames)
            .expect("overlap is smaller than the window");
        Ok(Self {
            window_frames,
            overlap_frames,
            hop_frames,
        })
    }

    /// Window length in frames (nonzero).
    pub fn window_frames(self) -> NonZeroUsize {
        self.window_frames
    }

    /// Overlap in frames (below the window).
    pub fn overlap_frames(self) -> usize {
        self.overlap_frames
    }

    /// Frames each window advances (nonzero).
    pub fn hop_frames(self) -> NonZeroUsize {
        self.hop_frames
    }
}

/// Split a clip into fixed-size training windows (PRD FR-011).
///
/// Windows of `window_seconds` advance by `window_seconds - overlap_seconds`.
/// Only full windows are emitted; a trailing partial window is dropped (callers
/// that need it should pad upstream). Returns [`Error::Validation`] if the
/// window is empty or the overlap is not smaller than the window.
pub fn segment(pcm: &Pcm, window_seconds: f32, overlap_seconds: f32) -> Result<Vec<Pcm>> {
    let channels = pcm.channels();

    let frames = SegmentFrames::new(pcm.rate(), window_seconds, overlap_seconds)?;
    let window_frames = frames.window_frames().get();
    let hop = frames.hop_frames().get();
    let total_frames = pcm.frames();
    let mut windows = Vec::new();
    let mut start = 0;
    while start + window_frames <= total_frames {
        let begin = start * channels;
        let end = (start + window_frames) * channels;
        windows.push(Pcm::new(
            pcm.rate(),
            pcm.layout(),
            pcm.samples()[begin..end].to_vec(),
        )?);
        start += hop;
    }
    Ok(windows)
}

/// Normalize a clip to `target` sample rate (PRD FR-010).
///
/// A no-op clone when the rate already matches (preserving the samples
/// bit-for-bit, NFR-012). Otherwise it resamples per channel by band-limited
/// interpolation: a Blackman-windowed sinc whose cutoff drops to the output
/// Nyquist when downsampling, so aliasing is suppressed rather than folded back.
/// Each output frame is a *normalized* kernel sum, so a constant signal (DC) is
/// preserved exactly and the kernel's edge roll-off introduces no gain drift.
/// Pure and deterministic in `(samples, rate, target)`.
///
/// Both rates are nonzero [`SampleRate`]s, so the resampling ratio is always
/// well-defined; the zero-rate rejections the old API carried are gone.
pub fn resample(pcm: &Pcm, target: SampleRate) -> Result<Pcm> {
    resample_bounded(pcm, target, ResampleBudget::unbounded())
}

/// Normalize a clip while enforcing allocation and interpolation-work limits.
pub fn resample_bounded(pcm: &Pcm, target: SampleRate, budget: ResampleBudget) -> Result<Pcm> {
    resample_bounded_with_work(pcm, target, budget).map(|(output, _)| output)
}

/// Normalize a clip and return the work charge checked before execution.
pub fn resample_bounded_with_work(
    pcm: &Pcm,
    target: SampleRate,
    budget: ResampleBudget,
) -> Result<(Pcm, ResampleWork)> {
    let plan = ResamplePlan::new(pcm, target, budget)?;
    let work = plan.work();
    if pcm.rate() == target {
        return Ok((pcm.clone(), work));
    }

    let channels = pcm.channels();
    let in_frames = pcm.frames();
    let ratio = plan.ratio;

    // Band-limit to the lower of the two Nyquists: unit cutoff when upsampling,
    // `ratio` (< 1) when downsampling. The support widens by `1 / cutoff` so the
    // stretched sinc still spans `SINC_LOBES` zero-crossings per side.
    let cutoff = plan.cutoff;
    let half_width = plan.half_width;

    let mut out = vec![0.0f32; plan.output_samples];
    // Reused across output frames; bounded by the kernel support, not the clip.
    let mut weights: Vec<(usize, f64)> = Vec::new();
    for m in 0..plan.output_frames {
        if in_frames == 0 {
            break;
        }
        // The source position (in input frames) this output frame samples.
        let center = m as f64 / ratio;
        let first = (center - half_width).ceil().max(0.0) as usize;
        let last = (center + half_width).floor().min((in_frames - 1) as f64) as usize;
        if first > last {
            continue;
        }

        weights.clear();
        let mut weight_sum = 0.0f64;
        for n in first..=last {
            let x = n as f64 - center;
            let w = cutoff * sinc(cutoff * x) * blackman(x, half_width);
            weights.push((n, w));
            weight_sum += w;
        }
        // Only when no source frame falls in the support (degenerate kernel);
        // the frame stays silent rather than dividing by zero.
        if weight_sum == 0.0 {
            continue;
        }
        for ch in 0..channels {
            let mut acc = 0.0f64;
            for &(n, w) in &weights {
                acc += w * pcm.samples()[n * channels + ch] as f64;
            }
            out[m * channels + ch] = (acc / weight_sum) as f32;
        }
    }

    Ok((Pcm::new(target, pcm.layout(), out)?, work))
}

struct ResamplePlan {
    output_frames: usize,
    output_samples: usize,
    ratio: f64,
    cutoff: f64,
    half_width: f64,
    weighted_sample_bound: usize,
}

impl ResamplePlan {
    fn new(pcm: &Pcm, target: SampleRate, budget: ResampleBudget) -> Result<Self> {
        let output_frames = resampled_frame_count(pcm.frames(), pcm.rate(), target)?;
        let output_samples = output_frames
            .checked_mul(pcm.channels())
            .ok_or_else(|| Error::validation("resampled output sample count overflows usize"))?;
        if output_samples > budget.maximum_output_samples.get() {
            return Err(Error::validation(format!(
                "resampled output needs {output_samples} samples; limit is {}",
                budget.maximum_output_samples
            )));
        }
        if pcm.rate() == target {
            return Ok(Self {
                output_frames,
                output_samples,
                ratio: 1.0,
                cutoff: 1.0,
                half_width: SINC_LOBES,
                weighted_sample_bound: 0,
            });
        }

        let ratio = f64::from(target.get()) / f64::from(pcm.rate().get());
        let cutoff = ratio.min(1.0);
        let half_width = SINC_LOBES / cutoff;
        let support = (2.0 * half_width).ceil() + 1.0;
        if !support.is_finite() || support > usize::MAX as f64 {
            return Err(Error::validation(
                "resampling kernel support overflows usize",
            ));
        }
        let kernel_taps = support as usize;
        if kernel_taps > budget.maximum_kernel_taps.get() {
            return Err(Error::validation(format!(
                "resampling kernel needs {kernel_taps} taps; limit is {}",
                budget.maximum_kernel_taps
            )));
        }
        let weighted_samples = output_frames
            .checked_mul(kernel_taps.min(pcm.frames()))
            .and_then(|value| value.checked_mul(pcm.channels().checked_add(1)?))
            .ok_or_else(|| Error::validation("resampling work count overflows usize"))?;
        if weighted_samples > budget.maximum_weighted_samples.get() {
            return Err(Error::validation(format!(
                "resampling needs at most {weighted_samples} weighted samples; limit is {}",
                budget.maximum_weighted_samples
            )));
        }
        Ok(Self {
            output_frames,
            output_samples,
            ratio,
            cutoff,
            half_width,
            weighted_sample_bound: weighted_samples,
        })
    }

    const fn work(&self) -> ResampleWork {
        ResampleWork {
            output_samples: self.output_samples,
            weighted_sample_bound: self.weighted_sample_bound,
        }
    }
}

/// Number of frames [`resample`] will emit for these rates.
///
/// Both rates are nonzero [`SampleRate`]s; the only failure left is an output
/// length that would overflow `usize` frames.
pub fn resampled_frame_count(
    in_frames: usize,
    source: SampleRate,
    target: SampleRate,
) -> Result<usize> {
    if source == target {
        return Ok(in_frames);
    }

    let ratio = f64::from(target.get()) / f64::from(source.get());
    let rounded = (in_frames as f64 * ratio).round();
    if !rounded.is_finite() || rounded >= ((usize::MAX as u128) + 1) as f64 {
        return Err(Error::validation(format!(
            "resampling {in_frames} frames from {source} to {target} overflows usize frames"
        )));
    }
    Ok(rounded as usize)
}

fn rounded_segment_frames(seconds: f32, sample_rate: SampleRate, field: &str) -> Result<usize> {
    if !seconds.is_finite() || seconds < 0.0 {
        return Err(Error::validation(format!(
            "{field} must be finite and non-negative, got {seconds}"
        )));
    }
    let rounded = (seconds * sample_rate.get() as f32).round();
    if !rounded.is_finite() || f64::from(rounded) >= ((usize::MAX as u128) + 1) as f64 {
        return Err(Error::validation(format!(
            "{field} at {sample_rate} overflows usize frames"
        )));
    }
    Ok(rounded as usize)
}

/// Normalized sinc, `sin(πx) / (πx)`, with the removable singularity at `0`.
fn sinc(x: f64) -> f64 {
    if x == 0.0 {
        1.0
    } else {
        let px = PI * x;
        px.sin() / px
    }
}

/// Blackman window over `[-half, half]`, peaking at `1.0` at the center and
/// tapering to `0` at the edges; `0` outside the support.
fn blackman(x: f64, half: f64) -> f64 {
    if x.abs() > half {
        return 0.0;
    }
    let t = (x / half + 1.0) / 2.0;
    0.42 - 0.5 * (2.0 * PI * t).cos() + 0.08 * (4.0 * PI * t).cos()
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::ChannelLayout;
    use proptest::prelude::*;

    fn rate(hz: u32) -> SampleRate {
        SampleRate::try_from(hz).unwrap()
    }

    fn pcm(rate_hz: u32, channels: u16, samples: Vec<f32>) -> Pcm {
        Pcm::new(
            rate(rate_hz),
            ChannelLayout::from_channels(channels as usize).unwrap(),
            samples,
        )
        .unwrap()
    }

    fn silence(rate_hz: u32, channels: u16, frames: usize) -> Pcm {
        Pcm::silence(
            rate(rate_hz),
            ChannelLayout::from_channels(channels as usize).unwrap(),
            frames,
        )
        .unwrap()
    }

    fn budget(output: usize, taps: usize, work: usize) -> ResampleBudget {
        ResampleBudget::new(
            NonZeroUsize::new(output).unwrap(),
            NonZeroUsize::new(taps).unwrap(),
            NonZeroUsize::new(work).unwrap(),
        )
    }

    #[test]
    fn segments_with_overlap() {
        // 10 frames, mono, 1 Hz: 4-frame windows, 2-frame overlap → hop 2.
        // Windows start at 0, 2, 4, 6 → four full windows.
        let wave = pcm(1, 1, (0..10).map(|i| i as f32).collect());
        let windows = segment(&wave, 4.0, 2.0).unwrap();
        assert_eq!(windows.len(), 4);
        assert_eq!(windows[0].samples(), [0.0, 1.0, 2.0, 3.0]);
        assert_eq!(windows[1].samples(), [2.0, 3.0, 4.0, 5.0]);
    }

    #[test]
    fn bounded_resample_rejects_kernel_support_before_allocation() {
        let wave = silence(u32::MAX, 1, 64);

        let error = resample_bounded(&wave, rate(1), budget(1_024, 4_096, 1_024)).unwrap_err();

        assert!(error.to_string().contains("kernel needs"));
    }

    #[test]
    fn bounded_resample_rejects_total_interpolation_work() {
        let wave = silence(8_000, 1, 100);

        let error = resample_bounded(&wave, rate(16_000), budget(1_024, 128, 100)).unwrap_err();

        assert!(error.to_string().contains("weighted samples"));
    }

    #[test]
    fn bounded_resample_charges_no_interpolation_work_at_the_same_rate() {
        let wave = silence(48_000, 2, 100);

        let (output, work) =
            resample_bounded_with_work(&wave, rate(48_000), budget(200, 1, 1)).unwrap();

        assert_eq!(output, wave);
        assert_eq!(work.output_samples(), 200);
        assert_eq!(work.weighted_sample_bound(), 0);
    }

    #[test]
    fn bounded_resample_reports_the_checked_work_charge() {
        let wave = silence(8_000, 1, 100);

        let (output, work) =
            resample_bounded_with_work(&wave, rate(16_000), budget(1_024, 128, 20_000)).unwrap();

        assert_eq!(output.samples().len(), 200);
        assert_eq!(work.output_samples(), 200);
        assert_eq!(work.weighted_sample_bound(), 13_200);
    }

    #[test]
    fn segment_frames_use_f32_duration_rounding() {
        let duration = 8.000937_f32;
        let frames = SegmentFrames::new(rate(8_000), duration, 0.0).unwrap();
        assert_eq!(frames.window_frames().get(), 64_008);

        let wave = silence(8_000, 1, 64_007);
        assert!(segment(&wave, duration, 0.0).unwrap().is_empty());
    }

    #[test]
    fn segment_rejects_negative_durations() {
        let wave = silence(8_000, 1, 8_000);
        assert!(matches!(
            segment(&wave, -1.0, 0.0),
            Err(Error::Validation(_))
        ));
        assert!(matches!(
            segment(&wave, 1.0, -0.5),
            Err(Error::Validation(_))
        ));
    }

    #[test]
    fn frame_count_helpers_reject_exact_power_of_two_usize_overflow() {
        // On 64-bit platforms `usize::MAX as f32` and `usize::MAX as f64` round up to 2^64
        // (18446744073709551616.0); exact 2^64 must return Err instead of saturating.
        let overflow_seconds = ((usize::MAX as u128) + 1) as f32;
        assert!(matches!(
            SegmentFrames::new(rate(1), overflow_seconds, 0.0),
            Err(Error::Validation(_))
        ));
        let half_limit = 1usize << (usize::BITS - 1);
        assert!(matches!(
            resampled_frame_count(half_limit, rate(1), rate(2)),
            Err(Error::Validation(_))
        ));
    }

    #[test]
    fn rejects_overlap_ge_window() {
        let wave = silence(1, 1, 10);
        assert!(segment(&wave, 4.0, 4.0).is_err());
    }

    #[test]
    fn resample_is_noop_when_rate_matches() {
        let wave = silence(44_100, 1, 8);
        assert_eq!(resample(&wave, rate(44_100)).unwrap(), wave);
    }

    #[test]
    fn resample_output_length_tracks_the_rate_ratio() {
        let wave = silence(8_000, 1, 100);
        // Upsample 2x → ~200 frames; downsample to a quarter → ~25 frames.
        assert_eq!(resample(&wave, rate(16_000)).unwrap().frames(), 200);
        assert_eq!(resample(&wave, rate(2_000)).unwrap().frames(), 25);
        // Metadata follows the request; samples stay frame-aligned.
        let up = resample(&wave, rate(16_000)).unwrap();
        assert_eq!(up.rate(), rate(16_000));
        assert_eq!(up.channels(), 1);
        assert_eq!(up.samples().len(), up.frames());
    }

    #[test]
    fn resample_preserves_a_constant_signal() {
        // A DC waveform is a weighted average of one value, so the normalized
        // kernel reproduces it exactly at every output frame, edges included.
        let wave = pcm(8_000, 1, vec![0.5; 64]);
        let down = resample(&wave, rate(6_000)).unwrap();
        for &s in down.samples() {
            assert!((s - 0.5).abs() < 1e-5, "got {s}");
        }
    }

    #[test]
    fn resample_keeps_channels_independent() {
        // Two constant channels with distinct values must not bleed together.
        let frames = 48;
        let mut samples = Vec::with_capacity(frames * 2);
        for _ in 0..frames {
            samples.push(-0.25);
            samples.push(0.75);
        }
        let wave = pcm(8_000, 2, samples);
        let out = resample(&wave, rate(11_025)).unwrap();
        assert_eq!(out.channels(), 2);
        for frame in out.samples().as_chunks::<2>().0 {
            assert!((frame[0] + 0.25).abs() < 1e-5, "left {}", frame[0]);
            assert!((frame[1] - 0.75).abs() < 1e-5, "right {}", frame[1]);
        }
    }

    #[test]
    fn resample_preserves_a_low_frequency_tone() {
        // A tone well below the cutoff must survive interpolation, not be
        // smoothed away: upsampling 2x keeps its peak amplitude at interior
        // frames (away from the kernel's edge roll-off).
        let src = 8_000u32;
        let freq = 200.0f64; // 1/20 of the source Nyquist
        let in_frames = 400;
        let samples: Vec<f32> = (0..in_frames)
            .map(|n| (2.0 * PI * freq * n as f64 / src as f64).sin() as f32)
            .collect();
        let wave = pcm(src, 1, samples);

        let out = resample(&wave, rate(16_000)).unwrap();
        let interior = &out.samples()[64..out.samples().len() - 64];
        let peak = interior.iter().fold(0.0f32, |m, &s| m.max(s.abs()));
        assert!(peak > 0.95, "tone amplitude collapsed to {peak}");
    }

    proptest! {
        #[test]
        fn resample_length_matches_round_of_ratio(
            in_frames in 1usize..256,
            src in 4_000u32..48_000,
            target in 4_000u32..48_000,
        ) {
            let wave = silence(src, 1, in_frames);
            let out = resample(&wave, rate(target)).unwrap();
            let expected = resampled_frame_count(in_frames, rate(src), rate(target)).unwrap();
            prop_assert_eq!(out.frames(), expected);
            prop_assert_eq!(out.rate(), rate(target));
        }

        #[test]
        fn resample_preserves_dc(
            value in -1.0f32..1.0,
            in_frames in 8usize..128,
            src in 8_000u32..48_000,
            target in 8_000u32..48_000,
        ) {
            let wave = pcm(src, 1, vec![value; in_frames]);
            let out = resample(&wave, rate(target)).unwrap();
            // Interior frames see a full kernel; the normalized sum is exactly
            // the constant (every output frame here, since the kernel always
            // overlaps the constant signal).
            for &s in out.samples() {
                prop_assert!((s - value).abs() < 1e-4, "got {} want {}", s, value);
            }
        }
    }
}

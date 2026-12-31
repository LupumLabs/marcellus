//! OOD-KL probe-audio windowing (absorbed from the CLI, PRD §16).
//!
//! The out-of-domain KL diagnostic samples fixed-length, encoder-stride-aligned
//! windows from each probe clip so its encoder-KL statistic is length-invariant
//! and bounded per file. This logic previously lived in the CLI's
//! `synth_acceptance` command; the refoundation brings the domain reduction home
//! to `helena-infer` (the CLI keeps only argument parsing). Everything operates
//! on [`Pcm`], whose finiteness and whole-frame invariants replace the CLI's
//! per-sample re-scans.

use std::num::NonZeroUsize;

use helena::{ChannelLayout, Error, Pcm, Result, SampleRate};

/// Default OOD-KL window size, in encoder strides, when none is configured.
pub const DEFAULT_OOD_KL_WINDOW_STRIDES: usize = 32;
/// Default cap on windows sampled per probe file.
pub const DEFAULT_OOD_KL_MAX_WINDOWS_PER_FILE: usize = 4;

/// The audio shape a trained VAE expects for probe clips: its sample rate,
/// channel layout, and encoder total stride (the window-alignment quantum).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeAudioSpec {
    /// Sample rate the VAE was trained at.
    pub sample_rate: SampleRate,
    /// Channel layout the VAE encodes.
    pub layout: ChannelLayout,
    /// Encoder total stride — the frame quantum every analysis window aligns to.
    pub encoder_stride: NonZeroUsize,
}

/// A validated OOD-KL windowing policy: a stride-aligned window length and a
/// per-file window cap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OodKlWindowPolicy {
    /// Window length in audio frames; a whole multiple of the encoder stride.
    pub window_frames: NonZeroUsize,
    /// Maximum windows sampled from one probe file.
    pub max_windows_per_file: NonZeroUsize,
}

impl OodKlWindowPolicy {
    /// Build a windowing policy.
    ///
    /// `window_seconds`, if given, is converted to frames at `sample_rate` and
    /// floored to a whole number of `encoder_stride` frames (an unaligned window
    /// would split a stride period and desync the encoder's downsample grid); a
    /// window shorter than one stride is rejected. Absent, the window defaults to
    /// [`DEFAULT_OOD_KL_WINDOW_STRIDES`] strides. `max_windows_per_file` must be
    /// at least one.
    pub fn new(
        window_seconds: Option<f64>,
        max_windows_per_file: usize,
        sample_rate: SampleRate,
        encoder_stride: NonZeroUsize,
    ) -> Result<Self> {
        let max_windows_per_file = NonZeroUsize::new(max_windows_per_file)
            .ok_or_else(|| Error::validation("ood_kl.max_windows_per_file must be at least 1"))?;
        let stride = encoder_stride.get();
        let rate = sample_rate.get();
        let window_frames = match window_seconds {
            Some(window_seconds) => {
                if !window_seconds.is_finite() || window_seconds <= 0.0 {
                    return Err(Error::validation(format!(
                        "ood_kl.window_seconds must be finite and positive, got {window_seconds}"
                    )));
                }
                const USIZE_UPPER_BOUND: f64 = ((usize::MAX as u128) + 1) as f64;
                let frames = window_seconds * f64::from(rate);
                let rounded = frames.round();
                if !rounded.is_finite() || rounded >= USIZE_UPPER_BOUND {
                    return Err(Error::validation(format!(
                        "ood_kl.window_seconds {window_seconds} overflows a frame count at \
                         sample_rate {rate}"
                    )));
                }
                let rounded = rounded as usize;
                let aligned = rounded - rounded % stride;
                NonZeroUsize::new(aligned).ok_or_else(|| {
                    Error::validation(format!(
                        "ood_kl.window_seconds {window_seconds} yields fewer than one encoder \
                         stride ({stride} frame(s)) at sample_rate {rate}"
                    ))
                })?
            }
            None => {
                let frames = stride
                    .checked_mul(DEFAULT_OOD_KL_WINDOW_STRIDES)
                    .ok_or_else(|| {
                        Error::validation("default OOD-KL window size overflows usize")
                    })?;
                NonZeroUsize::new(frames).expect("positive stride times positive window strides")
            }
        };
        Ok(Self {
            window_frames,
            max_windows_per_file,
        })
    }
}

/// A probe clip normalized to a VAE's shape: rate/layout checked, and truncated
/// to a whole number of encoder strides.
#[derive(Clone, Debug)]
pub struct NormalizedProbeAudio {
    /// The stride-aligned clip.
    pub pcm: Pcm,
    /// Original frame count before truncation.
    pub original_frames: usize,
    /// Frames dropped from the tail to reach stride alignment.
    pub dropped_trailing_frames: usize,
}

/// A probe clip sliced into OOD-KL analysis windows.
#[derive(Clone, Debug)]
pub struct WindowedProbeAudio {
    /// The sampled analysis windows.
    pub windows: Vec<Pcm>,
    /// Original frame count of the source clip.
    pub original_frames: usize,
    /// Stride-aligned analysis-region frame count.
    pub analysis_frames: usize,
    /// Frames dropped from the tail during normalization.
    pub dropped_trailing_frames: usize,
    /// Frames covered by the sampled windows.
    pub sampled_frames: usize,
    /// Analysis frames left unsampled by the window cap.
    pub unsampled_analysis_frames: usize,
}

/// Check a probe clip's rate/layout against `spec` and truncate it to a whole
/// number of encoder strides.
///
/// Returns [`Error::Validation`] on a rate or layout mismatch, or if the clip is
/// shorter than one encoder stride. Finiteness is the [`Pcm`] invariant, so the
/// CLI's per-sample NaN scan is gone.
pub fn normalize_probe_audio(pcm: Pcm, spec: ProbeAudioSpec) -> Result<NormalizedProbeAudio> {
    if pcm.rate() != spec.sample_rate {
        return Err(Error::validation(format!(
            "probe audio sample rate {} does not match VAE sample rate {}",
            pcm.rate(),
            spec.sample_rate
        )));
    }
    if pcm.layout() != spec.layout {
        return Err(Error::validation(format!(
            "probe audio layout {} does not match VAE layout {}",
            pcm.layout(),
            spec.layout
        )));
    }

    let original_frames = pcm.frames();
    let stride = spec.encoder_stride.get();
    let analysis_frames = original_frames - original_frames % stride;
    if analysis_frames == 0 {
        return Err(Error::validation(format!(
            "probe audio has {original_frames} frame(s), fewer than VAE encoder stride {stride}"
        )));
    }
    let dropped_trailing_frames = original_frames - analysis_frames;
    let pcm = if dropped_trailing_frames == 0 {
        pcm
    } else {
        slice_pcm(&pcm, 0, analysis_frames)?
    };
    Ok(NormalizedProbeAudio {
        pcm,
        original_frames,
        dropped_trailing_frames,
    })
}

/// Slice a normalized clip into bounded, stride-aligned OOD-KL windows.
pub fn window_probe_audio(
    normalized: NormalizedProbeAudio,
    policy: OodKlWindowPolicy,
) -> Result<WindowedProbeAudio> {
    let analysis_frames = normalized.pcm.frames();
    let window_frames = policy.window_frames.get().min(analysis_frames);
    let candidate_windows = analysis_frames / window_frames;
    let selected_windows = candidate_windows.min(policy.max_windows_per_file.get());
    let starts = selected_window_starts(candidate_windows, selected_windows, window_frames);

    let sampled_frames = selected_windows
        .checked_mul(window_frames)
        .ok_or_else(|| Error::validation("OOD-KL sampled frame count overflows usize"))?;
    let unsampled_analysis_frames = analysis_frames - sampled_frames;
    let windows = if selected_windows == 1 && window_frames == analysis_frames {
        vec![normalized.pcm]
    } else {
        starts
            .into_iter()
            .map(|start| slice_pcm(&normalized.pcm, start, window_frames))
            .collect::<Result<Vec<_>>>()?
    };

    Ok(WindowedProbeAudio {
        windows,
        original_frames: normalized.original_frames,
        analysis_frames,
        dropped_trailing_frames: normalized.dropped_trailing_frames,
        sampled_frames,
        unsampled_analysis_frames,
    })
}

/// Evenly spread `selected_windows` window start frames over `candidate_windows`
/// slots, so the sampled windows cover the clip rather than clustering at the
/// front.
pub fn selected_window_starts(
    candidate_windows: usize,
    selected_windows: usize,
    window_frames: usize,
) -> Vec<usize> {
    debug_assert!(selected_windows > 0);
    debug_assert!(selected_windows <= candidate_windows);
    if selected_windows == candidate_windows {
        return (0..selected_windows)
            .map(|window| window * window_frames)
            .collect();
    }
    if selected_windows == 1 {
        return vec![0];
    }
    let span = candidate_windows - 1;
    let denom = selected_windows - 1;
    (0..selected_windows)
        .map(|index| (index * span / denom) * window_frames)
        .collect()
}

/// Copy `frames` audio frames of `pcm` starting at `start_frame` into a new
/// clip, preserving rate and layout.
pub fn slice_pcm(pcm: &Pcm, start_frame: usize, frames: usize) -> Result<Pcm> {
    let channels = pcm.channels();
    let start = start_frame
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("pcm slice start overflows usize"))?;
    let len = frames
        .checked_mul(channels)
        .ok_or_else(|| Error::validation("pcm slice length overflows usize"))?;
    let end = start
        .checked_add(len)
        .ok_or_else(|| Error::validation("pcm slice end overflows usize"))?;
    let samples = pcm.samples()[start..end].to_vec();
    Pcm::new(pcm.rate(), pcm.layout(), samples)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn rate(hz: u32) -> SampleRate {
        SampleRate::try_from(hz).unwrap()
    }

    fn mono(frames: usize) -> Pcm {
        Pcm::new(rate(8), ChannelLayout::Mono, vec![0.0; frames]).unwrap()
    }

    proptest! {
        #[test]
        fn window_policy_aligns_to_encoder_stride(
            sample_rate in 1u32..96_000,
            stride in 1usize..256,
            window_seconds in 0.001f64..5.0,
            max_windows in 1usize..128,
        ) {
            let policy = OodKlWindowPolicy::new(
                Some(window_seconds),
                max_windows,
                rate(sample_rate),
                NonZeroUsize::new(stride).unwrap(),
            );
            let rounded = (window_seconds * f64::from(sample_rate)).round() as usize;
            let aligned = rounded - rounded % stride;

            if aligned == 0 {
                prop_assert!(policy.is_err());
            } else {
                let policy = policy.unwrap();
                prop_assert_eq!(policy.window_frames.get(), aligned);
                prop_assert_eq!(policy.window_frames.get() % stride, 0);
                prop_assert_eq!(policy.max_windows_per_file.get(), max_windows);
            }
        }

        #[test]
        fn default_window_policy_scales_with_encoder_stride(
            stride in 1usize..256,
            max_windows in 1usize..128,
        ) {
            let policy = OodKlWindowPolicy::new(
                None,
                max_windows,
                rate(48_000),
                NonZeroUsize::new(stride).unwrap(),
            )
            .unwrap();

            prop_assert_eq!(policy.window_frames.get(), stride * DEFAULT_OOD_KL_WINDOW_STRIDES);
            prop_assert_eq!(policy.max_windows_per_file.get(), max_windows);
        }

        #[test]
        fn normalization_preserves_stride_alignment(
            frames in 1usize..512,
            stride in 1usize..64,
        ) {
            let spec = ProbeAudioSpec {
                sample_rate: rate(8),
                layout: ChannelLayout::Mono,
                encoder_stride: NonZeroUsize::new(stride).unwrap(),
            };
            let normalized = normalize_probe_audio(mono(frames), spec);
            let analysis_frames = frames - frames % stride;

            if analysis_frames == 0 {
                prop_assert!(normalized.is_err());
            } else {
                let normalized = normalized.unwrap();
                prop_assert_eq!(normalized.original_frames, frames);
                prop_assert_eq!(normalized.pcm.frames(), analysis_frames);
                prop_assert_eq!(normalized.pcm.frames() % stride, 0);
                prop_assert_eq!(normalized.dropped_trailing_frames, frames - analysis_frames);
            }
        }

        #[test]
        fn windowing_emits_bounded_stride_aligned_windows(
            stride in 1usize..64,
            units in 1usize..256,
            window_units in 1usize..64,
            max_windows in 1usize..32,
        ) {
            let frames = stride * units;
            let window_frames = stride * window_units;
            let normalized = NormalizedProbeAudio {
                pcm: mono(frames),
                original_frames: frames,
                dropped_trailing_frames: 0,
            };
            let policy = OodKlWindowPolicy {
                window_frames: NonZeroUsize::new(window_frames).unwrap(),
                max_windows_per_file: NonZeroUsize::new(max_windows).unwrap(),
            };

            let windowed = window_probe_audio(normalized, policy).unwrap();
            prop_assert!(!windowed.windows.is_empty());
            prop_assert!(windowed.windows.len() <= max_windows);
            prop_assert_eq!(
                windowed.sampled_frames + windowed.unsampled_analysis_frames,
                frames
            );
            for window in &windowed.windows {
                prop_assert!(window.frames() > 0);
                prop_assert_eq!(window.frames() % stride, 0);
                prop_assert!(window.frames() <= window_frames || frames < window_frames);
            }
        }
    }

    #[test]
    fn slice_pcm_copies_the_requested_span() {
        let pcm = Pcm::new(
            rate(8),
            ChannelLayout::Stereo,
            (0..8).map(|i| i as f32).collect(),
        )
        .unwrap();
        // Frame 1..3 of stereo: interleaved samples [2,3,4,5].
        let sliced = slice_pcm(&pcm, 1, 2).unwrap();
        assert_eq!(sliced.samples(), &[2.0, 3.0, 4.0, 5.0]);
        assert_eq!(sliced.layout(), ChannelLayout::Stereo);
    }

    #[test]
    fn window_policy_rejects_exact_power_of_two_usize_overflow() {
        let upper = ((usize::MAX as u128) + 1) as f64;
        let err = OodKlWindowPolicy::new(
            Some(upper / 16_000.0),
            1,
            rate(16_000),
            NonZeroUsize::new(1).unwrap(),
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("overflows a frame count"),
            "unexpected error: {err}"
        );
    }
}

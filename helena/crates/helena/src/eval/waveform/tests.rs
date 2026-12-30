use super::*;
use crate::{ChannelLayout, SampleRate};
use proptest::prelude::*;

fn rate(hz: u32) -> SampleRate {
    SampleRate::try_from(hz).unwrap()
}

/// Build a mono clip at `hz`, panicking on the (test-controlled) invariants.
fn mono(hz: u32, samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(hz), ChannelLayout::Mono, samples).unwrap()
}

/// Build a stereo clip at `hz`.
fn stereo(hz: u32, samples: Vec<f32>) -> Pcm {
    Pcm::new(rate(hz), ChannelLayout::Stereo, samples).unwrap()
}

fn window(n: usize) -> NonZeroUsize {
    NonZeroUsize::new(n).expect("test window is non-zero")
}

#[test]
fn quality_of_clean_clip() {
    let w = mono(16_000, vec![0.5, -0.5, 0.5, -0.5]);
    let q = WaveformQuality::measure(&w).unwrap();
    assert_eq!(q.clipping_rate(), 0.0);
    assert_eq!(q.peak(), 0.5);
    assert!((q.rms() - 0.5).abs() < 1e-6);
    assert_eq!(q.dc_offset_rms(), 0.0);
    assert_eq!(q.crest_factor(), Some(1.0));
    assert_eq!(q.zero_crossing_rate(), Some(1.0));
    assert_eq!(q.normalized_first_difference_rms(), Some(2.0));
}

#[test]
fn quality_keeps_opposite_stereo_dc_offsets_visible() {
    let w = stereo(16_000, vec![0.25, -0.25, 0.25, -0.25]);
    let q = WaveformQuality::measure(&w).unwrap();

    assert!((q.dc_offset_rms() - 0.25).abs() < 1e-6);
    assert_eq!(q.zero_crossing_rate(), Some(0.0));
    assert_eq!(q.normalized_first_difference_rms(), None);
}

#[test]
fn quality_marks_undefined_temporal_statistics() {
    let one_frame = WaveformQuality::measure(&stereo(16_000, vec![0.5, -0.5])).unwrap();
    assert_eq!(one_frame.crest_factor(), Some(1.0));
    assert_eq!(one_frame.zero_crossing_rate(), None);
    assert_eq!(one_frame.normalized_first_difference_rms(), None);

    let silence = WaveformQuality::measure(&mono(16_000, vec![0.0, 0.0])).unwrap();
    assert_eq!(silence.crest_factor(), None);
    assert_eq!(silence.zero_crossing_rate(), Some(0.0));
    assert_eq!(silence.normalized_first_difference_rms(), None);
}

#[test]
fn zero_crossing_rate_matches_the_non_negative_zero_convention() {
    let rising = WaveformQuality::measure(&mono(16_000, vec![-1.0, 0.0, 1.0])).unwrap();
    let falling = WaveformQuality::measure(&mono(16_000, vec![1.0, 0.0, -1.0])).unwrap();
    let positive_touch =
        WaveformQuality::measure(&mono(16_000, vec![1.0, 0.0, 1.0, -2.0])).unwrap();
    let negative_touch =
        WaveformQuality::measure(&mono(16_000, vec![-1.0, 0.0, -1.0, 2.0])).unwrap();

    assert_eq!(rising.zero_crossing_rate(), Some(0.5));
    assert_eq!(falling.zero_crossing_rate(), Some(0.5));
    assert!((positive_touch.zero_crossing_rate().unwrap() - 1.0 / 3.0).abs() < 1e-6);
    assert_eq!(negative_touch.zero_crossing_rate(), Some(1.0));
}

#[test]
fn zero_crossing_rate_canonicalizes_signed_zero() {
    let quality = WaveformQuality::measure(&mono(16_000, vec![-0.0, 0.0, -0.0])).unwrap();

    assert_eq!(quality.zero_crossing_rate(), Some(0.0));
    assert_eq!(quality.normalized_first_difference_rms(), None);
}

#[test]
fn clipping_rate_counts_full_scale_samples() {
    let w = mono(16_000, vec![1.0, 0.2, -1.5, -0.1]);
    let q = WaveformQuality::measure(&w).unwrap();
    assert_eq!(q.clipping_rate(), 0.5);
    assert_eq!(q.peak(), 1.5);
}

#[test]
fn quality_rejects_empty_clip() {
    // Zero channels, partial frames, and non-finite samples are now
    // unrepresentable: `Pcm::new` rejects them at construction, so those
    // former measurement rejections have no `Pcm` to test. An empty clip is
    // still representable (a zero-frame silence), and quality is undefined on
    // it, so that precondition remains a measurement-time check.
    assert!(WaveformQuality::measure(&mono(16_000, vec![])).is_err());
}

#[test]
fn noise_floor_is_quietest_window() {
    let w = mono(16_000, vec![1.0, 0.0, 0.0, 0.0]);
    assert_eq!(noise_floor(&w, window(1)).unwrap(), 0.0);
    assert!((noise_floor(&w, window(4)).unwrap() - 0.5).abs() < 1e-6);
}

#[test]
fn noise_floor_respects_frame_interleaving() {
    let w = stereo(16_000, vec![1.0, -1.0, 0.0, 0.0]);
    assert_eq!(noise_floor(&w, window(1)).unwrap(), 0.0);
}

#[test]
fn noise_floor_rejects_oversized_window() {
    let w = mono(16_000, vec![0.1, 0.2]);
    assert!(noise_floor(&w, window(3)).is_err());
}

#[test]
fn signal_preservation_scores_identical_clip() {
    let samples = pseudo_signal(512);
    let reference = mono(48_000, samples.clone());
    let candidate = mono(48_000, samples);

    let signal = SignalPreservation::measure(&reference, &candidate).unwrap();

    assert!(signal.zero_lag_correlation() > 0.999_999);
    assert!(signal.max_abs_correlation() > 0.999_999);
    assert_eq!(signal.max_abs_correlation_lag_frames(), 0);
    assert_eq!(signal.scale_invariant_snr_db(), Some(SI_SNR_DB_CAP));
}

#[test]
fn signal_preservation_flags_equal_energy_orthogonal_noise() {
    let reference = mono(48_000, vec![1.0, -1.0, 1.0, -1.0]);
    let candidate = mono(48_000, vec![1.0, 1.0, -1.0, -1.0]);

    let signal =
        SignalPreservation::measure_with_max_lag_frames(&reference, &candidate, 0).unwrap();

    assert!(signal.zero_lag_correlation().abs() < 1e-12);
    assert!(signal.max_abs_correlation() < 1e-12);
    assert_eq!(signal.scale_invariant_snr_db(), Some(-SI_SNR_DB_CAP));
}

#[test]
fn signal_preservation_finds_small_lagged_matches() {
    let samples = pseudo_signal(1024);
    let mut delayed = vec![0.0; 3];
    delayed.extend(samples.iter().take(samples.len() - 3));
    let reference = mono(48_000, samples);
    let candidate = mono(48_000, delayed);

    let signal =
        SignalPreservation::measure_with_max_lag_frames(&reference, &candidate, 8).unwrap();

    assert!(signal.max_abs_correlation() > 0.999_999);
    assert_eq!(signal.max_abs_correlation_lag_frames(), -3);
}

#[test]
fn signal_preservation_rejects_mismatched_pairs() {
    let reference = mono(48_000, vec![0.0, 1.0]);
    let candidate = mono(44_100, vec![0.0, 1.0]);

    assert!(SignalPreservation::measure(&reference, &candidate).is_err());
}

fn pseudo_signal(len: usize) -> Vec<f32> {
    let mut state = 0xC0FFEEu32;
    (0..len)
        .map(|_| {
            state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            (((state >> 8) as f32 / 16_777_215.0) * 2.0 - 1.0) * 0.25
        })
        .collect()
}

proptest! {
    #[test]
    fn quality_invariants(samples in proptest::collection::vec(-2.0f32..2.0, 1..64)) {
        let w = mono(16_000, samples);
        let q = WaveformQuality::measure(&w).unwrap();
        prop_assert!(q.rms() <= q.peak() + 1e-6);
        prop_assert!((0.0..=1.0).contains(&q.clipping_rate()));
        prop_assert!(q.dc_offset_rms() <= q.rms() + 1e-6);
        if let Some(crest_factor) = q.crest_factor() {
            prop_assert!(crest_factor >= 1.0 - 1e-6);
        }
        if let Some(zero_crossing_rate) = q.zero_crossing_rate() {
            prop_assert!((0.0..=1.0).contains(&zero_crossing_rate));
        }
        if let Some(first_difference_rms) = q.normalized_first_difference_rms() {
            prop_assert!(first_difference_rms.is_finite());
            prop_assert!(first_difference_rms >= 0.0);
        }
    }

    #[test]
    fn noise_floor_at_most_rms(samples in proptest::collection::vec(-2.0f32..2.0, 1..64)) {
        let w = mono(16_000, samples);
        let rms = WaveformQuality::measure(&w).unwrap().rms();
        let floor = noise_floor(&w, window(1)).unwrap();
        prop_assert!(floor <= rms + 1e-6, "floor {floor} vs rms {rms}");
    }

    #[test]
    fn signal_correlations_stay_bounded(
        reference in proptest::collection::vec(-2.0f32..2.0, 1..64),
        candidate in proptest::collection::vec(-2.0f32..2.0, 1..64),
    ) {
        let len = reference.len().min(candidate.len());
        let reference = mono(16_000, reference[..len].to_vec());
        let candidate = mono(16_000, candidate[..len].to_vec());
        let signal = SignalPreservation::measure_with_max_lag_frames(
            &reference,
            &candidate,
            0,
        )
        .unwrap();
        prop_assert!((-1.0..=1.0).contains(&signal.zero_lag_correlation()));
        prop_assert!((0.0..=1.0).contains(&signal.max_abs_correlation()));
        if let Some(si_snr) = signal.scale_invariant_snr_db() {
            prop_assert!((-SI_SNR_DB_CAP..=SI_SNR_DB_CAP).contains(&si_snr));
        }
    }
}

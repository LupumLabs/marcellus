use approx::assert_abs_diff_eq;
use proptest::prelude::*;

use super::*;

#[test]
fn analysis_orders_bands_by_sequency() {
    let impulses = [
        ([1.0, 1.0, 1.0, 1.0], HaarBand::Low),
        ([1.0, 1.0, -1.0, -1.0], HaarBand::LowMid),
        ([1.0, -1.0, -1.0, 1.0], HaarBand::HighMid),
        ([1.0, -1.0, 1.0, -1.0], HaarBand::High),
    ];
    for (samples, expected_band) in impulses {
        let frame = HaarFilterbank::analyze_frame(samples);
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            let expected = if band == expected_band { 2.0 } else { 0.0 };
            assert_eq!(frame.coefficient(band), expected);
        }
    }
}

#[test]
fn empty_signal_has_no_frames_or_tail() {
    let bands = HaarFilterbank::analyze(&[]);
    assert_eq!(bands.original_len(), 0);
    assert_eq!(bands.frames(), 0);
    assert!(HaarFilterbank::synthesize(&bands).is_empty());

    let tail = HaarAnalyzer::new().finish();
    assert_eq!(tail.frame(), None);
    assert_eq!(tail.valid_samples(), 0);
}

#[test]
fn validates_every_band_length() {
    let mut bands = std::array::from_fn(|_| vec![0.0; 2]);
    bands[2].pop();
    assert_eq!(
        HaarBands::new(8, bands),
        Err(DspError::SubbandLengthMismatch {
            band: 2,
            expected: 2,
            actual: 1,
        })
    );
}

#[test]
fn tail_records_unpadded_sample_count() {
    for len in 1..HAAR_DECIMATION {
        let mut analyzer = HaarAnalyzer::new();
        assert!(analyzer.push(&[0.25, -0.5, 0.75][..len]).is_empty());
        let tail = analyzer.finish();
        assert!(tail.frame().is_some());
        assert_eq!(tail.valid_samples(), len);
    }
}

#[test]
fn incomplete_chunks_preserve_pending_samples() {
    let signal = [0.0; 38];
    let mut analyzer = HaarAnalyzer::new();
    let mut frames = analyzer.push(&signal[..13]);
    frames.extend(analyzer.push(&signal[13..14]));
    frames.extend(analyzer.push(&signal[14..]));
    let tail = analyzer.finish();

    assert_eq!(frames.len(), 9);
    assert!(tail.frame().is_some());
    assert_eq!(tail.valid_samples(), 2);
}

fn normalization_input() -> HaarBands {
    HaarBands::new(
        16,
        [
            vec![1.0, 2.0, 3.0, 4.0],
            vec![-1.0, 0.0, 1.0, 2.0],
            vec![2.0, -1.0, 3.0, 0.0],
            vec![0.5, -0.5, 1.0, -1.0],
        ],
    )
    .unwrap()
}

#[test]
fn fitted_normalization_is_per_band_and_invertible() {
    let input = normalization_input();
    let mut fitter = HaarNormalizationFitter::new(4).unwrap();
    fitter.push(&input).unwrap();
    let normalization = fitter.finish().unwrap();
    let normalized = normalization.normalize(&input).unwrap();

    assert_eq!(normalization.observations(), 4);
    for band in [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ] {
        let values = normalized.band(band);
        let mean = values.iter().map(|&value| f64::from(value)).sum::<f64>() / 4.0;
        let variance = values
            .iter()
            .map(|&value| (f64::from(value) - mean).powi(2))
            .sum::<f64>()
            / 4.0;
        assert_abs_diff_eq!(mean, 0.0, epsilon = 1.0e-7);
        assert_abs_diff_eq!(variance, 1.0, epsilon = 1.0e-6);
    }

    let restored = normalization.denormalize(&normalized).unwrap();
    for band in [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ] {
        for (actual, expected) in restored.band(band).iter().zip(input.band(band)) {
            assert_abs_diff_eq!(actual, expected, epsilon = 2.0e-7);
        }
    }
}

#[test]
fn normalization_fit_is_bounded_and_transactional() {
    let input = normalization_input();
    let mut expected = HaarNormalizationFitter::new(4).unwrap();
    expected.push(&input).unwrap();

    let mut actual = HaarNormalizationFitter::new(4).unwrap();
    actual.push(&input).unwrap();
    assert!(actual.push(&input).is_err());

    assert_eq!(
        actual.finish().unwrap().fingerprint(),
        expected.finish().unwrap().fingerprint()
    );
}

#[test]
fn normalization_rejects_non_finite_input_without_mutation() {
    let input = normalization_input();
    let mut invalid_bands = input.clone().into_bands();
    invalid_bands[2][1] = f32::NAN;
    let invalid = HaarBands::new(16, invalid_bands).unwrap();

    let mut fitter = HaarNormalizationFitter::new(4).unwrap();
    assert!(fitter.push(&invalid).is_err());
    fitter.push(&input).unwrap();
    assert_eq!(fitter.finish().unwrap().observations(), 4);
}

#[test]
fn normalization_fingerprint_and_deserialization_cover_exact_fit() {
    let input = normalization_input();
    let mut fitter = HaarNormalizationFitter::new(4).unwrap();
    fitter.push(&input).unwrap();
    let normalization = fitter.finish().unwrap();
    let fingerprint = normalization.fingerprint().to_string();
    assert!(fingerprint.starts_with("sha256:"));
    assert_eq!(fingerprint.len(), 71);

    let json = serde_json::to_string(&normalization).unwrap();
    let restored: HaarNormalization = serde_json::from_str(&json).unwrap();
    assert_eq!(restored, normalization);
    assert_eq!(restored.fingerprint(), normalization.fingerprint());
    assert!(serde_json::from_str::<HaarNormalization>(r#"{"observations":1,"bands":[]}"#).is_err());
}

#[test]
fn normalization_wire_preserves_exact_fitted_bits() {
    let normalization = HaarNormalization::new(
        16,
        [
            HaarBandNormalization::new(0.003_192_052_710_801_373_4, 0.368_301_780_271_944_55)
                .unwrap(),
            HaarBandNormalization::new(0.026_005_133_520_811_793, 0.075_281_264_177_805_76)
                .unwrap(),
            HaarBandNormalization::new(-0.000_235_001_323_744_655_52, 0.013_680_521_910_098_449)
                .unwrap(),
            HaarBandNormalization::new(0.011_557_391_146_197_915, 0.035_748_101_966_843_79)
                .unwrap(),
        ],
    )
    .unwrap();

    let json = serde_json::to_string_pretty(&normalization).unwrap();
    let restored: HaarNormalization = serde_json::from_str(&json).unwrap();

    assert_eq!(restored, normalization);
    assert_eq!(restored.fingerprint(), normalization.fingerprint());
}

#[test]
fn normalization_fingerprint_canonicalizes_signed_zero_means() {
    let normalization = |mean: f64| {
        serde_json::from_value::<HaarNormalization>(serde_json::json!({
            "observations": 2,
            "bands": (0..HAAR_BANDS)
                .map(|_| serde_json::json!({
                    "mean_bits": mean.to_bits(),
                    "scale_bits": 1.0_f64.to_bits(),
                }))
                .collect::<Vec<_>>(),
        }))
        .unwrap()
    };
    let positive = normalization(0.0);
    let negative = normalization(-0.0);
    assert_eq!(positive, negative);
    assert_eq!(positive.fingerprint(), negative.fingerprint());
}

#[test]
fn normalization_rejects_constant_bands() {
    let constant = HaarBands::new(8, std::array::from_fn(|_| vec![1.0; 2])).unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&constant).unwrap();
    assert!(fitter.finish().is_err());
}

fn chunks<'a>(signal: &'a [f32], sizes: &[usize]) -> Vec<&'a [f32]> {
    let mut chunks = Vec::new();
    let mut offset = 0;
    for &size in sizes {
        if offset == signal.len() {
            break;
        }
        let end = (offset + size).min(signal.len());
        chunks.push(&signal[offset..end]);
        offset = end;
    }
    if offset != signal.len() {
        chunks.push(&signal[offset..]);
    }
    chunks
}

proptest! {
    #[test]
    fn reconstructs_arbitrary_lengths(signal in prop::collection::vec(-1.0f32..=1.0, 0..512)) {
        let bands = HaarFilterbank::analyze(&signal);
        let reconstructed = HaarFilterbank::synthesize(&bands);
        prop_assert_eq!(reconstructed.len(), signal.len());
        for (actual, expected) in reconstructed.iter().zip(&signal) {
            prop_assert!((actual - expected).abs() <= 2.0e-6);
        }
    }

    #[test]
    fn chunk_boundaries_do_not_change_analysis(
        signal in prop::collection::vec(-1.0f32..=1.0, 0..512),
        sizes in prop::collection::vec(1usize..32, 0..64),
    ) {
        let expected = HaarFilterbank::analyze(&signal);
        let mut analyzer = HaarAnalyzer::new();
        let mut frames = Vec::new();
        for chunk in chunks(&signal, &sizes) {
            frames.extend(analyzer.push(chunk));
        }
        let tail = analyzer.finish();
        if let Some(frame) = tail.frame() {
            frames.push(frame);
        }

        prop_assert_eq!(frames.len(), expected.frames());
        for (index, frame) in frames.into_iter().enumerate() {
            for band in [HaarBand::Low, HaarBand::LowMid, HaarBand::HighMid, HaarBand::High] {
                prop_assert_eq!(frame.coefficient(band).to_bits(), expected.band(band)[index].to_bits());
            }
        }
    }

    #[test]
    fn chunked_round_trip_matches_offline(
        signal in prop::collection::vec(-1.0f32..=1.0, 0..512),
        sizes in prop::collection::vec(1usize..32, 0..64),
    ) {
        let expected = HaarFilterbank::synthesize(&HaarFilterbank::analyze(&signal));
        let mut analyzer = HaarAnalyzer::new();
        let mut actual = Vec::with_capacity(signal.len());
        for chunk in chunks(&signal, &sizes) {
            for frame in analyzer.push(chunk) {
                actual.extend_from_slice(&HaarFilterbank::synthesize_frame(frame));
            }
        }
        let tail = analyzer.finish();
        if let Some(frame) = tail.frame() {
            actual.extend_from_slice(
                &HaarFilterbank::synthesize_frame(frame)[..tail.valid_samples()],
            );
        }

        prop_assert_eq!(actual.len(), expected.len());
        for (actual, expected) in actual.into_iter().zip(expected) {
            prop_assert_eq!(actual.to_bits(), expected.to_bits());
        }
    }

    #[test]
    fn transform_preserves_padded_energy(signal in prop::collection::vec(-1.0f32..=1.0, 0..512)) {
        let bands = HaarFilterbank::analyze(&signal);
        let input_energy: f64 = signal.iter().map(|&sample| f64::from(sample).powi(2)).sum();
        let band_energy: f64 = [HaarBand::Low, HaarBand::LowMid, HaarBand::HighMid, HaarBand::High]
            .into_iter()
            .flat_map(|band| bands.band(band))
            .map(|&coefficient| f64::from(coefficient).powi(2))
            .sum();
        prop_assert!((input_energy - band_energy).abs() <= 2.0e-5 * input_energy.max(1.0));
    }
}

#[test]
fn frame_round_trip_has_small_float_error() {
    let samples = [0.125, -0.75, 0.375, 0.625];
    let actual = HaarFilterbank::synthesize_frame(HaarFilterbank::analyze_frame(samples));
    for (actual, expected) in actual.into_iter().zip(samples) {
        assert_abs_diff_eq!(actual, expected, epsilon = 1.0e-7);
    }
}

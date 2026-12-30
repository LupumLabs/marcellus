use std::num::NonZeroU32;

use super::*;

const TOKEN_SAMPLES: usize = 8;

fn pcm(layout: ChannelLayout, samples: Vec<f32>) -> Pcm {
    Pcm::new(
        SampleRate::new(NonZeroU32::new(48_000).unwrap()),
        layout,
        samples,
    )
    .unwrap()
}

#[test]
fn gains_are_fitted_per_token_and_band() {
    let target = pcm(
        ChannelLayout::Stereo,
        (0..16)
            .flat_map(|frame| {
                let phase = frame as f32 * 0.17;
                [phase.sin(), (phase * 0.7).cos()]
            })
            .collect(),
    );
    let mut prediction = target.samples().to_vec();
    for sample in &mut prediction[..TOKEN_SAMPLES * 2] {
        *sample *= 0.25;
    }
    for sample in &mut prediction[TOKEN_SAMPLES * 2..] {
        *sample *= 0.5;
    }
    let diagnostics = direct_physical_oracle_diagnostics(
        HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        std::slice::from_ref(&target),
        &[pcm(ChannelLayout::Stereo, prediction)],
        TOKEN_SAMPLES,
    )
    .unwrap()
    .unwrap();
    assert_eq!(diagnostics.report.tokens_per_excerpt, 2);
    for band in &diagnostics.report.bands {
        assert!((band.oracle_gain_minimum - 2.0).abs() < 1.0e-5);
        assert!((band.oracle_gain_mean - 3.0).abs() < 1.0e-5);
        assert!((band.oracle_gain_maximum - 4.0).abs() < 1.0e-5);
    }
    let recovered = &diagnostics.controls[0].residuals[0];
    assert!(
        recovered
            .samples()
            .iter()
            .zip(target.samples())
            .all(|(actual, expected)| (actual - expected).abs() < 1.0e-5)
    );
}

#[test]
fn stereo_gain_is_pooled_then_shared_across_lanes() {
    let target_left = HaarFilterbank::synthesize(
        &HaarBands::new(TOKEN_SAMPLES, std::array::from_fn(|_| vec![1.0, 2.0])).unwrap(),
    );
    let target_right = HaarFilterbank::synthesize(
        &HaarBands::new(TOKEN_SAMPLES, std::array::from_fn(|_| vec![3.0, 4.0])).unwrap(),
    );
    let target = interleave(
        SampleRate::new(NonZeroU32::new(48_000).unwrap()),
        ChannelLayout::Stereo,
        vec![target_left.clone(), target_right.clone()],
    )
    .unwrap();
    let prediction = interleave(
        target.rate(),
        target.layout(),
        vec![
            target_left.iter().map(|value| value * 0.25).collect(),
            target_right.iter().map(|value| value * 0.5).collect(),
        ],
    )
    .unwrap();
    let expected_gain = (0.25 * 5.0 + 0.5 * 25.0) / (0.25f64.powi(2) * 5.0 + 0.5f64.powi(2) * 25.0);
    let diagnostics = direct_physical_oracle_diagnostics(
        HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        &[target],
        std::slice::from_ref(&prediction),
        TOKEN_SAMPLES,
    )
    .unwrap()
    .unwrap();
    assert!(
        diagnostics
            .report
            .bands
            .iter()
            .all(|band| (band.oracle_gain_mean - expected_gain).abs() < 1.0e-6)
    );

    let recovered = deinterleave(&diagnostics.controls[0].residuals[0]);
    let predicted = deinterleave(&prediction);
    for (recovered, predicted) in recovered.iter().zip(predicted) {
        let recovered = HaarFilterbank::analyze(recovered);
        let predicted = HaarFilterbank::analyze(&predicted);
        for band in BANDS {
            assert!(recovered.band(band).iter().zip(predicted.band(band)).all(
                |(actual, input)| {
                    (f64::from(*actual) - f64::from(*input) * expected_gain).abs() < 1.0e-6
                }
            ));
        }
    }
}

#[test]
fn shape_level_ablations_preserve_the_named_component() {
    let target = pcm(
        ChannelLayout::Mono,
        vec![1.0, 2.0, 3.0, 4.0, -2.0, 1.0, 0.5, 3.0],
    );
    let prediction = pcm(
        ChannelLayout::Mono,
        vec![0.5, -1.0, 2.0, 1.0, 1.5, 0.25, -0.75, 0.5],
    );
    let target_bands = HaarFilterbank::analyze(target.samples());
    let prediction_bands = HaarFilterbank::analyze(prediction.samples());
    let diagnostics = direct_physical_oracle_diagnostics(
        HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        &[target],
        &[prediction],
        TOKEN_SAMPLES,
    )
    .unwrap()
    .unwrap();
    let predicted_gain_oracle_shape =
        HaarFilterbank::analyze(diagnostics.controls[1].residuals[0].samples());
    let oracle_gain_predicted_shape =
        HaarFilterbank::analyze(diagnostics.controls[2].residuals[0].samples());
    for band in BANDS {
        assert!(
            (rms(predicted_gain_oracle_shape.band(band)) - rms(prediction_bands.band(band))).abs()
                < 1.0e-5
        );
        assert!(
            (rms(oracle_gain_predicted_shape.band(band)) - rms(target_bands.band(band))).abs()
                < 1.0e-5
        );
    }
}

#[test]
fn silent_prediction_has_total_oracle_behavior() {
    let target = pcm(
        ChannelLayout::Mono,
        vec![1.0, -1.0, 0.5, -0.5, 1.0, 0.0, -1.0, 0.0],
    );
    let prediction = pcm(ChannelLayout::Mono, vec![0.0; TOKEN_SAMPLES]);
    let diagnostics = direct_physical_oracle_diagnostics(
        HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        &[target],
        &[prediction],
        TOKEN_SAMPLES,
    )
    .unwrap()
    .unwrap();
    assert!(
        diagnostics
            .report
            .bands
            .iter()
            .all(|band| band.oracle_gain_mean == 0.0 && band.zero_prediction_tokens == 1)
    );
    assert!(diagnostics.controls.iter().all(|control| {
        control.residuals[0]
            .samples()
            .iter()
            .all(|sample| *sample == 0.0)
    }));
}

#[test]
fn rejects_partial_tokens_and_mismatched_clocks() {
    let partial = pcm(ChannelLayout::Mono, vec![0.0; TOKEN_SAMPLES - 1]);
    assert!(
        direct_physical_oracle_diagnostics(
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
            std::slice::from_ref(&partial),
            std::slice::from_ref(&partial),
            TOKEN_SAMPLES
        )
        .is_err()
    );

    let target = pcm(ChannelLayout::Mono, vec![0.0; TOKEN_SAMPLES]);
    let prediction = Pcm::new(
        SampleRate::new(NonZeroU32::new(44_100).unwrap()),
        ChannelLayout::Mono,
        vec![0.0; TOKEN_SAMPLES],
    )
    .unwrap();
    assert!(
        direct_physical_oracle_diagnostics(
            HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
            &[target],
            &[prediction],
            TOKEN_SAMPLES
        )
        .is_err()
    );
}

#[test]
fn topology_gate_and_wire_vocabulary_are_closed() {
    assert!(
        direct_physical_oracle_diagnostics(
            HaarMacroPriorTopology::DeterministicLocationMlp256V1,
            &[],
            &[],
            0,
        )
        .unwrap()
        .is_none()
    );

    let target = pcm(ChannelLayout::Mono, vec![1.0; TOKEN_SAMPLES]);
    let prediction = pcm(ChannelLayout::Mono, vec![0.5; TOKEN_SAMPLES]);
    let diagnostics = direct_physical_oracle_diagnostics(
        HaarMacroPriorTopology::DeterministicPhysicalHaarMlp256V1,
        &[target],
        &[prediction],
        TOKEN_SAMPLES,
    )
    .unwrap()
    .unwrap();
    assert_eq!(
        diagnostics
            .controls
            .iter()
            .map(|control| control.name)
            .collect::<Vec<_>>(),
        [
            "teacher_forced_oracle_band_gain",
            "teacher_forced_predicted_gain_oracle_shape",
            "teacher_forced_oracle_gain_predicted_shape",
        ]
    );
    let report = serde_json::to_value(&diagnostics.report).unwrap();
    assert_eq!(report["scope"], "teacher_forced_token_band");
    assert_eq!(report["tokens_per_excerpt"], 1);
    assert_eq!(report["token_samples"], TOKEN_SAMPLES);
    assert_eq!(report["bands"].as_array().unwrap().len(), HAAR_BANDS);
    assert_eq!(report["bands"][0]["band"], "low");
    assert_eq!(report["bands"][0]["oracle_gain_mean"], 2.0);
}

fn rms(values: &[f32]) -> f64 {
    (values
        .iter()
        .map(|&value| f64::from(value) * f64::from(value))
        .sum::<f64>()
        / values.len() as f64)
        .sqrt()
}

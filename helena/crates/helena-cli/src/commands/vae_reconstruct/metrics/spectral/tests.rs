use helena::{ChannelLayout, Pcm, SampleRate};

use super::{
    FilmCounterfactualWaveforms, film_counterfactual_responsiveness_from_waveforms,
    reconstruction_responsiveness,
};
use crate::reports::VaeFilmCounterfactualResponsivenessReport;

fn pcm(samples: Vec<f32>) -> Pcm {
    Pcm::new(
        SampleRate::try_from(48_000).unwrap(),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap()
}

fn tone(frames: usize, freq: f32, amp: f32) -> Pcm {
    use std::f32::consts::TAU;
    let samples = (0..frames)
        .map(|i| amp * (TAU * freq * i as f32 / 48_000.0).sin())
        .collect();
    pcm(samples)
}

#[test]
fn responsiveness_needs_at_least_two_pairs() {
    let w = pcm(vec![0.0; 1024]);
    let single = std::slice::from_ref(&w);

    assert!(
        reconstruction_responsiveness(single, single)
            .unwrap()
            .is_none()
    );
}

#[test]
fn responsiveness_is_none_when_no_window_fits() {
    let a = pcm(vec![0.1, -0.2, 0.3, -0.4]);
    let b = pcm(vec![0.2, -0.1, 0.4, -0.3]);

    assert!(
        reconstruction_responsiveness(&[a.clone(), b.clone()], &[a, b])
            .unwrap()
            .is_none()
    );
}

#[test]
fn responsiveness_scores_a_batch_that_fits_a_window() {
    let originals = vec![tone(1024, 300.0, 0.2), tone(1024, 1200.0, 0.6)];
    let reconstructions = originals.clone();
    let report = reconstruction_responsiveness(&originals, &reconstructions)
        .unwrap()
        .expect("standard window fits 1024-frame clips");
    let energy = report.energy.as_ref().expect("energy varies");
    let spectral = report.spectral.as_ref().expect("content varies");

    assert!(energy.response > 0.5, "{report:?}");
    assert!(spectral.response > 0.5, "{report:?}");
    assert!((-1.0..=1.0).contains(&energy.tracking));
    assert!((-1.0..=1.0).contains(&spectral.tracking));
}

#[test]
fn responsiveness_reports_null_axes_for_a_uniform_batch() {
    let w = tone(1024, 440.0, 0.3);
    let report = reconstruction_responsiveness(&[w.clone(), w.clone()], &[w.clone(), w])
        .unwrap()
        .expect("a valid two-window batch still produces a report");

    assert!(report.energy.is_none());
    assert!(report.spectral.is_none());
}

#[test]
fn film_counterfactual_responsiveness_populates_signed_axes() {
    let originals = vec![tone(1024, 300.0, 0.2), tone(1024, 1200.0, 0.6)];
    let counterfactuals = vec![
        FilmCounterfactualWaveforms::InputFilm {
            identity: &originals[0],
            zero_conditioning: &originals[1],
        },
        FilmCounterfactualWaveforms::InputFilm {
            identity: &originals[1],
            zero_conditioning: &originals[0],
        },
    ];

    let report = film_counterfactual_responsiveness_from_waveforms(&originals, &counterfactuals)
        .unwrap()
        .expect("input FiLM counterfactuals produce a tagged report");
    let VaeFilmCounterfactualResponsivenessReport::InputFilm {
        identity,
        zero_conditioning,
    } = report
    else {
        panic!("input counterfactuals must retain their placement");
    };
    let identity = identity.expect("standard window fits identity counterfactuals");
    let zero = zero_conditioning.expect("standard window fits zero-feature counterfactuals");
    assert!((identity.energy.unwrap().tracking - 1.0).abs() < 1e-12);
    assert!((identity.spectral.unwrap().tracking - 1.0).abs() < 1e-12);
    assert!((zero.energy.unwrap().tracking + 1.0).abs() < 1e-12);
    assert!((zero.spectral.unwrap().tracking + 1.0).abs() < 1e-12);
}

#[test]
fn film_counterfactual_responsiveness_rejects_mixed_placements() {
    let originals = vec![tone(1024, 300.0, 0.2), tone(1024, 1200.0, 0.6)];
    let counterfactuals = vec![
        FilmCounterfactualWaveforms::InputFilm {
            identity: &originals[0],
            zero_conditioning: &originals[0],
        },
        FilmCounterfactualWaveforms::BodyFilm {
            identity: &originals[1],
            zero_conditioning: &originals[1],
        },
    ];

    let error = film_counterfactual_responsiveness_from_waveforms(&originals, &counterfactuals)
        .unwrap_err();
    assert!(error.to_string().contains("inconsistent"));
}

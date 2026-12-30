use std::f32::consts::TAU;

use proptest::prelude::*;

use super::*;

/// A pure tone at `freq` Hz and amplitude `amp`, at the 16 kHz test rate.
fn tone(frames: usize, freq: f32, amp: f32) -> Pcm {
    let samples = (0..frames)
        .map(|i| amp * (TAU * freq * i as f32 / 16_000.0).sin())
        .collect();
    mono(samples)
}

/// A `+/-amp` square wave with the given half-period. Every sample is `+/-amp`, so the RMS
/// is exactly `amp`; the half-period sets the pitch (and thus the centroid). This lets a
/// test vary energy and content independently and f32-exactly.
fn pulse_train(frames: usize, half_period: usize, amp: f32) -> Pcm {
    let samples = (0..frames)
        .map(|i| {
            if (i / half_period).is_multiple_of(2) {
                amp
            } else {
                -amp
            }
        })
        .collect();
    mono(samples)
}

/// A reference set that varies in both energy (amplitude) and brightness (frequency).
fn varied_references() -> Vec<Pcm> {
    vec![
        tone(256, 500.0, 0.2),
        tone(256, 1500.0, 0.6),
        tone(256, 3000.0, 0.9),
        tone(256, 2000.0, 0.4),
    ]
}

#[test]
fn identical_reconstructions_track_and_respond_fully() {
    let references = varied_references();
    let candidates = varied_references();
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    let energy = r.energy().expect("energy varies");
    let spectral = r.spectral().expect("centroid varies");
    assert!(energy.tracking() > 0.999_999, "{energy:?}");
    assert!((energy.response() - 1.0).abs() < 1e-9, "{energy:?}");
    assert!(spectral.tracking() > 0.999_999, "{spectral:?}");
    assert!((spectral.response() - 1.0).abs() < 1e-9, "{spectral:?}");
}

#[test]
fn constant_reconstruction_reads_unresponsive() {
    let references = varied_references();
    // The same clip for every input: a decoder that ignores its latent.
    let candidates: Vec<_> = (0..references.len())
        .map(|_| tone(256, 1000.0, 0.4))
        .collect();
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    let energy = r.energy().expect("reference energy varies");
    let spectral = r.spectral().expect("reference centroid varies");
    assert_eq!(energy.response(), 0.0, "{energy:?}");
    assert_eq!(spectral.response(), 0.0, "{spectral:?}");
    assert_eq!(energy.tracking(), 0.0, "{energy:?}");
    assert_eq!(spectral.tracking(), 0.0, "{spectral:?}");
}

#[test]
fn louder_monotone_fails_the_spectral_read() {
    // The failure an energy-only read would miss: a fixed pitch whose loudness follows the
    // input. Energy tracks; content does not move. Candidate amplitudes match the
    // references', so the energy response is ~1.
    let references = varied_references();
    let candidates = vec![
        tone(256, 1000.0, 0.2),
        tone(256, 1000.0, 0.6),
        tone(256, 1000.0, 0.9),
        tone(256, 1000.0, 0.4),
    ];
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    let energy = r.energy().expect("reference energy varies");
    assert!(energy.tracking() > 0.999_999, "{energy:?}");
    assert!(energy.response() > 0.9, "{energy:?}");
    // Centroid is amplitude-invariant, so a fixed frequency is a flat series: response is
    // ~0 and the guard collapses the noise correlation to exactly zero.
    let spectral = r.spectral().expect("reference centroid varies");
    assert!(spectral.response() < 1e-3, "{spectral:?}");
    assert_eq!(spectral.tracking(), 0.0, "{spectral:?}");
}

#[test]
fn measures_spectral_only_when_energy_is_flat() {
    // Amplitude-normalized clips: identical RMS (every sample is +/-0.5), varied brightness
    // via the pulse period. Energy has nothing to track; content does.
    let references = vec![
        pulse_train(256, 64, 0.5),
        pulse_train(256, 8, 0.5),
        pulse_train(256, 2, 0.5),
    ];
    let candidates = references.clone();
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    assert!(r.energy().is_none(), "{r:?}");
    let spectral = r.spectral().expect("centroid varies with pulse period");
    assert!(spectral.tracking() > 0.999_999, "{spectral:?}");
    assert!((spectral.response() - 1.0).abs() < 1e-9, "{spectral:?}");
}

#[test]
fn measures_energy_only_when_content_is_flat() {
    // Same pulse period (same brightness), varied amplitude (varied loudness). Content has
    // nothing to track; energy does.
    let references = vec![
        pulse_train(256, 2, 0.2),
        pulse_train(256, 2, 0.6),
        pulse_train(256, 2, 0.9),
    ];
    let candidates = references.clone();
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    assert!(r.spectral().is_none(), "{r:?}");
    let energy = r.energy().expect("loudness varies with amplitude");
    assert!(energy.tracking() > 0.999_999, "{energy:?}");
    assert!((energy.response() - 1.0).abs() < 1e-9, "{energy:?}");
}

#[test]
fn reference_with_no_variation_reads_both_axes_absent() {
    // Identical clips: no energy or centroid variation, so both axes are unmeasurable, but
    // this is a valid (if uninformative) call, not an error.
    let references: Vec<_> = (0..3).map(|_| tone(256, 1000.0, 0.5)).collect();
    let candidates = references.clone();
    let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).unwrap();
    assert!(r.energy().is_none(), "{r:?}");
    assert!(r.spectral().is_none(), "{r:?}");
}

#[test]
fn rejects_unpaired_too_few_or_no_resolutions() {
    let references = varied_references();
    let candidates = varied_references();
    assert!(
        ReconstructionResponsiveness::measure(&references[..3], &candidates, &small_set()).is_err()
    );
    assert!(
        ReconstructionResponsiveness::measure(&references[..1], &candidates[..1], &small_set())
            .is_err()
    );
}

#[test]
fn rejects_windows_longer_than_the_clip() {
    // small_set uses windows up to 32; a 16-frame clip cannot frame them.
    let references: Vec<_> = [400.0, 900.0]
        .into_iter()
        .map(|f| tone(16, f, 0.5))
        .collect();
    let candidates = references.clone();
    assert!(ReconstructionResponsiveness::measure(&references, &candidates, &small_set()).is_err());
}

proptest! {
    #[test]
    fn bounds_hold_for_arbitrary_candidates(
        amps in prop::collection::vec(0.05f32..1.0, 4),
        freqs in prop::collection::vec(200.0f32..6_000.0, 4),
    ) {
        // References are fixed and varied, so both axes are present; candidates are
        // arbitrary tones. Every score must stay in range and finite.
        let references = varied_references();
        let candidates: Vec<_> = (0..references.len())
            .map(|i| tone(256, freqs[i], amps[i]))
            .collect();
        let r = ReconstructionResponsiveness::measure(&references, &candidates, &small_set())
            .unwrap();
        for axis in [r.energy(), r.spectral()].into_iter().flatten() {
            prop_assert!((-1.0..=1.0).contains(&axis.tracking()));
            prop_assert!(axis.response() >= 0.0 && axis.response().is_finite());
        }
    }
}

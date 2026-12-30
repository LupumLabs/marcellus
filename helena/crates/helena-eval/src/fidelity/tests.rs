use helena::{
    ChannelLayout, ClipDuration, Error, Formant, Layer, Partial, Pcm, Probe, SampleRate, Stratum,
    Vibrato,
};

use super::*;

fn rate() -> SampleRate {
    SampleRate::try_from(16_000).unwrap()
}

fn secs(s: f32) -> ClipDuration {
    ClipDuration::new(s).unwrap()
}

// A spectrally *disjoint* island: the lines each stratum's metric samples
// (harmonic partials, vowel formant-band partials, the beat carrier band) do
// not coincide, so the superposition contract makes a perfect mix
// reconstruction read unit fidelity per stratum exactly. Harmonic lines
// {200, 600}; vowel band partials {910 (=7·130), 1690 (=13·130)}; beat carrier
// 3100 Hz — all distinct, and none lands on another stratum's line.
fn harmonics_layer() -> Layer {
    Layer::new(
        Stratum::Harmonics {
            f0_hz: 200.0,
            partials: vec![
                Partial {
                    harmonic: 1,
                    amplitude: 1.0,
                },
                Partial {
                    harmonic: 3,
                    amplitude: 0.5,
                },
            ],
            vibrato: Some(Vibrato {
                rate_hz: 5.0,
                depth_hz: 4.0,
            }),
        },
        0.6,
    )
    .unwrap()
}

fn beats_layer() -> Layer {
    Layer::new(
        Stratum::Beats {
            tempo_bpm: 240.0, // 4 Hz, period 0.25 s
            carrier_hz: 3_100.0,
            decay_seconds: 0.02,
        },
        0.5,
    )
    .unwrap()
}

fn vowel_layer() -> Layer {
    Layer::new(
        Stratum::Vowel {
            f0_hz: 130.0,
            formants: vec![
                Formant {
                    center_hz: 910.0,
                    bandwidth_hz: 100.0,
                    gain: 1.0,
                },
                Formant {
                    center_hz: 1_690.0,
                    bandwidth_hz: 120.0,
                    gain: 0.6,
                },
            ],
        },
        0.5,
    )
    .unwrap()
}

fn wash_layer() -> Layer {
    Layer::new(
        Stratum::Wash {
            seed: 7,
            amplitude: 1.0,
        },
        0.2,
    )
    .unwrap()
}

fn island() -> Probe {
    Probe::new(vec![
        harmonics_layer(),
        beats_layer(),
        vowel_layer(),
        wash_layer(),
    ])
    .unwrap()
}

fn perfect(probe: &Probe, duration: ClipDuration) -> Pcm {
    probe.render(rate(), duration).unwrap()
}

/// The mix with layer `dropped` removed (the left-fold sum of the other solos),
/// which by the superposition contract is exact.
fn mix_minus(probe: &Probe, dropped: usize, duration: ClipDuration) -> Pcm {
    let n = probe.render(rate(), duration).unwrap().frames();
    let mut acc = vec![0.0f32; n];
    for i in 0..probe.layers().len() {
        if i == dropped {
            continue;
        }
        let solo = probe.render_layer(i, rate(), duration).unwrap();
        for (a, s) in acc.iter_mut().zip(solo.samples()) {
            *a += *s;
        }
    }
    Pcm::new(rate(), ChannelLayout::Mono, acc).unwrap()
}

// ---------- perfect fidelity on the disjoint island ----------

#[test]
fn perfect_reconstruction_reads_unit_stratum_fidelity() {
    let probe = island();
    let d = secs(2.0); // several beat periods for a resolvable tempo
    let profile = FidelityProfile::measure(&probe, rate(), d, &perfect(&probe, d)).unwrap();
    assert_eq!(profile.layers().len(), 4);
    for (i, entry) in profile.layers().iter().enumerate() {
        assert_eq!(entry.layer, i);
    }

    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio,
            line_snr_db,
        } => {
            assert_eq!(line_energy_ratio.len(), 2);
            for r in line_energy_ratio {
                assert!((r - 1.0).abs() < 5e-2, "harmonic line ratio {r} != 1");
            }
            // The harmonics read as tonal (on-line >> off-line neighborhood).
            assert!(
                *line_snr_db > 3.0,
                "harmonic line SNR {line_snr_db} dB too low"
            );
        }
        other => panic!("layer 0 should be harmonics, got {other:?}"),
    }

    match &profile.layers()[1].stratum {
        StratumFidelity::Beats {
            onset_correlation,
            tempo_energy_ratio,
        } => {
            assert!(*onset_correlation > 0.8, "onset corr {onset_correlation}");
            assert!(
                *tempo_energy_ratio > 0.5,
                "tempo ratio {tempo_energy_ratio}"
            );
        }
        other => panic!("layer 1 should be beats, got {other:?}"),
    }

    match &profile.layers()[2].stratum {
        StratumFidelity::Vowel {
            formant_energy_ratio,
            envelope_distance,
        } => {
            assert_eq!(formant_energy_ratio.len(), 2);
            for r in formant_energy_ratio {
                assert!((r - 1.0).abs() < 5e-2, "formant band ratio {r} != 1");
            }
            assert!(
                *envelope_distance < 0.1,
                "envelope distance {envelope_distance}"
            );
        }
        other => panic!("layer 2 should be vowel, got {other:?}"),
    }

    // The wash floor in a mix dominated by tones is masked (the quietest window
    // still holds the tones), so its delta is not zero here — only finite. The
    // exact-zero wash contract is exercised on a wash-only probe below.
    match &profile.layers()[3].stratum {
        StratumFidelity::Wash {
            noise_floor_delta_db,
        } => assert!(
            noise_floor_delta_db.is_finite(),
            "wash delta must be finite"
        ),
        other => panic!("layer 3 should be wash, got {other:?}"),
    }
}

// ---------- single-layer probes: perfect solo reconstruction is exact ----------

#[test]
fn wash_only_perfect_reconstruction_has_zero_floor_delta() {
    let probe = Probe::new(vec![wash_layer()]).unwrap();
    let d = secs(0.5);
    let recon = probe.render(rate(), d).unwrap();
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();
    match &profile.layers()[0].stratum {
        StratumFidelity::Wash {
            noise_floor_delta_db,
        } => assert!(
            noise_floor_delta_db.abs() < 1e-3,
            "wash-only floor delta {noise_floor_delta_db} should be ~0"
        ),
        other => panic!("expected wash, got {other:?}"),
    }
}

#[test]
fn harmonics_only_perfect_reconstruction_reads_unit_ratios() {
    let probe = Probe::new(vec![harmonics_layer()]).unwrap();
    let d = secs(1.0);
    let recon = probe.render(rate(), d).unwrap();
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();
    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio,
            line_snr_db,
        } => {
            // Self-reconstruction: the ratios are exactly one, and the tone is
            // strongly peaked with nothing else in the clip.
            for r in line_energy_ratio {
                assert!((r - 1.0).abs() < 1e-4, "self harmonic ratio {r}");
            }
            assert!(*line_snr_db > 3.0, "solo harmonic SNR {line_snr_db}");
        }
        other => panic!("expected harmonics, got {other:?}"),
    }
}

// ---------- a single solo layer as the whole reconstruction ----------

#[test]
fn solo_harmonics_reconstruction_collapses_other_strata() {
    let probe = island();
    let d = secs(2.0);
    let recon = probe.render_layer(0, rate(), d).unwrap(); // harmonics solo only
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();

    // Harmonics (layer 0) IS the reconstruction: unit ratios.
    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio, ..
        } => {
            for r in line_energy_ratio {
                assert!((r - 1.0).abs() < 1e-3, "self harmonic ratio {r}");
            }
        }
        other => panic!("expected harmonics, got {other:?}"),
    }
    // Beats: no carrier-band onset structure in a pure tone stack.
    match &profile.layers()[1].stratum {
        StratumFidelity::Beats {
            tempo_energy_ratio, ..
        } => assert!(
            *tempo_energy_ratio < 0.3,
            "beats tempo ratio {tempo_energy_ratio} should collapse"
        ),
        other => panic!("expected beats, got {other:?}"),
    }
    // Vowel formant bands (910/1690 Hz) are clear of the harmonic lines
    // (200/600), so their band energy collapses.
    match &profile.layers()[2].stratum {
        StratumFidelity::Vowel {
            formant_energy_ratio,
            ..
        } => {
            for r in formant_energy_ratio {
                assert!(*r < 0.3, "vowel band ratio {r} should collapse");
            }
        }
        other => panic!("expected vowel, got {other:?}"),
    }
}

#[test]
fn solo_wash_reconstruction_collapses_tonal_lines() {
    let probe = island();
    let d = secs(2.0);
    let recon = probe.render_layer(3, rate(), d).unwrap(); // wash solo only
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();

    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio, ..
        } => {
            for r in line_energy_ratio {
                assert!(*r < 0.3, "harmonic ratio under wash {r}");
            }
        }
        other => panic!("expected harmonics, got {other:?}"),
    }
    match &profile.layers()[2].stratum {
        StratumFidelity::Vowel {
            formant_energy_ratio,
            ..
        } => {
            for r in formant_energy_ratio {
                assert!(*r < 0.3, "vowel band ratio under wash {r}");
            }
        }
        other => panic!("expected vowel, got {other:?}"),
    }
    // The wash IS the reconstruction: its floor matches its own reference.
    match &profile.layers()[3].stratum {
        StratumFidelity::Wash {
            noise_floor_delta_db,
        } => assert!(
            noise_floor_delta_db.abs() < 1e-3,
            "self wash delta {noise_floor_delta_db}"
        ),
        other => panic!("expected wash, got {other:?}"),
    }
}

// ---------- mix with one layer removed: only that layer collapses ----------

#[test]
fn dropping_beats_collapses_only_the_beat_read() {
    let probe = island();
    let d = secs(2.0);
    let recon = mix_minus(&probe, 1, d); // full mix minus the beat layer
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();

    // The dropped beat layer's onset structure and tempo energy collapse.
    match &profile.layers()[1].stratum {
        StratumFidelity::Beats {
            onset_correlation,
            tempo_energy_ratio,
        } => {
            assert!(
                *onset_correlation < 0.5,
                "dropped-beat onset corr {onset_correlation}"
            );
            assert!(
                *tempo_energy_ratio < 0.4,
                "dropped-beat tempo ratio {tempo_energy_ratio}"
            );
        }
        other => panic!("expected beats, got {other:?}"),
    }
    // The surviving harmonic lines and vowel bands still read ~1 (superposition
    // leaves them untouched by removing the beat).
    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio, ..
        } => {
            for r in line_energy_ratio {
                assert!((r - 1.0).abs() < 5e-2, "surviving harmonic ratio {r}");
            }
        }
        other => panic!("expected harmonics, got {other:?}"),
    }
    match &profile.layers()[2].stratum {
        StratumFidelity::Vowel {
            formant_energy_ratio,
            envelope_distance,
        } => {
            for r in formant_energy_ratio {
                assert!((r - 1.0).abs() < 5e-2, "surviving formant ratio {r}");
            }
            assert!(
                *envelope_distance < 0.1,
                "surviving envelope dist {envelope_distance}"
            );
        }
        other => panic!("expected vowel, got {other:?}"),
    }
}

#[test]
fn dropping_harmonics_collapses_only_the_harmonic_read() {
    let probe = island();
    let d = secs(2.0);
    let recon = mix_minus(&probe, 0, d); // full mix minus the harmonics layer
    let profile = FidelityProfile::measure(&probe, rate(), d, &recon).unwrap();

    // Harmonic lines collapse (nothing at 200/600 once harmonics are gone; the
    // wash floor there is tiny relative to the harmonic reference peaks).
    match &profile.layers()[0].stratum {
        StratumFidelity::Harmonics {
            line_energy_ratio, ..
        } => {
            for r in line_energy_ratio {
                assert!(*r < 0.3, "dropped harmonic ratio {r} should collapse");
            }
        }
        other => panic!("expected harmonics, got {other:?}"),
    }
    // Beats and vowel survive.
    match &profile.layers()[1].stratum {
        StratumFidelity::Beats {
            onset_correlation, ..
        } => assert!(
            *onset_correlation > 0.8,
            "surviving onset corr {onset_correlation}"
        ),
        other => panic!("expected beats, got {other:?}"),
    }
    match &profile.layers()[2].stratum {
        StratumFidelity::Vowel {
            formant_energy_ratio,
            ..
        } => {
            for r in formant_energy_ratio {
                assert!((r - 1.0).abs() < 5e-2, "surviving formant ratio {r}");
            }
        }
        other => panic!("expected vowel, got {other:?}"),
    }
}

// ---------- validation ----------

#[test]
fn rejects_wrong_layout() {
    let probe = island();
    let d = secs(0.25);
    let frames = probe.render(rate(), d).unwrap().frames();
    let stereo = Pcm::new(rate(), ChannelLayout::Stereo, vec![0.0; frames * 2]).unwrap();
    assert!(matches!(
        FidelityProfile::measure(&probe, rate(), d, &stereo),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_wrong_rate() {
    let probe = island();
    let d = secs(0.25);
    let frames = probe.render(rate(), d).unwrap().frames();
    let other_rate = SampleRate::try_from(22_050).unwrap();
    let wrong = Pcm::new(other_rate, ChannelLayout::Mono, vec![0.0; frames]).unwrap();
    assert!(matches!(
        FidelityProfile::measure(&probe, rate(), d, &wrong),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_wrong_length() {
    let probe = island();
    let d = secs(0.25);
    let frames = probe.render(rate(), d).unwrap().frames();
    let wrong = Pcm::new(rate(), ChannelLayout::Mono, vec![0.0; frames + 10]).unwrap();
    assert!(matches!(
        FidelityProfile::measure(&probe, rate(), d, &wrong),
        Err(Error::Validation(_))
    ));
}

#[test]
fn nyquist_violation_from_render_surfaces() {
    // A 9 kHz beat carrier cannot render at 16 kHz; measure must surface the
    // probe's own render error rather than mask it.
    let hot = Probe::new(vec![
        Layer::new(
            Stratum::Beats {
                tempo_bpm: 60.0,
                carrier_hz: 9_000.0,
                decay_seconds: 0.01,
            },
            1.0,
        )
        .unwrap(),
    ])
    .unwrap();
    let d = secs(0.1);
    let frames = (0.1 * 16_000.0) as usize;
    let recon = Pcm::new(rate(), ChannelLayout::Mono, vec![0.0; frames]).unwrap();
    assert!(FidelityProfile::measure(&hot, rate(), d, &recon).is_err());
}

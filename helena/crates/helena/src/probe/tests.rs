use super::*;

fn rate() -> SampleRate {
    SampleRate::try_from(16_000).unwrap()
}

fn secs(s: f32) -> ClipDuration {
    ClipDuration::new(s).unwrap()
}

fn island() -> Probe {
    Probe::new(vec![
        Layer::new(
            Stratum::Harmonics {
                f0_hz: 220.0,
                partials: vec![
                    Partial {
                        harmonic: 1,
                        amplitude: 1.0,
                    },
                    Partial {
                        harmonic: 3,
                        amplitude: 0.4,
                    },
                ],
                vibrato: Some(Vibrato {
                    rate_hz: 5.0,
                    depth_hz: 6.0,
                }),
            },
            0.5,
        )
        .unwrap(),
        Layer::new(
            Stratum::Beats {
                tempo_bpm: 120.0,
                carrier_hz: 1_000.0,
                decay_seconds: 0.03,
            },
            0.3,
        )
        .unwrap(),
        Layer::new(
            Stratum::Vowel {
                f0_hz: 110.0,
                formants: vec![
                    Formant {
                        center_hz: 700.0,
                        bandwidth_hz: 110.0,
                        gain: 1.0,
                    },
                    Formant {
                        center_hz: 1_220.0,
                        bandwidth_hz: 120.0,
                        gain: 0.5,
                    },
                ],
            },
            0.4,
        )
        .unwrap(),
        Layer::new(
            Stratum::Wash {
                seed: 7,
                amplitude: 1.0,
            },
            0.05,
        )
        .unwrap(),
    ])
    .unwrap()
}

/// Correlate against a probe frequency with a one-bin DFT, enough to read
/// spectral structure off a rendered probe.
fn energy_at(pcm: &Pcm, freq: f64) -> f64 {
    let sr = f64::from(pcm.rate().get());
    let (mut re, mut im) = (0.0f64, 0.0f64);
    for (n, &x) in pcm.samples().iter().enumerate() {
        let phase = std::f64::consts::TAU * freq * n as f64 / sr;
        re += f64::from(x) * phase.cos();
        im -= f64::from(x) * phase.sin();
    }
    (re * re + im * im).sqrt() / pcm.samples().len() as f64
}

#[test]
fn superposition_is_bit_exact() {
    let probe = island();
    let mix = probe.render(rate(), secs(0.25)).unwrap();
    let mut fold = vec![0.0f32; mix.samples().len()];
    for i in 0..probe.layers().len() {
        let solo = probe.render_layer(i, rate(), secs(0.25)).unwrap();
        for (acc, s) in fold.iter_mut().zip(solo.samples()) {
            *acc += *s;
        }
    }
    assert_eq!(mix.samples(), fold.as_slice());
}

#[test]
fn renders_are_deterministic_and_fingerprintable() {
    let probe = island();
    let a = probe.render(rate(), secs(0.1)).unwrap();
    let b = probe.render(rate(), secs(0.1)).unwrap();
    assert_eq!(a, b);
    crate::laws::fingerprint_stable(&probe).unwrap();

    // Distinct wash seeds are distinct seas.
    let sea = |seed| {
        Probe::new(vec![
            Layer::new(
                Stratum::Wash {
                    seed,
                    amplitude: 1.0,
                },
                1.0,
            )
            .unwrap(),
        ])
        .unwrap()
        .render(rate(), secs(0.05))
        .unwrap()
    };
    assert_ne!(sea(1), sea(2));
}

#[test]
fn harmonics_land_on_their_partials() {
    let probe = Probe::new(vec![
        Layer::new(
            Stratum::Harmonics {
                f0_hz: 440.0,
                partials: vec![
                    Partial {
                        harmonic: 1,
                        amplitude: 1.0,
                    },
                    Partial {
                        harmonic: 2,
                        amplitude: 0.5,
                    },
                ],
                vibrato: None,
            },
            1.0,
        )
        .unwrap(),
    ])
    .unwrap();
    let pcm = probe.render(rate(), secs(0.5)).unwrap();
    assert!(energy_at(&pcm, 440.0) > 10.0 * energy_at(&pcm, 617.0));
    assert!(energy_at(&pcm, 880.0) > 10.0 * energy_at(&pcm, 617.0));
}

#[test]
fn vibrato_spreads_the_line() {
    let stack = |vibrato| {
        Probe::new(vec![
            Layer::new(
                Stratum::Harmonics {
                    f0_hz: 440.0,
                    partials: vec![Partial {
                        harmonic: 1,
                        amplitude: 1.0,
                    }],
                    vibrato,
                },
                1.0,
            )
            .unwrap(),
        ])
        .unwrap()
        .render(rate(), secs(0.5))
        .unwrap()
    };
    let plain = stack(None);
    let waved = stack(Some(Vibrato {
        rate_hz: 6.0,
        depth_hz: 15.0,
    }));
    assert_ne!(plain, waved);
    // Modulation moves energy off the exact carrier line.
    assert!(energy_at(&waved, 440.0) < energy_at(&plain, 440.0));
}

#[test]
fn beats_decay_between_onsets() {
    let probe = Probe::new(vec![
        Layer::new(
            Stratum::Beats {
                tempo_bpm: 120.0, // 0.5 s period
                carrier_hz: 1_000.0,
                decay_seconds: 0.02,
            },
            1.0,
        )
        .unwrap(),
    ])
    .unwrap();
    let pcm = probe.render(rate(), secs(1.0)).unwrap();
    let sr = pcm.rate().get() as usize;
    let rms = |from: usize, to: usize| {
        let window = &pcm.samples()[from..to];
        (window
            .iter()
            .map(|x| f64::from(*x) * f64::from(*x))
            .sum::<f64>()
            / window.len() as f64)
            .sqrt()
    };
    // Attack of the second beat vs the tail of the first.
    let attack = rms(sr / 2, sr / 2 + sr / 100);
    let tail = rms(sr * 2 / 5, sr * 2 / 5 + sr / 100);
    assert!(attack > 5.0 * tail, "attack {attack} vs tail {tail}");
}

#[test]
fn vowel_partials_follow_the_formants() {
    let probe = Probe::new(vec![
        Layer::new(
            Stratum::Vowel {
                f0_hz: 100.0,
                formants: vec![Formant {
                    center_hz: 700.0,
                    bandwidth_hz: 100.0,
                    gain: 1.0,
                }],
            },
            1.0,
        )
        .unwrap(),
    ])
    .unwrap();
    let pcm = probe.render(rate(), secs(0.5)).unwrap();
    // The partial at the formant (700 Hz = 7·f0) dominates a distant one
    // (3 kHz = 30·f0) by far more than the 1/k source tilt explains.
    assert!(energy_at(&pcm, 700.0) > 10.0 * energy_at(&pcm, 3_000.0));
}

#[test]
fn construction_and_render_fail_closed() {
    assert!(Probe::new(vec![]).is_err());
    assert!(
        Layer::new(
            Stratum::Harmonics {
                f0_hz: 0.0,
                partials: vec![],
                vibrato: None
            },
            1.0
        )
        .is_err()
    );
    assert!(
        Layer::new(
            Stratum::Wash {
                seed: 0,
                amplitude: -1.0
            },
            1.0
        )
        .is_err()
    );
    assert!(
        Layer::new(
            Stratum::Wash {
                seed: 0,
                amplitude: 0.0
            },
            f32::NAN
        )
        .is_err()
    );

    // A 9 kHz carrier cannot render at 16 kHz.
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
    assert!(hot.render(rate(), secs(0.1)).is_err());
}

#[test]
fn serde_round_trips_and_re_proves_invariants() {
    let probe = island();
    let json = serde_json::to_string(&probe).unwrap();
    assert_eq!(serde_json::from_str::<Probe>(&json).unwrap(), probe);

    // A hand-edited descriptor with an illegal gain fails closed.
    let bad = json.replace(r#""gain":0.5"#, r#""gain":-0.5"#);
    assert!(serde_json::from_str::<Probe>(&bad).is_err());
}

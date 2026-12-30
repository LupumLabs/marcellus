use super::*;

fn advance<'o>(
    state: &mut State<'o>,
    gesture: Gesture,
    cell: usize,
) -> Result<Receipt<'o>, response::Error> {
    Ok(prepare_cell(state, gesture.into(), cell, &mut Budget::new(CELL_WORK))?.commit())
}

pub(super) fn renders() -> &'static [Render; 3] {
    static RENDERS: OnceLock<Result<[Render; 3], RenderError>> = OnceLock::new();
    RENDERS
        .get_or_init(|| {
            Ok([
                render(Gesture::PressRelease)?,
                render(Gesture::StrokeRelease)?,
                render(Gesture::Restrike)?,
            ])
        })
        .as_ref()
        .unwrap()
}

fn peak(samples: &[f32]) -> f64 {
    samples
        .iter()
        .map(|sample| f64::from(sample.abs()))
        .fold(0.0, f64::max)
}

fn close(a: f64, b: f64, tolerance: f64) {
    assert!((a - b).abs() <= tolerance, "{a:.17e} vs {b:.17e}");
}

fn harmonic_power(samples: &[f32], harmonic: usize) -> f64 {
    samples
        .as_chunks::<SCAN_PERIOD>()
        .0
        .iter()
        .map(|block| {
            let mut real = 0.0;
            let mut imaginary = 0.0;
            for (sample, amplitude) in block.iter().enumerate() {
                let angle =
                    std::f64::consts::TAU * f64::from(SCAN_HZ) * harmonic as f64 * sample as f64
                        / f64::from(SAMPLE_RATE);
                real += f64::from(*amplitude) * angle.cos();
                imaginary += f64::from(*amplitude) * angle.sin();
            }
            real * real + imaginary * imaginary
        })
        .sum()
}

#[test]
fn press_height_positive_control_and_transverse_velocity_exact_silence() {
    let press = &renders()[0];
    assert!(peak(&press.height) > 0.01);
    assert!(press.velocity.iter().all(|sample| *sample == 0.0));
}

#[test]
fn stroke_velocity_positive_control_and_height_exact_silence() {
    let stroke = &renders()[1];
    assert!(peak(&stroke.velocity) > 0.01);
    assert!(stroke.height.iter().all(|sample| *sample == 0.0));
}

#[test]
fn actual_pickups_select_the_pressure_fundamental_and_transverse_third_harmonic() {
    for (samples, selected) in [
        (&renders()[0].height, 1),
        (&renders()[1].velocity, 3),
        (&renders()[2].velocity, 3),
    ] {
        let selected_power = harmonic_power(samples, selected);
        for other in 1..=3 {
            if other != selected {
                assert!(selected_power > 100.0 * harmonic_power(samples, other));
            }
        }
    }
}

#[test]
fn renders_are_aligned_finite_bounded_and_share_an_exact_zero_tail() {
    for (gesture, output) in Gesture::ALL.iter().zip(renders()) {
        assert_eq!(output.height.len(), SAMPLE_COUNT);
        assert_eq!(output.velocity.len(), SAMPLE_COUNT);
        for samples in [&output.height, &output.velocity] {
            assert!(samples.iter().all(|sample| sample.is_finite()));
            assert!(peak(samples) <= AUDIO_CEILING);
            assert_eq!(samples[0], 0.0);
            assert_eq!(samples[SAMPLE_COUNT - 1], 0.0);
        }
        println!(
            "{}: height_peak={:.9}, velocity_peak={:.9}",
            gesture.slug(),
            peak(&output.height),
            peak(&output.velocity)
        );
    }
}

#[test]
fn restrike_keeps_the_prefix_and_superposes_on_a_live_release() {
    let stroke = &renders()[1];
    let restrike = &renders()[2];
    let start = RESTRIKE_CELL * CELL_SAMPLES;
    assert_eq!(stroke.height[..start], restrike.height[..start]);
    assert_eq!(stroke.velocity[..start], restrike.velocity[..start]);
    assert!(peak(&stroke.velocity[start..start + CELL_SAMPLES * 5]) > 0.001);
    let before_taper = SAMPLE_COUNT - TAPER_SAMPLES;
    let mut added_peak = 0.0_f64;
    for sample in start..before_taper {
        let expected =
            f64::from(stroke.velocity[sample]) + f64::from(stroke.velocity[sample - start]);
        close(f64::from(restrike.velocity[sample]), expected, 1e-6);
        added_peak = added_peak.max(f64::from(
            (restrike.velocity[sample] - stroke.velocity[sample]).abs(),
        ));
    }
    assert!(added_peak > 0.01);
    assert!(restrike.height.iter().all(|sample| *sample == 0.0));
}

#[test]
fn exact_diagonal_scan_is_110_hz_with_catalogue_harmonics() {
    assert_eq!(SAMPLE_RATE as usize % CELL_RATE, 0);
    assert_eq!(SCAN_PERIOD as u32 * SCAN_HZ % SAMPLE_RATE, 0);
    assert_eq!(diagonal_point(0), diagonal_point(SCAN_PERIOD));
    let quadratures = scan();
    let mut products = [[0.0; MODES]; MODES];
    let mut means = [0.0; MODES];
    for (sample, phase) in quadratures.iter().enumerate() {
        for mode in 0..MODES {
            let harmonic = f64::from(WAVES[mode][0] + WAVES[mode][1]);
            let angle = std::f64::consts::TAU * f64::from(SCAN_HZ) * harmonic * sample as f64
                / f64::from(SAMPLE_RATE);
            close(
                phase[mode][0],
                std::f64::consts::SQRT_2 * angle.cos(),
                1e-12,
            );
            close(
                phase[mode][1],
                std::f64::consts::SQRT_2 * angle.sin(),
                1e-12,
            );
            means[mode] += phase[mode][0];
            for other in 0..MODES {
                products[mode][other] += phase[mode][0] * phase[other][0];
            }
        }
    }
    for mode in 0..MODES {
        close(means[mode], 0.0, 1e-9);
        for (other, product) in products[mode].iter().enumerate() {
            close(
                *product,
                if mode == other {
                    SCAN_PERIOD as f64
                } else {
                    0.0
                },
                1e-8,
            );
        }
    }
}

#[test]
fn pickup_matches_actual_height_and_projected_transverse_surface_velocity() {
    let operator = operator().unwrap();
    let pickup = Pickup::new(&operator).unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    for (mode, value) in values.iter_mut().enumerate() {
        value.height = [0.00001 * (mode + 1) as f64, -0.00002];
        for vertical in 0..4 {
            value.poloidal[vertical] = [0.001 / (vertical + 1) as f64, -0.0005];
            value.transverse[vertical] = [-0.0001, 0.0002 / (vertical + 1) as f64];
        }
    }
    let frame = pickup.frame(&values);
    let transverse = values.map(|value| ModeCoefficients {
        transverse: value.transverse,
        ..ModeCoefficients::ZERO
    });
    for sample in [0, 1, 97, 1379, 4799] {
        let point = diagonal_point(sample);
        let expected_height = operator.readout(&values, point, 1.0).unwrap().height;
        let expected_velocity = operator.readout(&transverse, point, 1.0).unwrap().velocity;
        let actual = frame.read(&quadratures(point));
        close(actual[0], expected_height, 1e-16);
        close(
            actual[1],
            (expected_velocity[1] - expected_velocity[0]) * std::f64::consts::FRAC_1_SQRT_2,
            1e-16,
        );
    }
}

#[test]
fn scalar_cell_polynomial_matches_actual_receipt_samples() {
    let operator = operator().unwrap();
    let pickup = Pickup::new(&operator).unwrap();
    for gesture in Gesture::ALL {
        let mut state = operator.rest(0.0).unwrap();
        for cell in 0..8 {
            let receipt = advance(&mut state, gesture, cell).unwrap();
            let pickups = CellPickups::new(&pickup, &receipt);
            for theta in [0.0, 0.01, 1.0 / 3.0, 0.5, 0.99, 1.0] {
                let actual = pickups.sample(theta);
                let expected = pickup.frame(&receipt.sample(theta).unwrap());
                for (actual, expected) in [
                    (actual.height, expected.height),
                    (actual.velocity, expected.velocity),
                ] {
                    for mode in 0..MODES {
                        for phase in 0..2 {
                            close(actual[mode][phase], expected[mode][phase], 1e-16);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn recipes_are_bounded_pure_and_release_to_zero() {
    let operator = operator().unwrap();
    for gesture in Gesture::ALL {
        for cell in 0..=CELL_COUNT {
            let loads = loads(gesture.into(), cell);
            for (mode, load) in loads.iter().enumerate() {
                let active_mode = if gesture == Gesture::PressRelease {
                    0
                } else {
                    2
                };
                if mode != active_mode {
                    assert_eq!(*load, Traction::ZERO);
                }
                for phase in 0..2 {
                    assert!(load.normal[phase].abs() <= NORMAL_PA.abs());
                    assert!(load.shear.iter().all(|axis| axis[phase].abs() <= 0.5));
                    match gesture {
                        Gesture::PressRelease => assert_eq!(load.shear, [[0.0; 2]; 2]),
                        Gesture::StrokeRelease | Gesture::Restrike => {
                            assert_eq!(load.normal, [0.0; 2]);
                            let wave = operator.matrices(mode).unwrap().wave();
                            assert_eq!(
                                wave[0] * load.shear[0][phase] + wave[1] * load.shear[1][phase],
                                0.0
                            );
                        }
                    }
                }
            }
        }
        assert_eq!(loads(gesture.into(), CELL_COUNT), [Traction::ZERO; MODES]);
    }
    assert_eq!(loads(Score::Stroke, 20), [Traction::ZERO; MODES]);
    assert_eq!(loads(Score::Press, 30), [Traction::ZERO; MODES]);
    for cell in 0..=20 {
        assert_eq!(
            loads(Score::RestrikeAt(RESTRIKE_CELL), RESTRIKE_CELL + cell),
            loads(Score::Stroke, cell)
        );
    }
}

#[test]
fn paired_strokes_use_canonical_loads_and_share_the_zero_load_cut() {
    let strokes = [
        (Stroke::Neutral, 0.0),
        (Stroke::Positive, 1.0),
        (Stroke::Negative, -1.0),
    ];
    for (prior, prior_sign) in strokes {
        for (edit, edit_sign) in strokes {
            let score = Score::PairedStroke { prior, edit };
            for cell in 0..=CELL_COUNT {
                let (sign, offset) = if cell < RESTRIKE_CELL {
                    (prior_sign, cell)
                } else {
                    (edit_sign, cell - RESTRIKE_CELL)
                };
                for (actual, canonical) in loads(score, cell)
                    .into_iter()
                    .zip(loads(Score::Stroke, offset))
                {
                    assert_eq!(actual.normal, [0.0; 2]);
                    for (actual, canonical) in actual
                        .shear
                        .into_iter()
                        .flatten()
                        .zip(canonical.shear.into_iter().flatten())
                    {
                        let expected = sign * canonical;
                        let expected = if expected == 0.0 { 0.0 } else { expected };
                        assert_eq!(
                            actual.to_bits(),
                            expected.to_bits(),
                            "{prior:?} {edit:?} cell {cell}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn actual_transverse_release_dissipates_energy_without_height_leakage() {
    let operator = operator().unwrap();
    let mut state = operator.rest(0.0).unwrap();
    let mut previous_energy = 0.0;
    let mut released_energy = 0.0;
    let mut transverse_work = 0.0;
    for cell in 0..=RESTRIKE_CELL {
        let receipt = advance(&mut state, Gesture::StrokeRelease, cell).unwrap();
        let diagnostics = receipt.diagnostics();
        let energy = diagnostics.endpoint_energy.total();
        assert!(energy.is_finite() && energy <= ENERGY_CEILING_J_M2);
        assert_eq!(diagnostics.endpoint_energy.potential, 0.0);
        assert_eq!(diagnostics.stage_work.normal, 0.0);
        assert_eq!(diagnostics.stage_work.longitudinal, 0.0);
        transverse_work += diagnostics.stage_work.transverse;
        for value in state.values() {
            assert_eq!(value.height, [0.0; 2]);
            assert_eq!(value.poloidal, [[0.0; 2]; MAX_VERTICAL]);
        }
        if cell >= 20 {
            assert!(energy <= previous_energy + 1e-18);
        }
        if cell == 19 {
            released_energy = energy;
        }
        previous_energy = energy;
    }
    assert!(transverse_work > 0.0);
    assert!(released_energy > previous_energy && previous_energy > 1e-12);
    println!(
        "stroke release energy: initial={released_energy:.12e} J/m2, at restrike={previous_energy:.12e} J/m2"
    );
}

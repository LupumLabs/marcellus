use super::*;

#[test]
fn positive_subnormal_admission_and_numerical_range_refusal_are_distinct() {
    let mut words = parameters().bits();
    words[5] = 1;
    let p = Parameters::from_bits(words).unwrap();
    assert_eq!(p.bits()[5], 1);
    assert!(matches!(
        Operator::new(p, VerticalOrder::STARTING),
        Err(Error::Range(_))
    ));
    for i in 0..6 {
        for bad in [
            0,
            1_u64 << 63,
            (-1.0_f64).to_bits(),
            f64::INFINITY.to_bits(),
            f64::NAN.to_bits(),
        ] {
            let mut words = parameters().bits();
            words[i] = bad;
            assert!(matches!(Parameters::from_bits(words),Err(Error::Parameter(j)) if j==i));
        }
    }
}

#[test]
fn drop_cancel_owner_work_and_storage_refusals_preserve_source() {
    let op = operator(2);
    let other = operator(2);
    let mut state = op.rest(2.0).unwrap();
    let cell = op
        .traction_cell(
            2.0,
            0.03125,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        )
        .unwrap();
    let mut credits = budget();
    let before = credits.remaining();
    let prepared = state
        .prepare(&cell, Method::RadauIIA, Limits::default(), &mut credits)
        .unwrap();
    let captured = prepared.capture(0, 1, 1, Equation::Kinematic).unwrap();
    assert_eq!(captured.parameters, parameters().bits());
    drop(prepared);
    assert_eq!(*state.values(), [ModeCoefficients::ZERO; MODES]);
    assert_eq!(state.time(), 2.0);
    assert_eq!(state.steps(), 0);
    assert!(credits.remaining() < before);
    state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut credits,
        )
        .unwrap()
        .cancel();
    let wrong = other
        .traction_cell(
            2.0,
            0.03125,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        )
        .unwrap();
    let before = credits.remaining();
    assert!(matches!(
        state.prepare(
            &wrong,
            Method::BackwardEuler,
            Limits::default(),
            &mut credits
        ),
        Err(Error::Owner)
    ));
    assert_eq!(credits.remaining(), before - 1);
    let mut exhausted = Budget::new(20);
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, Limits::default(), &mut exhausted),
        Err(Error::Work)
    ));
    assert!(exhausted.remaining() < 20);
    let cancel = Cancellation::default();
    cancel.cancel();
    let mut cancelled = Budget::with_cancellation(100, cancel);
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, Limits::default(), &mut cancelled),
        Err(Error::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 99);
    let limits = Limits {
        workspace_values: 4095,
        ..Limits::default()
    };
    assert!(matches!(
        state.prepare(&cell, Method::RadauIIA, limits, &mut credits),
        Err(Error::Storage { .. })
    ));
    assert_eq!(state.steps(), 0);
    assert_eq!(state.time(), 2.0);
}

#[test]
fn inactive_nonfinite_time_and_capture_bounds_are_checked() {
    let op = Operator::new(parameters(), VerticalOrder::STARTING).unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].poloidal[2][0] = 1.0;
    assert!(matches!(op.state(values, 0.0), Err(Error::Coefficient)));
    values = [ModeCoefficients::ZERO; MODES];
    values[1].height[0] = f64::NAN;
    assert!(matches!(op.state(values, 0.0), Err(Error::Coefficient)));
    assert!(
        op.traction_cell(1e30, 0.01, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
            .is_err()
    );
    let mut state = op.rest(0.0).unwrap();
    let cell = op
        .traction_cell(0.0, 0.1, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let prepared = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap();
    for (m, p, s, e) in [
        (3, 0, 0, Equation::Kinematic),
        (0, 2, 0, Equation::Kinematic),
        (0, 0, 1, Equation::Kinematic),
        (0, 0, 0, Equation::Poloidal(2)),
        (0, 0, 0, Equation::Transverse(1)),
    ] {
        assert!(prepared.capture(m, p, s, e).is_none());
    }
    let expected = *prepared.receipt().endpoint();
    let receipt = prepared.commit();
    assert_eq!(state.steps(), 1);
    assert_eq!(*state.values(), expected);
    assert_eq!(state.time(), receipt.stage_times()[0]);
}

#[test]
fn layout_and_rounded_absolute_clock_keep_bounded_explicit_meanings() {
    assert_eq!(std::mem::size_of::<Coefficients>(), 102 * 8);
    assert!(std::mem::size_of::<Operator>() < 8192);
    assert!(std::mem::size_of::<Receipt<'_>>() < 8192);
    assert!(std::mem::size_of::<Prepared<'_, '_>>() < 8192);
    let op = operator(2);
    let start = 2.0_f64.powi(52);
    let mut state = op.rest(start).unwrap();
    let cell = op
        .traction_cell(start, 1.5, [Traction::ZERO; MODES], [Traction::ZERO; MODES])
        .unwrap();
    let receipt = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut budget(),
        )
        .unwrap()
        .commit();
    assert!(receipt.diagnostics().stage_clock_nonzero[0]);
    assert_eq!(receipt.duration(), 1.5);
    assert_ne!(state.time() - start, receipt.duration());
    let words = receipt.capture(0, 0, 0, Equation::Kinematic).unwrap();
    assert_eq!(words.start, start.to_bits());
    assert_eq!(words.duration, 1.5_f64.to_bits());
}

// Independent elementwise capture oracle. It uses public receipt views, not
// production copy helpers, and retains every original signed-zero word.
fn expected_capture(
    receipt: &Receipt<'_>,
    mode: usize,
    phase: usize,
    stage: usize,
    equation: Equation,
) -> Option<RowWords> {
    let order = receipt.operator().order();
    if mode >= MODES || phase >= 2 || stage >= receipt.method().stages() {
        return None;
    }
    match equation {
        Equation::Poloidal(i) if i >= order.poloidal() => return None,
        Equation::Transverse(i) if i >= order.transverse() => return None,
        _ => (),
    }
    let mut source_poloidal = [0; MAX_VERTICAL];
    let mut source_transverse = source_poloidal;
    let mut stage_poloidal = [[0; MAX_VERTICAL]; 2];
    let mut stage_transverse = stage_poloidal;
    let mut stage_height = [0; 2];
    for (i, source) in source_poloidal.iter_mut().enumerate() {
        *source = receipt.source()[mode].poloidal[i][phase].to_bits();
        source_transverse[i] = receipt.source()[mode].transverse[i][phase].to_bits();
    }
    for (s, values) in receipt.stages().iter().enumerate() {
        stage_height[s] = values[mode].height[phase].to_bits();
        for i in 0..MAX_VERTICAL {
            stage_poloidal[s][i] = values[mode].poloidal[i][phase].to_bits();
            stage_transverse[s][i] = values[mode].transverse[i][phase].to_bits();
        }
    }
    let mut original_load = [[[0; 2]; 3]; 2];
    for (end, loads) in [receipt.start_load(), receipt.end_load()]
        .into_iter()
        .enumerate()
    {
        let components = [
            loads[mode].normal,
            loads[mode].shear[0],
            loads[mode].shear[1],
        ];
        for (component, values) in components.iter().enumerate() {
            for (p, value) in values.iter().enumerate() {
                original_load[end][component][p] = value.to_bits();
            }
        }
    }
    let endpoint = receipt.start() + receipt.duration();
    Some(RowWords {
        parameters: receipt.operator().parameters().bits(),
        integer_wave: WAVES[mode],
        order: [order.poloidal(), order.transverse()],
        temporal: receipt.method().descriptor(),
        equation,
        phase,
        stage,
        start: receipt.start().to_bits(),
        duration: receipt.duration().to_bits(),
        stage_times: [receipt.stage_times()[0].to_bits(), endpoint.to_bits()],
        source_poloidal,
        source_transverse,
        source_height: receipt.source()[mode].height[phase].to_bits(),
        stage_poloidal,
        stage_transverse,
        stage_height,
        original_load,
    })
}

#[test]
fn normalized_capture_preserves_all_original_words_and_selector_refusals() {
    for order in [
        VerticalOrder::STARTING,
        VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap(),
    ] {
        let op = Operator::new(parameters(), order).unwrap();
        for method in [Method::BackwardEuler, Method::RadauIIA] {
            let mut initial = [ModeCoefficients::ZERO; MODES];
            let mut start = [Traction::ZERO; MODES];
            let mut end = start;
            for m in 0..MODES {
                initial[m].height = [0.001 * (m + 1) as f64, -0.002 * (m + 1) as f64];
                for i in 0..MAX_VERTICAL {
                    for p in 0..2 {
                        let magnitude = 0.0001 * (m + 1) as f64 / (i + p + 1) as f64;
                        initial[m].poloidal[i][p] = if i < order.poloidal() {
                            magnitude
                        } else {
                            -0.0
                        };
                        initial[m].transverse[i][p] = if i < order.transverse() {
                            -magnitude
                        } else {
                            -0.0
                        };
                    }
                }
                start[m] = Traction {
                    normal: [0.001 * (m + 1) as f64, -0.002],
                    shear: [[0.0003, -0.0004], [-0.0005, 0.0006]],
                };
                end[m] = Traction {
                    normal: [-0.002, 0.003 * (m + 1) as f64],
                    shear: [[-0.0007, 0.0008], [0.0009, -0.001]],
                };
            }
            start[2].shear[1][1] = -0.0;
            end[1].normal[0] = -0.0;
            let mut state = op.state(initial, -0.25).unwrap();
            let cell = op.traction_cell(-0.25, 1.0 / 32.0, start, end).unwrap();
            let prepared = state
                .prepare(&cell, method, Limits::default(), &mut budget())
                .unwrap();
            let mut equations = vec![Equation::Kinematic];
            for i in 0..=MAX_VERTICAL {
                equations.push(Equation::Poloidal(i));
                equations.push(Equation::Transverse(i));
            }
            equations.push(Equation::Poloidal(usize::MAX));
            equations.push(Equation::Transverse(usize::MAX));
            for mode in [0, 1, 2, MODES, usize::MAX] {
                for phase in [0, 1, 2, usize::MAX] {
                    for stage in [0, 1, 2, usize::MAX] {
                        for &equation in &equations {
                            let expected =
                                expected_capture(prepared.receipt(), mode, phase, stage, equation);
                            assert_eq!(
                                prepared.capture(mode, phase, stage, equation),
                                expected,
                                "{order:?} {method:?} {mode} {phase} {stage} {equation:?}"
                            );
                            assert_eq!(
                                prepared.receipt().capture(mode, phase, stage, equation),
                                expected
                            );
                        }
                    }
                }
            }
            let before = prepared
                .capture(2, 1, method.stages() - 1, Equation::Kinematic)
                .unwrap();
            if method == Method::BackwardEuler {
                assert_eq!(before.stage_poloidal[1], [0; MAX_VERTICAL]);
                assert_eq!(before.stage_transverse[1], [0; MAX_VERTICAL]);
                assert_eq!(before.stage_height[1], 0);
            }
            assert_eq!(before.original_load[0][2][1], (-0.0_f64).to_bits());
            let receipt = prepared.commit();
            assert_eq!(
                receipt.capture(2, 1, method.stages() - 1, Equation::Kinematic),
                Some(before)
            );
            assert_eq!(receipt.source(), &initial);
            assert_eq!(state.steps(), 1);
        }
    }
}

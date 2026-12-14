use navier_tunnel::{
    AxisBounds, Domain, FIRST_GATE_LENGTH_DENOMINATOR, Face, FirstEventRefusal, FirstFinishClass,
    FirstGateCell, FirstGateRefusal, FirstGateRequest, Flow, Grid, LOCAL_VELOCITY_SCALE,
    LocalVelocityBasisCurrent, LocalVelocityError, LocalVelocityImpedance,
    LocalVelocityImpedanceError, LocalVelocityPrimal, Probe, ProbeConfig, ProbeTerminal,
    SolverOptions, VelocityComponent, solve,
};

const COMMAND: f64 = 0.125;
const CONFIG: ProbeConfig = ProbeConfig {
    start_m: [0.9375, 0.5, 0.5],
    finish_x_m: 1.4375,
    target_y_m: 0.5,
    gate_half_width_m: 0.1875,
    max_lateral_velocity_m_s: 0.25,
    tick_s: 0.625,
    horizon_s: 1.0,
};

fn flow(dimensions: [usize; 3], size: f64, obstacle: Option<[usize; 3]>, inlet: f64) -> Flow {
    let grid = Grid::new([0.0; 3], dimensions, size).unwrap();
    let mut mask = vec![false; grid.cell_count()];
    if let Some(obstacle) = obstacle {
        mask[grid.index(obstacle).unwrap()] = true;
    }
    solve(
        Domain::new(grid, mask).unwrap(),
        inlet,
        SolverOptions::default(),
    )
    .unwrap()
}

fn obstacle_flow() -> Flow {
    flow([4, 3, 1], 1.0, Some([1, 2, 0]), 1.0)
}

fn row_impedance(flow: &Flow) -> LocalVelocityImpedance<'_> {
    let d = i64::from(LOCAL_VELOCITY_SCALE);
    let circulation = -d / 6;
    let currents = [
        ([0, 0, 0], Face::XMax, [d + circulation, circulation]),
        ([1, 0, 0], Face::XMax, [circulation, d + circulation]),
        ([2, 0, 0], Face::YMax, [circulation; 2]),
        ([1, 1, 0], Face::XMax, [-circulation; 2]),
        ([0, 1, 0], Face::XMax, [-circulation; 2]),
        ([0, 0, 0], Face::YMax, [-circulation; 2]),
    ];
    let currents =
        currents.map(|(cell, face, words)| LocalVelocityBasisCurrent { cell, face, words });
    flow.domain()
        .prepare_local_velocity_impedance([1, 0, 0], VelocityComponent::X, &currents)
        .unwrap()
}

fn row<'a>(impedance: Option<&'a LocalVelocityImpedance<'a>>) -> [FirstGateCell<'a>; 2] {
    [
        FirstGateCell {
            radii: [12, 12, 0],
            impedances: [None; 3],
        },
        FirstGateCell {
            radii: [11, 12, 0],
            impedances: [impedance, None, None],
        },
    ]
}

fn prepare_primal<'domain, 'words>(
    flow: &'domain Flow,
    words: &'words [i64],
) -> LocalVelocityPrimal<'domain, 'words> {
    flow.domain()
        .prepare_local_velocity()
        .unwrap()
        .prepare_primal(words)
        .unwrap()
}

fn request<'a>(
    primal: &'a LocalVelocityPrimal<'a, 'a>,
    cells: &'a [FirstGateCell<'a>],
) -> FirstGateRequest<'a> {
    FirstGateRequest {
        primal,
        cells,
        time_denominator: 16,
        earliest_tick: 4,
        latest_tick: 9,
    }
}

#[test]
fn obstacle_flow_certifies_hit_miss_and_overlap_refusal() {
    let flow = obstacle_flow();
    let words = flow.quantized_correction().unwrap();
    let primal = prepare_primal(&flow, &words);
    let impedance = row_impedance(&flow);
    let cells = row(Some(&impedance));
    let request = request(&primal, &cells);

    for (target_y_m, gate_half_width_m, expected) in [
        (0.5, 0.1875, Some(FirstFinishClass::GateHit)),
        (0.75, 0.125, Some(FirstFinishClass::GateMiss)),
        (0.625, 0.125, None),
    ] {
        let mut probe = Probe::new(
            &flow,
            ProbeConfig {
                target_y_m,
                gate_half_width_m,
                ..CONFIG
            },
        )
        .unwrap();
        let start = probe.observe();
        let result = probe.certify_first_gate(COMMAND, request);
        assert_eq!(probe.observe(), start);
        let replay = probe.step(COMMAND).unwrap();
        assert_eq!(replay.cell, [1, 0, 0]);
        if let Some(class) = expected {
            let certificate = result.unwrap();
            assert_eq!(certificate.class(), class);
            assert_eq!(certificate.native_observation(), replay);
            let bounds = certificate.bounds();
            assert_eq!(bounds.finish, 24_117_248);
            assert_eq!(
                (
                    bounds.earliest_tick,
                    bounds.latest_tick,
                    bounds.horizon_tick
                ),
                (4, 9, 16)
            );
            assert_eq!(
                bounds.x,
                AxisBounds {
                    start: 15_728_640,
                    corridor_lower: 0,
                    corridor_upper: 33_554_432,
                    velocity_lower: 16_777_216,
                    velocity_upper: 23_413_609,
                }
            );
            assert_eq!(
                bounds.y,
                AxisBounds {
                    start: 8_388_608,
                    corridor_lower: 0,
                    corridor_upper: 16_777_216,
                    velocity_lower: -3_756_254,
                    velocity_upper: 2_097_152,
                }
            );
            assert_eq!(
                replay.outcome.unwrap().terminal,
                ProbeTerminal::Finished {
                    gate_hit: class == FirstFinishClass::GateHit
                }
            );
            assert_eq!(
                probe.certify_first_gate(COMMAND, request),
                Err(FirstGateRefusal::NotAtEpisodeStart)
            );
            probe.reset();
            assert_eq!(probe.certify_first_gate(COMMAND, request), Ok(certificate));
        } else {
            assert_eq!(
                result,
                Err(FirstGateRefusal::FirstEvent(
                    FirstEventRefusal::UncertifiedGate
                ))
            );
            assert_eq!(
                replay.outcome.unwrap().terminal,
                ProbeTerminal::Finished { gate_hit: true }
            );
        }
    }
}

#[test]
fn tight_face_radius_requires_the_same_domains_impedance() {
    let flow = obstacle_flow();
    let words = flow.quantized_correction().unwrap();
    let primal = prepare_primal(&flow, &words);
    let probe = Probe::new(&flow, CONFIG).unwrap();
    let direct = row(None);
    let foreign_flow = obstacle_flow();
    let foreign_impedance = row_impedance(&foreign_flow);
    let foreign = row(Some(&foreign_impedance));
    for (cells, error) in [
        (&direct, LocalVelocityError::RadiusTooSmall.into()),
        (&foreign, LocalVelocityImpedanceError::ProbeMismatch),
    ] {
        assert_eq!(
            probe.certify_first_gate(COMMAND, request(&primal, cells)),
            Err(FirstGateRefusal::LocalVelocity {
                cell: [1, 0, 0],
                component: VelocityComponent::X,
                error
            })
        );
    }
}

#[test]
fn direct_face_bounds_refuse_a_primal_from_an_identical_foreign_domain() {
    let flow = obstacle_flow();
    let foreign_flow = obstacle_flow();
    let words = flow.quantized_correction().unwrap();
    let local_primal = prepare_primal(&flow, &words);
    let foreign_primal = prepare_primal(&foreign_flow, &words);
    let cells = [FirstGateCell {
        radii: [12, 12, 0],
        impedances: [None; 3],
    }; 2];
    let probe = Probe::new(&flow, CONFIG).unwrap();
    let local = probe
        .certify_first_gate(COMMAND, request(&local_primal, &cells))
        .unwrap();
    assert_eq!(local.class(), FirstFinishClass::GateHit);
    assert_eq!(
        probe.certify_first_gate(COMMAND, request(&foreign_primal, &cells)),
        Err(FirstGateRefusal::PrimalDomainMismatch)
    );
}

#[test]
fn refuses_an_uncovered_or_inactive_voxel_row() {
    let flow = obstacle_flow();
    let words = flow.quantized_correction().unwrap();
    let primal = prepare_primal(&flow, &words);
    let cells = [FirstGateCell {
        radii: [12, 12, 0],
        impedances: [None; 3],
    }; 2];
    let probe = Probe::new(&flow, CONFIG).unwrap();
    assert_eq!(
        probe.certify_first_gate(COMMAND, request(&primal, &cells[..1])),
        Err(FirstGateRefusal::InvalidCorridor)
    );
    let probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.9375, 2.5, 0.5],
            ..CONFIG
        },
    )
    .unwrap();
    assert_eq!(
        probe.certify_first_gate(COMMAND, request(&primal, &cells)),
        Err(FirstGateRefusal::InactiveCell { cell: [1, 2, 0] })
    );
}

#[test]
fn refuses_unrepresentable_setup_and_brackets_outside_the_first_hold() {
    let flow = obstacle_flow();
    let words = flow.quantized_correction().unwrap();
    let primal = prepare_primal(&flow, &words);
    let cells = row(None);
    let request = request(&primal, &cells);
    let probe = Probe::new(
        &flow,
        ProbeConfig {
            tick_s: 0.5625_f64.next_down(),
            ..CONFIG
        },
    )
    .unwrap();
    assert_eq!(
        probe.certify_first_gate(COMMAND, request),
        Err(FirstGateRefusal::BeyondFirstHold)
    );

    let probe = Probe::new(
        &flow,
        ProbeConfig {
            horizon_s: 0.1,
            ..CONFIG
        },
    )
    .unwrap();
    // The ordinary product rounds to one. The exact binary64 horizon is
    // slightly greater than one tenth of a second.
    assert_eq!(
        probe.certify_first_gate(
            COMMAND,
            FirstGateRequest {
                time_denominator: 10,
                ..request
            }
        ),
        Err(FirstGateRefusal::UnrepresentableHorizon)
    );

    let probe = Probe::new(
        &flow,
        ProbeConfig {
            start_m: [0.9375, 0.5_f64.next_up(), 0.5],
            ..CONFIG
        },
    )
    .unwrap();
    assert_eq!(
        probe.certify_first_gate(COMMAND, request),
        Err(FirstGateRefusal::UnrepresentableWords)
    );
    assert_eq!(
        probe.certify_first_gate(f64::NAN, request),
        Err(FirstGateRefusal::InvalidAction)
    );
}

#[test]
fn refuses_when_rounded_native_gate_disagrees_with_the_exact_gate() {
    let flow = flow([2, 1, 1], 512.0, None, 1.0);
    let primal = prepare_primal(&flow, &[0; 2]);
    let word = 1.0 / FIRST_GATE_LENGTH_DENOMINATOR as f64;
    let config = ProbeConfig {
        start_m: [0.5, 1.0, 1.0],
        finish_x_m: 1.5 - word,
        target_y_m: 129.0 + word,
        gate_half_width_m: 128.0,
        tick_s: 1.25,
        horizon_s: 2.0,
        ..CONFIG
    };
    let mut probe = Probe::new(&flow, config).unwrap();
    let ticks_per_second = FIRST_GATE_LENGTH_DENOMINATOR as u32;
    let request = FirstGateRequest {
        primal: &primal,
        cells: &[FirstGateCell {
            radii: [0; 3],
            impedances: [None; 3],
        }],
        time_denominator: ticks_per_second,
        earliest_tick: ticks_per_second - 2,
        latest_tick: ticks_per_second - 1,
    };
    // The exact centre error is 128 + word². Native publishes it rounded to 128.
    assert_eq!(
        probe.certify_first_gate(word, request),
        Err(FirstGateRefusal::ReplayTerminal {
            expected: FirstFinishClass::GateMiss,
            terminal: Some(ProbeTerminal::Finished { gate_hit: true }),
        })
    );
    assert_eq!(
        probe.step(word).unwrap().outcome.unwrap().target_error_m,
        128.0
    );
}

#[test]
fn requires_the_published_clock_to_fit_the_checked_bracket() {
    let flow = flow([2, 1, 1], 2.0, None, 10.0);
    let primal = prepare_primal(&flow, &[0; 2]);
    let config = ProbeConfig {
        start_m: [0.5; 3],
        finish_x_m: 1.5,
        ..CONFIG
    };
    let probe = Probe::new(&flow, config).unwrap();
    let request = FirstGateRequest {
        primal: &primal,
        cells: &[FirstGateCell {
            radii: [0; 3],
            impedances: [None; 3],
        }],
        time_denominator: 100,
        earliest_tick: 9,
        latest_tick: 10,
    };
    // The real finish is at 1/10. Its binary64 publication is just above it.
    assert_eq!(
        probe.certify_first_gate(0.0, request),
        Err(FirstGateRefusal::ReplayTimeOutsideBracket)
    );
    let result = probe
        .certify_first_gate(
            0.0,
            FirstGateRequest {
                latest_tick: 11,
                ..request
            },
        )
        .unwrap();
    assert_eq!(result.class(), FirstFinishClass::GateHit);
    assert_eq!(result.native_observation().elapsed_s, 0.1);

    let exact = Probe::new(
        &flow,
        ProbeConfig {
            finish_x_m: 1.75,
            ..config
        },
    )
    .unwrap();
    let result = exact
        .certify_first_gate(
            0.0,
            FirstGateRequest {
                time_denominator: 8,
                earliest_tick: 1,
                latest_tick: 1,
                ..request
            },
        )
        .unwrap();
    assert_eq!(result.native_observation().elapsed_s, 0.125);
}

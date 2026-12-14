use super::super::*;
use super::*;
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn word(bits: u64) -> Q {
    let exponent = ((bits >> 52) & 2047) as i32;
    assert_ne!(exponent, 2047);
    let fraction = bits & ((1_u64 << 52) - 1);
    let significand = fraction | if exponent == 0 { 0 } else { 1_u64 << 52 };
    let mut numerator = BigInt::from(significand);
    if bits >> 63 != 0 {
        numerator = -numerator;
    }
    let shift = if exponent == 0 {
        -1074
    } else {
        exponent - 1075
    };
    if shift < 0 {
        Q::new(numerator, BigInt::from(1) << (-shift as usize))
    } else {
        Q::from_integer(numerator << shift as usize)
    }
}

fn q(value: f64) -> Q {
    word(value.to_bits())
}

fn integer(value: i32) -> Q {
    Q::from_integer(BigInt::from(value))
}

/// Independent coordinate carrier. No native selector, gather, derivative,
/// rounded diagnostic or new row constructor is used by the rational oracle.
#[derive(Clone, Copy)]
struct Coordinates {
    shape: [usize; 3],
}

impl Coordinates {
    fn cell(self, [x, y, z]: [usize; 3]) -> usize {
        x + self.shape[0] * (y + self.shape[1] * z)
    }

    fn face(self, component: usize, [x, y, z]: [usize; 3]) -> usize {
        let [nx, ny, nz] = self.shape;
        let n = nx * ny * nz;
        match component {
            0 => self.cell([x, y, z]),
            1 => n + x + nx * (y + (ny - 1) * z),
            2 => n + nx * (ny - 1) * nz + self.cell([x, y, z]),
            _ => unreachable!(),
        }
    }

    fn sample(self, u: &[f64], component: usize, point: [isize; 3]) -> Q {
        let rows = self.shape[1] as isize - isize::from(component == 1);
        if point[1] < 0 || point[1] >= rows {
            return integer(0);
        }
        q(u[self.face(
            component,
            [
                point[0].rem_euclid(self.shape[0] as isize) as usize,
                point[1] as usize,
                point[2].rem_euclid(self.shape[2] as isize) as usize,
            ],
        )])
    }

    fn spatial(
        self,
        u: &[f64],
        p: &[f64],
        c: [f64; 3],
        rates: [f64; 3],
        a: usize,
        point: [usize; 3],
    ) -> Q {
        let k = self.face(a, point);
        let center = q(u[k]);
        let rows = self.shape[1] - usize::from(a == 1);
        let mut convection = integer(0);
        let mut viscosity = integer(0);
        for b in 0..3 {
            for forward in [false, true] {
                let wall =
                    b == 1 && ((!forward && point[1] == 0) || (forward && point[1] + 1 == rows));
                let flux = if wall {
                    if a == 1 {
                        &center * &center / integer(4)
                    } else {
                        integer(0)
                    }
                } else {
                    let mut lo = point.map(|value| value as isize);
                    if !forward {
                        lo[b] -= 1;
                    }
                    let mut hi = lo;
                    hi[b] += 1;
                    let mut across = lo;
                    across[a] += 1;
                    (self.sample(u, b, lo) + self.sample(u, b, across))
                        * (self.sample(u, a, lo) + self.sample(u, a, hi))
                        / integer(4)
                };
                convection += q(c[b]) * flux * integer(if forward { 1 } else { -1 });
                let mut neighbor = point.map(|value| value as isize);
                neighbor[b] += if forward { 1 } else { -1 };
                let value = if wall && a != 1 {
                    -center.clone()
                } else {
                    self.sample(u, a, neighbor)
                };
                viscosity += q(rates[b]) * (value - &center);
            }
        }
        let mut head = point;
        head[a] = (head[a] + 1) % self.shape[a];
        let gradient = q(c[a]) * (q(p[self.cell(head)]) - q(p[self.cell(point)]));
        convection - viscosity + gradient
    }
}

fn limits() -> ChannelTransportLimits3 {
    ChannelTransportLimits3 {
        flow: ChannelLimits3 {
            workspace_values: 1_000,
            source_divergence: 1.0,
            momentum: 1.0,
            divergence: 1.0,
            velocity_imaginary: 1.0,
            pressure_imaginary: 1.0,
            clock_error: 1.0,
            residual_work: 1.0,
            pressure_work: 1.0,
            external_work: 1.0,
            temporal_loss: 1.0,
            viscous_loss: 1.0,
            wall_momentum: 1.0,
            momentum_balance: 1.0,
            work_balance: 1.0,
            reconstruction: 1.0,
            derivative_rounding: 1.0,
        },
        max_iterations: 1,
        outgoing_cfl: 0.25,
        divergence_inheritance: 1.0,
        absolute_divergence_work: 1.0,
        convection_pairing: 1.0,
        cut_balance: 1.0,
        residual_rounding: 1.0,
    }
}

fn pair<'a>(op: &'a ChannelStokes3, u: Vec<f64>, p: Vec<f64>, time: f64) -> ChannelPair3<'a> {
    ChannelPair3 {
        velocity: op.velocity(u).unwrap(),
        pressure: op.pressure(p).unwrap(),
        time,
    }
}

fn snapshot(prepared: &PreparedChannelTransport3<'_, '_>) -> (String, Vec<usize>) {
    let mut allocations = vec![
        std::ptr::from_ref(&*prepared.state) as usize,
        prepared.state.current.pair.velocity.values.as_ptr() as usize,
        prepared.state.current.pair.pressure.values.as_ptr() as usize,
        prepared.candidate.pair.velocity.values.as_ptr() as usize,
        prepared.candidate.pair.pressure.values.as_ptr() as usize,
    ];
    if let Some(previous) = &prepared.state.previous {
        allocations.push(previous.pair.velocity.values.as_ptr() as usize);
        allocations.push(previous.pair.pressure.values.as_ptr() as usize);
    }
    if let Some(first) = &prepared.receipt.intermediate {
        allocations.push(first.velocity.values.as_ptr() as usize);
        allocations.push(first.pressure.values.as_ptr() as usize);
    }
    for stage in 0..prepared.receipt.forcing.method().stages() {
        allocations.push(prepared.receipt.forcing.at(stage).unwrap().values.as_ptr() as usize);
    }
    // Debug covers the complete finite fixture (including limits, diagnostics,
    // journal and metadata); allocation identities additionally detect replacement.
    (format!("{prepared:?}"), allocations)
}

fn with_prepared(
    ny: usize,
    method: ChannelMethod3,
    inspect: impl FnOnce(&mut PreparedChannelTransport3<'_, '_>),
) {
    let n = 12 * ny;
    let m = 24 * ny + 12 * (ny - 1);
    let mut op = ChannelStokes3::new(
        [3, ny, 4],
        [3.0, 1.0, 2.0],
        0.25,
        GridLimits { cells: n, faces: m },
    )
    .unwrap();
    op.inverse = [1.25, 2.5, 0.75];
    op.rates = [0.375, 1.125, 0.625];
    op.volume = 0.09375;
    let old: Vec<_> = (0..m).map(|i| (i as f64 - 13.0) / 64.0).collect();
    let first: Vec<_> = (0..m).map(|i| ((i * 7 % 19) as f64 - 9.0) / 8.0).collect();
    let second: Vec<_> = (0..m)
        .map(|i| ((i * 11 % 23) as f64 - 10.0) / 16.0)
        .collect();
    let force1: Vec<_> = (0..m).map(|i| 0.3125 + i as f64 / 128.0).collect();
    let force2: Vec<_> = (0..m).map(|i| -0.4375 - i as f64 / 256.0).collect();
    let mut p1: Vec<_> = (0..n).map(|i| (i as f64 - 3.0) / 32.0).collect();
    let mut p2: Vec<_> = (0..n).map(|i| (5.0 - i as f64) / 16.0).collect();
    p1[0] = 0.0;
    p2[0] = 0.0;
    let source_time = 0.125;
    let dt = 0.01;
    let end = source_time + dt;
    let middle = if method == ChannelMethod3::RadauIIA {
        source_time + dt / 3.0
    } else {
        end
    };
    let times = ChannelTimes3 {
        source: source_time,
        stages: [
            middle,
            if method == ChannelMethod3::RadauIIA {
                end
            } else {
                0.0
            },
        ],
        rounding: [0.0; 2],
        rounding_nonzero: [false; 2],
        method,
    };
    let mut state = op.state(old.clone(), p1.clone(), source_time).unwrap();
    let forcing = match method {
        ChannelMethod3::BackwardEuler => {
            ChannelForcing3::BackwardEuler(op.acceleration(force2).unwrap())
        }
        ChannelMethod3::RadauIIA => ChannelForcing3::RadauIIA {
            one_third: op.acceleration(force1).unwrap(),
            endpoint: op.acceleration(force2).unwrap(),
        },
    };
    let receipt = ChannelTransportReceipt3 {
        forcing,
        intermediate: (method == ChannelMethod3::RadauIIA).then(|| pair(&op, first, p1, middle)),
        timestep: dt,
        times,
        limits: limits(),
        cost: ChannelTransportCost3 {
            worst_case_operations: 43,
            minimum_workspace_values: 47,
        },
        initial_residual: 0.015625,
        source_cfl: 0.03125,
        iterations: vec![],
        refinement: None,
        diagnostics: ChannelTransportDiagnostics3 {
            stages: vec![],
            source_divergence: 0.0625,
            work: ChannelTransportWork3::default(),
        },
        operations: 37,
        workspace_values: 41,
    };
    let mut prepared = PreparedChannelTransport3 {
        state: &mut state,
        candidate: ChannelFrame3 {
            pair: pair(&op, second, p2, end),
            step: 5,
        },
        receipt,
    };
    inspect(&mut prepared);
}

fn numerator(value: &Register<264>) -> BigInt {
    value
        .limbs()
        .iter()
        .rev()
        .fold(BigInt::from(0), |sum, limb| {
            (sum << 64) + BigInt::from(*limb)
        })
}

// Independent coordinates and stored words: no capture, quartic evaluator,
// production selector or rounded derivative is used by this oracle.
fn expected(prepared: &PreparedChannelTransport3<'_, '_>, ny: usize, stage: usize) -> Q {
    let op = prepared.state.current.pair.velocity.operator;
    let old = &prepared.state.current.pair.velocity.values;
    let second = &prepared.candidate.pair.velocity.values;
    let method = prepared.receipt.forcing.method();
    let first = prepared
        .receipt
        .intermediate
        .as_ref()
        .map(|pair| &pair.velocity.values)
        .unwrap_or(second);
    let selected = if method == ChannelMethod3::RadauIIA && stage == 0 {
        first
    } else {
        second
    };
    let pressure = if method == ChannelMethod3::RadauIIA && stage == 0 {
        &prepared
            .receipt
            .intermediate
            .as_ref()
            .unwrap()
            .pressure
            .values
    } else {
        &prepared.candidate.pair.pressure.values
    };
    let force = &prepared.receipt.forcing.at(stage).unwrap().values;
    let coordinates = Coordinates { shape: [3, ny, 4] };
    let mut total = integer(0);
    for a in 0..3 {
        for z in 0..4 {
            for y in 0..ny - usize::from(a == 1) {
                for x in 0..3 {
                    let point = [x, y, z];
                    let face = coordinates.face(a, point);
                    let temporal = match method {
                        ChannelMethod3::BackwardEuler => q(second[face]) - q(old[face]),
                        ChannelMethod3::RadauIIA if stage == 0 => {
                            integer(3) * q(first[face]) + q(second[face])
                                - integer(4) * q(old[face])
                        }
                        ChannelMethod3::RadauIIA => {
                            -integer(9) * q(first[face])
                                + integer(5) * q(second[face])
                                + integer(4) * q(old[face])
                        }
                    };
                    let sigma = if method == ChannelMethod3::BackwardEuler {
                        1
                    } else {
                        2
                    };
                    let spatial = coordinates
                        .spatial(selected, pressure, op.inverse, op.rates, a, point)
                        - q(force[face]);
                    let row_q = integer(4)
                        * (temporal + integer(sigma) * q(prepared.receipt.timestep) * spatial);
                    total += &row_q * &row_q;
                }
            }
        }
    }
    total
}

#[test]
fn exact_owner_stage_sum_matches_independent_be_radau_and_thin_wall_coordinates() {
    for ny in [1, 2, 3] {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            with_prepared(ny, method, |prepared| {
                let before = snapshot(prepared);
                assert!(matches!(
                    prepared.stage_momentum_squares(method.stages()),
                    Err(StageMomentumSquares3Error::Stage { .. })
                ));
                for stage in 0..method.stages() {
                    let oracle = expected(prepared, ny, stage);
                    let mut prefix = prepared.stage_momentum_squares(stage).unwrap();
                    assert!(std::ptr::eq(prefix.prepared(), prepared));
                    let mut budget = AccuracyRowBudget3::new(prefix.face_count() + 3);
                    prefix.advance(0, &mut budget).unwrap();
                    assert_eq!(prefix.count(), 0);
                    prefix.advance(1, &mut budget).unwrap();
                    let mut prefix = match prefix.finish() {
                        StageMomentumSquares3Outcome::Pending(prefix) => prefix,
                        _ => panic!("one face is incomplete"),
                    };
                    prefix.advance(3, &mut budget).unwrap();
                    prefix.advance(usize::MAX, &mut budget).unwrap();
                    assert_eq!(budget.remaining(), 3);
                    let before_complete = prefix.sum.clone();
                    prefix.advance(usize::MAX, &mut budget).unwrap();
                    assert_eq!(prefix.sum, before_complete);
                    assert_eq!(budget.remaining(), 3);
                    let complete = match prefix.finish() {
                        StageMomentumSquares3Outcome::Complete(sum) => sum,
                        _ => panic!("all faces must finish"),
                    };
                    assert_eq!(complete.stage(), stage);
                    assert_eq!(complete.count(), complete.face_count());
                    assert!(std::ptr::eq(complete.prepared(), prepared));
                    assert_eq!(
                        Q::new(numerator(complete.numerator()), BigInt::from(1) << 8592),
                        oracle
                    );
                }
                assert_eq!(snapshot(prepared), before);
            });
        }
    }
}

#[test]
fn refusals_preserve_prefix_and_consumed_work_and_pending_keeps_owner() {
    with_prepared(1, ChannelMethod3::BackwardEuler, |prepared| {
        if let ChannelForcing3::BackwardEuler(force) = &mut prepared.receipt.forcing {
            force.values[3] = f64::NAN;
        }
        let before = snapshot(prepared);
        let mut prefix = prepared.stage_momentum_squares(0).unwrap();
        let mut budget = AccuracyRowBudget3::new(5);
        prefix.advance(3, &mut budget).unwrap();
        let prior = prefix.sum.clone();
        for left in [1, 0] {
            assert!(matches!(
                prefix.advance(1, &mut budget),
                Err(StageMomentumSquares3Error::Nonfinite {
                    stage: 0,
                    face: 3,
                    term: 41,
                    factor: 1
                })
            ));
            assert_eq!(prefix.sum, prior);
            assert_eq!(budget.remaining(), left);
        }
        assert_eq!(
            prefix.advance(1, &mut budget),
            Err(StageMomentumSquares3Error::Work { stage: 0, face: 3 })
        );
        assert_eq!(prefix.sum, prior);
        let prefix = match prefix.finish() {
            StageMomentumSquares3Outcome::Pending(prefix) => prefix,
            _ => panic!("refused prefix cannot complete"),
        };
        assert_eq!(prefix.count(), 3);
        assert!(std::ptr::eq(prefix.prepared(), prepared));
        assert_eq!(snapshot(prepared), before);
    });
}

#[test]
fn cancellation_is_before_debit_and_capture_refusal_is_after_debit() {
    with_prepared(2, ChannelMethod3::RadauIIA, |prepared| {
        let cancellation = ChannelCancellation3::default();
        let mut budget = AccuracyRowBudget3::with_cancellation(4, cancellation.clone());
        let mut prefix = prepared.stage_momentum_squares(0).unwrap();
        prefix.advance(2, &mut budget).unwrap();
        let prior = prefix.sum.clone();
        cancellation.cancel();
        assert_eq!(
            prefix.advance(1, &mut budget),
            Err(StageMomentumSquares3Error::Cancelled { stage: 0, face: 2 })
        );
        assert_eq!(prefix.sum, prior);
        assert_eq!(budget.remaining(), 2);
        let face_count = prior.limit();
        let bad_stage = 2;
        let no_credit = step_row(prepared, bad_stage, prior.clone(), 0, false);
        assert_eq!(
            no_credit.result,
            Err(StageMomentumSquares3Error::Work {
                stage: bad_stage,
                face: 2
            })
        );
        assert_eq!(no_credit.sum, prior);
        assert_eq!(no_credit.work, 0);
        let refused = step_row(prepared, bad_stage, prior.clone(), 1, false);
        assert_eq!(
            refused.result,
            Err(StageMomentumSquares3Error::Capture {
                stage: bad_stage,
                face: 2
            })
        );
        assert_eq!(refused.sum, prior);
        assert_eq!(refused.work, 0);
        assert_eq!(refused.sum.limit(), face_count);
    });
}

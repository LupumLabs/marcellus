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

fn row_value(row: &AccuracyRow3) -> Q {
    row.terms.iter().fold(integer(0), |sum, term| {
        sum + term
            .factors
            .iter()
            .fold(integer(i32::from(term.coefficient)), |product, value| {
                product * word(*value)
            })
    })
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

#[test]
fn channel3_accuracy_rows_match_independent_rational_coordinates_and_preserve_owner() {
    let mut checked = 0;
    for ny in [1, 2, 3] {
        let shape = [3, ny, 4];
        let n = 12 * ny;
        let m = 24 * ny + 12 * (ny - 1);
        let coordinates = Coordinates { shape };
        let mut op = ChannelStokes3::new(
            shape,
            [3.0, 1.0, 2.0],
            0.25,
            GridLimits { cells: n, faces: m },
        )
        .unwrap();
        // This is a private word-capture fixture, not a numerical preparation.
        // Independent stored c/r/V prevent nominal-geometry reconstruction.
        op.inverse = [1.25, 2.5, 0.75];
        op.rates = [0.375, 1.125, 0.625];
        op.volume = 0.09375;
        let old: Vec<_> = (0..m).map(|i| (i as f64 - 13.0) / 64.0).collect();
        let mut first: Vec<_> = (0..m).map(|i| ((i * 7 % 19) as f64 - 9.0) / 8.0).collect();
        let mut second: Vec<_> = (0..m)
            .map(|i| ((i * 11 % 23) as f64 - 10.0) / 16.0)
            .collect();
        first[0] = 1.0;
        first[1] = f64::from_bits(0x3c90_0000_0000_0000);
        second[0] = -1.0;
        second[1] = f64::from_bits(0x3ca0_0000_0000_0000);
        let force1: Vec<_> = (0..m).map(|i| 0.3125 + i as f64 / 128.0).collect();
        let force2: Vec<_> = (0..m).map(|i| -0.4375 - i as f64 / 256.0).collect();
        let mut p1: Vec<_> = (0..n).map(|i| (i as f64 - 3.0) / 32.0).collect();
        let mut p2: Vec<_> = (0..n).map(|i| (5.0 - i as f64) / 16.0).collect();
        p1[0] = 0.0;
        p2[0] = 0.0;
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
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
            state.previous = Some(ChannelFrame3 {
                pair: pair(&op, old.clone(), p2.clone(), 0.0625),
                step: 3,
            });
            state.current.step = 4;
            let forcing = match method {
                ChannelMethod3::BackwardEuler => {
                    ChannelForcing3::BackwardEuler(op.acceleration(force2.clone()).unwrap())
                }
                ChannelMethod3::RadauIIA => ChannelForcing3::RadauIIA {
                    one_third: op.acceleration(force1.clone()).unwrap(),
                    endpoint: op.acceleration(force2.clone()).unwrap(),
                },
            };
            let receipt = ChannelTransportReceipt3 {
                forcing,
                intermediate: (method == ChannelMethod3::RadauIIA)
                    .then(|| pair(&op, first.clone(), p1.clone(), middle)),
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
            let prepared = PreparedChannelTransport3 {
                state: &mut state,
                candidate: ChannelFrame3 {
                    pair: pair(&op, second.clone(), p2.clone(), end),
                    step: 5,
                },
                receipt,
            };
            let before = snapshot(&prepared);
            assert!(prepared.accuracy_row(usize::MAX, 0).is_none());
            assert!(prepared.accuracy_row(0, usize::MAX).is_none());
            assert_eq!(snapshot(&prepared), before);
            for (stage, recorded_time) in times.stages.iter().enumerate().take(method.stages()) {
                let (selected, pressure, force) =
                    if method == ChannelMethod3::RadauIIA && stage == 0 {
                        (&first, &p1, &force1)
                    } else {
                        (&second, &p2, &force2)
                    };
                for a in 0..3 {
                    for z in 0..4 {
                        for y in 0..ny - usize::from(a == 1) {
                            for x in 0..3 {
                                let point = [x, y, z];
                                let face = coordinates.face(a, point);
                                let row = prepared.accuracy_row(stage, face).unwrap();
                                let numerator = match method {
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
                                let spatial = coordinates
                                    .spatial(selected, pressure, op.inverse, op.rates, a, point)
                                    - q(force[face]);
                                let scale = if method == ChannelMethod3::BackwardEuler {
                                    1
                                } else {
                                    2
                                };
                                let expected =
                                    integer(4) * (numerator + integer(scale) * q(dt) * spatial);
                                assert_eq!(
                                    row_value(&row),
                                    expected,
                                    "{shape:?} {method:?} stage={stage} face={face}"
                                );
                                assert!(row.terms[42..].iter().all(|term| {
                                    term.coefficient == 0 && term.factors == [0; 4]
                                }));
                                assert!(
                                    row.terms
                                        .iter()
                                        .all(|term| term.coefficient.unsigned_abs() <= 36)
                                );
                                assert_eq!((row.stage, row.face), (stage, face));
                                assert_eq!(row.timestep, dt.to_bits());
                                assert_eq!(row.source_time, source_time.to_bits());
                                assert_eq!(row.recorded_source_time, source_time.to_bits());
                                assert_eq!(row.stage_time, recorded_time.to_bits());
                                assert_eq!(row.recorded_stage_time, recorded_time.to_bits());
                                assert_eq!(row.volume, op.volume.to_bits());
                                checked += 1;
                            }
                        }
                    }
                }
                assert_eq!(snapshot(&prepared), before);
            }
            assert_eq!(prepared.receipt.operations, 37);
            assert_eq!(prepared.receipt.workspace_values, 41);
        }
    }
    assert_eq!(checked, 540);
}

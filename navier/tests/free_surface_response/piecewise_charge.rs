use navier::free_surface::response::piecewise_flow::charge::{kernel::evaluate_cell, *};
use navier::free_surface::response::piecewise_flow::{
    DepthDescriptorV1, PiecewiseCellWordsV1, PiecewiseModeWords,
};
use navier::free_surface::response::{Parameters, WAVES};
use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

#[path = "piecewise_charge/air_records.rs"]
mod air_records;
#[path = "piecewise_charge/declared.rs"]
mod declared;
#[path = "piecewise_charge/declared_step.rs"]
mod declared_step;
#[path = "piecewise_charge/defect.rs"]
mod defect;
#[path = "piecewise_charge/definite.rs"]
mod definite;
#[path = "piecewise_charge/enclosure.rs"]
mod enclosure;
#[path = "piecewise_charge/history.rs"]
mod history;
#[path = "piecewise_charge/port.rs"]
mod port;
#[path = "piecewise_charge/port_air.rs"]
mod port_air;
#[path = "piecewise_charge/port_allowance.rs"]
mod port_allowance;
#[path = "piecewise_charge/port_calibration.rs"]
mod port_calibration;
#[path = "piecewise_charge/port_stored.rs"]
mod port_stored;
#[path = "piecewise_charge/proposer.rs"]
mod proposer;
#[path = "piecewise_charge/radius.rs"]
mod radius;
#[path = "piecewise_charge/refusals.rs"]
mod refusals;
#[path = "piecewise_charge/sharp.rs"]
mod sharp;
#[path = "piecewise_charge/sharp_allowance.rs"]
mod sharp_allowance;
#[path = "piecewise_charge/sharp_atlas.rs"]
mod sharp_atlas;
#[path = "piecewise_charge/sharp_atlas_support.rs"]
mod sharp_atlas_support;
#[path = "piecewise_charge/sharp_history.rs"]
mod sharp_history;
#[path = "piecewise_charge/sharp_kinetic.rs"]
mod sharp_kinetic;
#[path = "piecewise_charge/sharp_layer.rs"]
mod sharp_layer;
#[path = "piecewise_charge/sharp_moments.rs"]
mod sharp_moments;
#[path = "piecewise_charge/sharp_radius.rs"]
mod sharp_radius;
#[path = "piecewise_charge/sharp_routes.rs"]
mod sharp_routes;
#[path = "piecewise_charge/sharp_support.rs"]
mod sharp_support;
#[path = "piecewise_charge/shift.rs"]
mod shift;
#[path = "piecewise_charge/shifted.rs"]
mod shifted;
#[path = "piecewise_charge/split.rs"]
mod split;

fn q(value: i64) -> Q {
    Q::from_integer(BigInt::from(value))
}
fn word(value: u64) -> Q {
    Q::from_float(f64::from_bits(value)).unwrap()
}
fn natural<const N: usize>(value: &navier::reference::Register<N>) -> BigInt {
    let bytes: Vec<_> = value.limbs().iter().flat_map(|v| v.to_le_bytes()).collect();
    BigInt::from_bytes_le(Sign::Plus, &bytes)
}
fn ratio(value: &ExactChargeRatio) -> Q {
    Q::new(
        natural(value.numerator()),
        natural(value.denominator().register()),
    )
}
fn empty(parameters: [f64; 6], duration: f64) -> PiecewiseCellWordsV1 {
    let zero = PiecewiseModeWords {
        poloidal: [[0; 2]; 54],
        transverse: [[0; 2]; 54],
        height: [0; 2],
    };
    PiecewiseCellWordsV1 {
        descriptor: DepthDescriptorV1,
        parameters: Parameters::new(parameters).unwrap().bits(),
        integer_waves: WAVES,
        start: 0,
        duration: duration.to_bits(),
        stage_times: [(duration / 3.0).to_bits(), duration.to_bits()],
        source: [zero; 3],
        stages: [[zero; 3]; 2],
        endpoint_load: [[[[0; 2]; 3]; 3]; 2],
        stage_load: [[[[0; 2]; 3]; 3]; 2],
    }
}
fn affine(a: u64, b: u64) -> [Q; 2] {
    [word(a), word(b) - word(a)]
}
fn product(a: &[Q; 2], b: &[Q; 2]) -> Q {
    (0..2)
        .map(|i| {
            (0..2)
                .map(|j| &a[i] * &b[j] / q((i + j + 1) as i64))
                .sum::<Q>()
        })
        .sum()
}

fn tensor_square(value: &[Vec<Q>]) -> Q {
    value
        .iter()
        .enumerate()
        .map(|(t, a)| {
            value
                .iter()
                .enumerate()
                .map(|(u, b)| {
                    a.iter()
                        .enumerate()
                        .map(|(i, x)| {
                            b.iter()
                                .enumerate()
                                .map(|(j, y)| x * y / q(((t + u + 1) * (i + j + 1)) as i64))
                                .sum::<Q>()
                        })
                        .sum::<Q>()
                })
                .sum::<Q>()
        })
        .sum()
}

fn corrected(base: Vec<Q>, shape: Vec<Q>, nodes: [i64; 3]) -> Vec<Vec<Q>> {
    let temporal = [
        q(nodes[0]),
        q(-8 * nodes[0] + 9 * nodes[1] - nodes[2]) / q(2),
        q(6 * nodes[0] - 9 * nodes[1] + 3 * nodes[2]) / q(2),
    ];
    let mut out = vec![vec![q(0); base.len().max(shape.len())]; 3];
    for t in 0..3 {
        for (i, c) in shape.iter().enumerate() {
            out[t][i] += &temporal[t] * c;
        }
    }
    for (i, c) in base.into_iter().enumerate() {
        out[0][i] += c;
    }
    out
}

type Tensor = [Vec<Q>; 3];
fn zero_tensor() -> Tensor {
    std::array::from_fn(|_| vec![q(0); 10])
}
fn curve(words: [u64; 3]) -> [Q; 3] {
    // Newton divided differences at 0,1/3,1, independently of native weights.
    let y = words.map(word);
    let first = (&y[1] - &y[0]) * q(3);
    let second = (&y[2] - &y[1]) * q(3) / q(2) - &first;
    [y[0].clone(), first - &second / q(3), second]
}
fn outer(values: &[Q; 3], shape: &[Q]) -> Tensor {
    let mut out = zero_tensor();
    for t in 0..3 {
        for (i, c) in shape.iter().enumerate() {
            out[t][i] = &values[t] * c;
        }
    }
    out
}
fn add_tensor(out: &mut Tensor, value: &Tensor, factor: Q) {
    for t in 0..3 {
        for i in 0..10 {
            out[t][i] += &value[t][i] * &factor;
        }
    }
}
fn integrated_legendre(degree: usize) -> Vec<Q> {
    let mut previous = vec![q(1)];
    let mut current = vec![q(-1), q(2)];
    for n in 1..degree {
        let mut next = vec![q(0); current.len() + 1];
        for (i, c) in current.iter().enumerate() {
            next[i] -= c * q((2 * n + 1) as i64) / q((n + 1) as i64);
            next[i + 1] += c * q((4 * n + 2) as i64) / q((n + 1) as i64);
        }
        for (i, c) in previous.iter().enumerate() {
            next[i] -= c * q(n as i64) / q((n + 1) as i64);
        }
        previous = current;
        current = next;
    }
    let mut out = vec![q(0)];
    out.extend(
        current
            .iter()
            .enumerate()
            .map(|(i, c)| c / q((i + 1) as i64)),
    );
    out
}
fn oracle_coordinate(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    node: usize,
    indices: [usize; 3],
    flags: [bool; 2],
) -> u64 {
    let [m, p, i] = indices;
    let [transverse, correction] = flags;
    if correction {
        if transverse {
            dual.values[node][m].transverse[i][p]
        } else {
            dual.values[node][m].poloidal[i][p]
        }
    } else {
        let value = if node == 0 {
            &packet.source[m]
        } else {
            &packet.stages[node - 1][m]
        };
        if transverse {
            value.transverse[i][p]
        } else {
            value.poloidal[i][p]
        }
    }
}
fn oracle_field(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    block: [usize; 2],
    e: usize,
    flags: [bool; 2],
) -> Tensor {
    let [m, p] = block;
    let correction = flags[1];
    let mut out = zero_tensor();
    for side in 0..2 {
        let node = e + side;
        if (correction && node < 9) || (!correction && node > 0) {
            let i = if correction { node } else { node - 1 };
            let values = curve(std::array::from_fn(|t| {
                oracle_coordinate(packet, dual, t, [m, p, i], flags)
            }));
            let shape = if side == 0 {
                [q(1), q(-1)]
            } else {
                [q(0), q(1)]
            };
            add_tensor(&mut out, &outer(&values, &shape), q(1));
        }
    }
    let bubbles = if correction { 7 } else { 5 };
    for j in 0..bubbles {
        let values = curve(std::array::from_fn(|t| {
            oracle_coordinate(packet, dual, t, [m, p, 9 + e * bubbles + j], flags)
        }));
        add_tensor(&mut out, &outer(&values, &integrated_legendre(j + 1)), q(1));
    }
    out
}
fn exact_width(e: usize) -> Q {
    Q::new(
        BigInt::from(DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]),
        BigInt::from(1_u64 << 32),
    )
}
fn space_integral(value: &Tensor, width: &Q, prefix: &[Q; 3]) -> Tensor {
    let mut out = zero_tensor();
    for t in 0..3 {
        assert_eq!(value[t][9], q(0));
        out[t][0] = prefix[t].clone();
        for i in 0..9 {
            out[t][i + 1] = &value[t][i] * width / q((i + 1) as i64);
        }
    }
    out
}
fn space_top(value: &Tensor) -> [Q; 3] {
    std::array::from_fn(|t| value[t].iter().cloned().sum())
}
fn space_derivative(value: &Tensor, width: &Q) -> Tensor {
    let mut out = zero_tensor();
    for t in 0..3 {
        for i in 1..10 {
            out[t][i - 1] = &value[t][i] * q(i as i64) / width;
        }
    }
    out
}
fn time_derivative(value: &Tensor, duration: &Q) -> Tensor {
    let mut out = zero_tensor();
    for t in 0..2 {
        for i in 0..10 {
            out[t][i] = &value[t + 1][i] * q((t + 1) as i64) / duration;
        }
    }
    out
}
fn tail_integral(value: &Tensor, total: &[Q; 3]) -> Tensor {
    let mut out = zero_tensor();
    for t in 0..3 {
        out[t][0] = &total[t] - &value[t][0];
        for i in 1..10 {
            out[t][i] = -&value[t][i];
        }
    }
    out
}
fn endpoint_tensor(value: &Tensor) -> Tensor {
    let mut out = zero_tensor();
    for i in 0..10 {
        out[0][i] = (0..3).map(|t| &value[t][i]).sum();
    }
    out
}

fn zero_load_monomial_block_oracle(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    m: usize,
    p: usize,
) -> (Q, Q, Q) {
    assert!(
        packet
            .endpoint_load
            .iter()
            .flatten()
            .flatten()
            .flatten()
            .all(|v| v << 1 == 0)
    );
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(word);
    let duration = word(packet.duration);
    let n = q(i64::from(
        WAVES[m][0] * WAVES[m][0] + WAVES[m][1] * WAVES[m][1],
    ));
    let q2 = &k0 * &k0 * n;
    let relative = &q2 * &h * &h;
    let restoring = &rho * g + gamma * &q2;
    let eta = curve([
        packet.source[m].height[p],
        packet.stages[0][m].height[p],
        packet.stages[1][m].height[p],
    ]);
    let eta_tensor = outer(&eta, &[q(1)]);
    let mut velocities = Vec::new();
    let mut vertical = Vec::new();
    let mut integral_w = Vec::new();
    let mut correction = Vec::new();
    let mut integral_z = Vec::new();
    let mut wp = std::array::from_fn(|_| q(0));
    let mut iwp = wp.clone();
    let mut zp = wp.clone();
    for e in 0..9 {
        let width = exact_width(e);
        let v = oracle_field(packet, dual, [m, p], e, [false, false]);
        let w = space_integral(&v, &width, &wp);
        wp = space_top(&w);
        let iw = space_integral(&w, &width, &iwp);
        iwp = space_top(&iw);
        let z = oracle_field(packet, dual, [m, p], e, [false, true]);
        let iz = space_integral(&z, &width, &zp);
        zp = space_top(&iz);
        velocities.push(v);
        vertical.push(w);
        integral_w.push(iw);
        correction.push(z);
        integral_z.push(iz);
    }
    let mut i = q(0);
    let mut energy = q(0);
    for e in 0..9 {
        let width = exact_width(e);
        let v = &velocities[e];
        let w = &vertical[e];
        let z = &correction[e];
        let b = oracle_field(packet, dual, [m, p], e, [true, false]);
        let zb = oracle_field(packet, dual, [m, p], e, [true, true]);
        let tail_w = tail_integral(&integral_w[e], &iwp);
        let tail_z = tail_integral(&integral_z[e], &zp);
        let mut alpha = zero_tensor();
        add_tensor(&mut alpha, &eta_tensor, -&restoring);
        add_tensor(
            &mut alpha,
            &time_derivative(v, &duration),
            -&rho * &h / &relative,
        );
        add_tensor(&mut alpha, v, -q(4) * &mu / &h);
        add_tensor(&mut alpha, &time_derivative(&tail_w, &duration), -&rho * &h);
        add_tensor(&mut alpha, &space_derivative(z, &width), q(1));
        add_tensor(&mut alpha, &tail_z, -&relative);
        let mut beta = zero_tensor();
        add_tensor(
            &mut beta,
            &space_derivative(v, &width),
            -&mu / (&h * &relative),
        );
        add_tensor(&mut beta, w, -&mu / &h);
        add_tensor(&mut beta, z, q(1));
        let mut a = zero_tensor();
        add_tensor(&mut a, &space_derivative(&b, &width), -&mu / &h * &q2);
        add_tensor(&mut a, &zb, q(1));
        let mut bb = zero_tensor();
        add_tensor(&mut bb, &time_derivative(&b, &duration), -&q2 * &rho * &h);
        add_tensor(&mut bb, &b, -&q2 * &mu / &h * &relative);
        add_tensor(&mut bb, &space_derivative(&zb, &width), q(1));
        i += &width
            * (&h / &mu * (tensor_square(&alpha) / q(4) + &relative * tensor_square(&beta))
                + &h / (&mu * &q2) * (tensor_square(&a) + tensor_square(&bb) / &relative));
        energy += &width * &rho * &h / q(2)
            * (tensor_square(&endpoint_tensor(w))
                + tensor_square(&endpoint_tensor(v)) / &relative
                + &q2 * tensor_square(&endpoint_tensor(&b)));
    }
    let eta_rate = time_derivative(&eta_tensor, &duration);
    let kappa = std::array::from_fn::<_, 3, _>(|t| &wp[t] - &eta_rate[t][0]);
    let k = (0..3)
        .map(|t| {
            (0..3)
                .map(|u| &kappa[t] * &kappa[u] / q((t + u + 1) as i64))
                .sum::<Q>()
        })
        .sum::<Q>()
        * &duration
        * &restoring;
    let eta_end: Q = eta.into_iter().sum();
    energy += restoring * &eta_end * &eta_end / q(2);
    (duration * i, k, energy)
}

#[test]
fn pure_complete_charge_accepts_exact_rest_without_mutating_words() {
    let packet = empty([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7], 1.0 / 256.0);
    let original = packet.clone();
    let dual = DualNodeWords::ZERO;
    let charge = evaluate_cell(&packet, &dual).unwrap();
    assert_eq!(packet, original);
    assert!(charge.momentum().is_zero());
    assert!(charge.kinematic().is_zero());
    assert!(charge.endpoint_energy().is_zero());
    eprintln!("rest complete kernel stats: {:?}", charge.statistics());
}

#[test]
fn all_six_zero_reference_load_charges_match_signed_affine_rational_oracle() {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    for (endpoint, endpoint_load) in packet.endpoint_load.iter_mut().enumerate() {
        for (mode, mode_load) in endpoint_load.iter_mut().enumerate() {
            for (component, component_load) in mode_load.iter_mut().enumerate() {
                for (phase, value) in component_load.iter_mut().enumerate() {
                    let signed = if (mode + component + phase + endpoint) % 2 == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    *value = (signed * (1 + mode + 2 * component + phase + endpoint) as f64 / 16.0)
                        .to_bits();
                }
            }
        }
    }
    let [h, _, mu, _, _, k0] = packet.parameters.map(word);
    let mut expected = q(0);
    for (mode, wave) in WAVES.iter().enumerate() {
        let nx = q(i64::from(wave[0]));
        let ny = q(i64::from(wave[1]));
        let q2 = &k0 * &k0 * (&nx * &nx + &ny * &ny);
        let relative = &q2 * &h * &h;
        for phase in 0..2 {
            let n = affine(
                packet.endpoint_load[0][mode][0][phase],
                packet.endpoint_load[1][mode][0][phase],
            );
            let x = affine(
                packet.endpoint_load[0][mode][1][1 - phase],
                packet.endpoint_load[1][mode][1][1 - phase],
            );
            let y = affine(
                packet.endpoint_load[0][mode][2][1 - phase],
                packet.endpoint_load[1][mode][2][1 - phase],
            );
            let sign = if phase == 0 { q(-1) } else { q(1) };
            let s = std::array::from_fn(|i| &sign * &k0 * (&nx * &x[i] + &ny * &y[i]) / (&q2 * &h));
            let tx = affine(
                packet.endpoint_load[0][mode][1][phase],
                packet.endpoint_load[1][mode][1][phase],
            );
            let ty = affine(
                packet.endpoint_load[0][mode][2][phase],
                packet.endpoint_load[1][mode][2][phase],
            );
            let g = std::array::from_fn(|i| &k0 * (-&ny * &tx[i] + &nx * &ty[i]));
            expected += product(&n, &n) / q(4) - &relative * product(&n, &s) / q(4)
                + (&relative + &relative * &relative / q(12)) * product(&s, &s)
                + product(&g, &g) / &q2;
        }
    }
    expected *= word(packet.duration) * h / mu;
    let charge = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert_eq!(ratio(charge.momentum()), expected);
    assert!(charge.kinematic().is_zero());
    assert!(charge.endpoint_energy().is_zero());
    eprintln!(
        "all-six affine complete kernel stats: {:?}",
        charge.statistics()
    );
}

#[test]
fn inherited_global_primitives_dual_node_curvature_and_endpoint_energy_match_oracle() {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    for node in 0..3 {
        let state = if node == 0 {
            &mut packet.source
        } else {
            &mut packet.stages[node - 1]
        };
        state[0].height[0] = 1.0_f64.to_bits();
        for i in 0..9 {
            let r = DepthDescriptorV1::NODES_Q32[i + 1] as f64 / 4_294_967_296.0;
            state[0].poloidal[i][0] = (2.0 * r).to_bits();
            state[0].transverse[i][0] = r.to_bits();
        }
    }
    let h = q(2);
    let mu = q(5);
    let q2 = q(1) / q(4);
    let relative = q(1);
    let restoring = q(95) / q(4);
    let visc = &mu / &h;
    for nodes in [[0, 0, 0], [1, -1, 2]] {
        let mut dual = DualNodeWords::ZERO;
        for (node, &amplitude) in nodes.iter().enumerate() {
            for i in 0..9 {
                let r = DepthDescriptorV1::NODES_Q32[i] as f64 / 4_294_967_296.0;
                dual.values[node][0].poloidal[i][0] = (amplitude as f64 * (1.0 - r)).to_bits();
                dual.values[node][0].transverse[i][0] =
                    (2.0 * amplitude as f64 * (1.0 - r)).to_bits();
            }
        }
        // W=r²,V=2r,B=r are global, with nonzero inherited W constants.
        // zeta=U(theta)(1-r), zetaB=2U(theta)(1-r).
        let alpha = corrected(
            vec![-&restoring, -q(8) * &visc],
            vec![
                -q(1) - &relative / q(2),
                relative.clone(),
                -&relative / q(2),
            ],
            nodes,
        );
        let beta = corrected(
            vec![-q(2) * &visc / &relative, q(0), -&visc],
            vec![q(1), q(-1)],
            nodes,
        );
        let a = corrected(vec![-&visc * &q2], vec![q(2), q(-2)], nodes);
        let b = corrected(vec![q(0), -&visc * &q2 * &relative], vec![q(-2)], nodes);
        let expected = word(packet.duration)
            * (&h / &mu * (tensor_square(&alpha) / q(4) + &relative * tensor_square(&beta))
                + &h / (&mu * &q2) * (tensor_square(&a) + tensor_square(&b) / &relative));
        let charge = evaluate_cell(&packet, &dual).unwrap();
        assert_eq!(ratio(charge.momentum()), expected);
        assert_eq!(
            ratio(charge.kinematic()),
            word(packet.duration) * &restoring
        );
        assert_eq!(ratio(charge.endpoint_energy()), q(669) / q(40));
        eprintln!(
            "inherited/dual complete kernel stats: {:?}",
            charge.statistics()
        );
    }
}

#[test]
fn original_duration_controls_height_rate_and_clocks_are_only_provenance() {
    let mut packet = empty([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7], 0.1);
    packet.stages[0][2].height[1] = 1.0_f64.to_bits();
    packet.stages[1][2].height[1] = 3.0_f64.to_bits();
    let [h, rho, mu, g, gamma, k0] = packet.parameters.map(word);
    let restoring = rho * g + gamma * &k0 * &k0 * q(5);
    let duration = word(packet.duration);
    let charge = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert_eq!(
        ratio(charge.momentum()),
        &duration * h / mu * &restoring * &restoring * q(3) / q(4)
    );
    assert_eq!(ratio(charge.kinematic()), q(9) * &restoring / &duration);
    assert_eq!(ratio(charge.endpoint_energy()), q(9) * restoring / q(2));
    packet.start = 1e9_f64.to_bits();
    packet.stage_times = [(-7.0_f64).to_bits(), (1e9_f64 + 0.1).to_bits()];
    packet.stage_load[0][2][1][0] = 1; // finite subnormal metadata, not affine forcing.
    let observed = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert_eq!(ratio(observed.momentum()), ratio(charge.momentum()));
    assert_eq!(ratio(observed.kinematic()), ratio(charge.kinematic()));
    assert_eq!(
        observed.statistics().fractional_bits,
        charge.statistics().fractional_bits
    );
}

#[test]
fn varying_acceleration_high_bubbles_and_kinematic_cancellation_match_monomial_oracle() {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    let mut dual = DualNodeWords::ZERO;
    let amplitude = [1.0, 2.0, 4.0];
    let b_amplitude = [1.0, -1.0, 2.0];
    for node in 0..3 {
        let state = if node == 0 {
            &mut packet.source
        } else {
            &mut packet.stages[node - 1]
        };
        state[2].height[1] = [0.0_f64, 1.0 / 16.0, 5.0 / 16.0][node].to_bits();
        for coordinate in 0..9 {
            let r = DepthDescriptorV1::NODES_Q32[coordinate + 1] as f64 / 4_294_967_296.0;
            state[2].poloidal[coordinate][1] = (2.0 * r * amplitude[node]).to_bits();
            state[2].transverse[coordinate][1] = (r * b_amplitude[node]).to_bits();
        }
        state[2].poloidal[33][1] = ([1.0_f64, -2.0, 3.0][node] / 16.0).to_bits();
        state[2].transverse[33][1] = ([1.0_f64, 2.0, -1.0][node] / 32.0).to_bits();
        dual.values[node][2].poloidal[43][1] = ([2.0_f64, -3.0, 1.0][node] / 8.0).to_bits();
        dual.values[node][2].transverse[43][1] = ([-1.0_f64, 1.0, 2.0][node] / 16.0).to_bits();
    }
    // The highest primal bubble has zero integral. Thus Wtop=1+3theta and
    // eta=D(theta+3theta²/2) cancel exactly despite both being nonzero.
    let expected = zero_load_monomial_block_oracle(&packet, &dual, 2, 1);
    assert_eq!(expected.1, q(0));
    assert!(expected.0 > q(0) && expected.2 > q(0));
    let charge = evaluate_cell(&packet, &dual).unwrap();
    assert_eq!(ratio(charge.momentum()), expected.0);
    assert_eq!(ratio(charge.kinematic()), expected.1);
    assert_eq!(ratio(charge.endpoint_energy()), expected.2);
    eprintln!(
        "varying/high-bubble exact oracle equality: I={}, K={}, E={}; stats {:?}",
        expected.0,
        expected.1,
        expected.2,
        charge.statistics()
    );
}

#[path = "piecewise_charge/mixed.rs"]
mod mixed;
#[path = "piecewise_charge/rate.rs"]
mod rate;

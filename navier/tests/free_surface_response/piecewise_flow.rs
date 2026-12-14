use navier::free_surface::phase::TurnCoordinate;
use navier::free_surface::response::piecewise_flow::*;
use navier::free_surface::response::{Budget, Cancellation, MODES, Parameters, Traction, WAVES};
use num_bigint::BigInt;
use num_rational::BigRational as Q;

fn budget() -> Budget {
    Budget::new(1 << 40)
}
fn limits() -> PiecewiseFlowLimits {
    PiecewiseFlowLimits::default()
}
fn operator(values: [f64; 6]) -> PiecewiseOperator {
    PiecewiseOperator::new(Parameters::new(values).unwrap(), limits(), &mut budget()).unwrap()
}
fn standard() -> PiecewiseOperator {
    operator([2.0, 3.0, 5.0, 7.0, 11.0, 0.5])
}
fn close(a: f64, b: f64, tolerance: f64) {
    assert!(
        (a - b).abs() <= tolerance * (1.0 + a.abs() + b.abs()),
        "{a:.17e} vs {b:.17e}"
    );
}
fn quadratic(matrix: &[f64], vector: &[f64; T9_DOF]) -> f64 {
    (0..T9_DOF)
        .map(|i| {
            (0..T9_DOF)
                .map(|j| vector[i] * matrix[i * T9_DOF + j] * vector[j])
                .sum::<f64>()
        })
        .sum()
}
fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}
fn ratio(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}
fn float(v: &Q) -> f64 {
    v.numer().to_string().parse::<f64>().unwrap() / v.denom().to_string().parse::<f64>().unwrap()
}
fn width(e: usize) -> Q {
    Q::new(
        BigInt::from(DepthDescriptorV1::NODES_Q32[e + 1] - DepthDescriptorV1::NODES_Q32[e]),
        BigInt::from(1_u64 << 32),
    )
}

// Independent rational recurrence, not the producer's literal bubble table.
fn bubble(j: usize) -> Vec<Q> {
    let mut previous = vec![q(1)];
    let mut current = vec![q(-1), q(2)];
    for n in 1..j {
        let mut next = vec![q(0); current.len() + 1];
        for (i, c) in current.iter().enumerate() {
            next[i] -= c * ratio((2 * n + 1) as i64, (n + 1) as i64);
            next[i + 1] += c * ratio((4 * n + 2) as i64, (n + 1) as i64);
        }
        for (i, c) in previous.iter().enumerate() {
            next[i] -= c * ratio(n as i64, (n + 1) as i64);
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
fn local_shape(index: usize, e: usize) -> Vec<Q> {
    if index < T9_ELEMENTS {
        if index + 1 == e {
            vec![q(1), q(-1)]
        } else if index == e {
            vec![q(0), q(1)]
        } else {
            vec![q(0)]
        }
    } else if (index - T9_ELEMENTS) / T9_BUBBLES == e {
        bubble((index - T9_ELEMENTS) % T9_BUBBLES + 1)
    } else {
        vec![q(0)]
    }
}
fn integrate(c: &[Q]) -> Q {
    c.iter()
        .enumerate()
        .map(|(i, v)| v / q((i + 1) as i64))
        .sum()
}
fn product(a: &[Q], b: &[Q]) -> Q {
    a.iter()
        .enumerate()
        .map(|(i, x)| {
            b.iter()
                .enumerate()
                .map(|(j, y)| x * y / q((i + j + 1) as i64))
                .sum::<Q>()
        })
        .sum()
}
fn derivative(c: &[Q], h: &Q) -> Vec<Q> {
    c.iter()
        .enumerate()
        .skip(1)
        .map(|(i, v)| v * q(i as i64) / h)
        .collect()
}
type ElementPolynomials = Vec<Vec<Q>>;
fn shapes(index: usize) -> (ElementPolynomials, ElementPolynomials, ElementPolynomials) {
    let mut v = Vec::new();
    let mut w = Vec::new();
    let mut dv = Vec::new();
    let mut prefix = q(0);
    for e in 0..T9_ELEMENTS {
        let c = local_shape(index, e);
        let h = width(e);
        let mut primitive = vec![prefix.clone()];
        primitive.extend(
            c.iter()
                .enumerate()
                .map(|(i, x)| x * &h / q((i + 1) as i64)),
        );
        prefix += integrate(&c) * &h;
        dv.push(derivative(&c, &h));
        v.push(c);
        w.push(primitive);
    }
    (v, w, dv)
}
fn add_scaled(a: &[Q], b: &[Q], scale: &Q) -> Vec<Q> {
    (0..a.len().max(b.len()))
        .map(|i| {
            a.get(i).cloned().unwrap_or_else(|| q(0))
                + b.get(i).cloned().unwrap_or_else(|| q(0)) * scale
        })
        .collect()
}

#[test]
fn rational_recurrence_assembly_matches_all_four_forms_and_traces() {
    let op = standard();
    let indices = [0, 4, 8, 9, 13, 14, 49, 53];
    let fields: Vec<_> = indices.iter().map(|&i| shapes(i)).collect();
    for (a, &i) in indices.iter().enumerate() {
        let top: Q = fields[a].1[8].iter().cloned().sum();
        close(op.top_w_trace()[i], float(&top), 1e-14);
        let top_v: Q = fields[a].0[8].iter().cloned().sum();
        close(op.top_v_trace()[i], float(&top_v), 1e-14);
        for (b, &j) in indices.iter().enumerate() {
            for (m, n) in WAVES.iter().enumerate() {
                let square = ratio(i64::from(n[0] * n[0] + n[1] * n[1]), 4);
                let relative = &square * q(4);
                let mut expected = [q(0), q(0), q(0), q(0)];
                for e in 0..T9_ELEMENTS {
                    let (vi, wi, di) = (&fields[a].0[e], &fields[a].1[e], &fields[a].2[e]);
                    let (vj, wj, dj) = (&fields[b].0[e], &fields[b].1[e], &fields[b].2[e]);
                    let hi = add_scaled(di, wi, &relative);
                    let hj = add_scaled(dj, wj, &relative);
                    let h = width(e);
                    expected[0] += &h * q(6) * (product(wi, wj) + product(vi, vj) / &relative);
                    expected[1] +=
                        &h * ratio(5, 2) * (q(4) * product(vi, vj) + product(&hi, &hj) / &relative);
                    expected[2] += &h * q(6) * &square * product(vi, vj);
                    expected[3] += &h
                        * ratio(5, 2)
                        * &square
                        * (product(di, dj) + &relative * product(vi, vj));
                }
                let mat = op.matrices(m).unwrap();
                for (actual, expected) in [
                    mat.mass(),
                    mat.strain(),
                    mat.transverse_mass(),
                    mat.transverse_strain(),
                ]
                .into_iter()
                .zip(expected)
                {
                    close(actual[i * T9_DOF + j], float(&expected), 2e-11);
                }
            }
        }
    }
}

#[test]
fn linear_velocity_control_has_physical_energy_and_inherited_bubble_plateau() {
    let op = standard();
    let mut values = [PiecewiseModeCoefficients::ZERO; MODES];
    for i in 0..T9_ELEMENTS {
        let r = DepthDescriptorV1::NODES_Q32[i + 1] as f64 / 4_294_967_296.0;
        values[0].poloidal[i][0] = 2.0 * r;
        values[0].transverse[i][0] = r;
    }
    values[0].height[0] = 1.0;
    let c = std::array::from_fn(|i| values[0].poloidal[i][0]);
    let b = std::array::from_fn(|i| values[0].transverse[i][0]);
    let mat = op.matrices(0).unwrap();
    close(quadratic(mat.mass(), &c), 46.0 / 5.0, 2e-13);
    // The assembled quadratic form cancels large 1/ell nodal entries.
    close(quadratic(mat.strain(), &c), 163.0 / 6.0, 2e-12);
    close(quadratic(mat.transverse_mass(), &b), 0.5, 2e-13);
    close(quadratic(mat.transverse_strain(), &b), 5.0 / 6.0, 2e-12);
    close(op.energy(&values).unwrap().total(), 669.0 / 40.0, 2e-13);
    let top = op.field(&values, 0, 0, 8, 1.0).unwrap();
    close(top.w, 1.0, 2e-14);
    close(top.v, 2.0, 2e-14);
    close(top.b, 1.0, 2e-14);
    let ell = 1.0 / 4096.0;
    let first = T9_ELEMENTS;
    let last = T9_ELEMENTS + 8 * T9_BUBBLES;
    close(op.top_w_trace()[first], -ell / 6.0, 1e-15);
    close(op.top_v_trace()[first], 0.0, 1e-15);
    close(
        mat.mass()[first * T9_DOF + first] - mat.mass()[last * T9_DOF + last],
        6.0 * (1.0 - ell) * ell * ell / 36.0,
        1e-15,
    );
    close(
        mat.strain()[first * T9_DOF + first] - mat.strain()[last * T9_DOF + last],
        2.5 * (1.0 - ell) * ell * ell / 36.0,
        1e-11,
    );
    for e in 0..8 {
        let left = op.field(&values, 0, 0, e, 1.0).unwrap();
        let right = op.field(&values, 0, 0, e + 1, 0.0).unwrap();
        close(left.w, right.w, 1e-14);
        close(left.v, right.v, 1e-14);
        close(left.b, right.b, 1e-14);
    }
}

#[test]
fn all_waves_evolve_both_sectors_with_the_shear_quarter_turn() {
    let op = standard();
    let dt = 1.0 / 128.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits(), &mut budget()).unwrap();
    for (m, n) in WAVES.iter().enumerate() {
        let mut shear = [Traction::ZERO; MODES];
        for (j, component) in shear[m].shear.iter_mut().enumerate() {
            *component = [f64::from(n[j]) * 0.003, f64::from(n[j]) * (-0.002)];
        }
        let mut state = op.rest(0.0).unwrap();
        let cell = op.traction_cell(0.0, dt, shear, shear).unwrap();
        let receipt = state
            .prepare(&plan, &cell, limits(), &mut budget())
            .unwrap()
            .commit();
        assert!(receipt.endpoint()[m].height[0] > 0.0);
        assert!(receipt.endpoint()[m].height[1] > 0.0);
        close(
            receipt.endpoint()[m].height[0] * 3.0,
            receipt.endpoint()[m].height[1] * 2.0,
            1e-14,
        );
        assert!(
            receipt.endpoint()[m]
                .transverse
                .iter()
                .all(|v| v.iter().all(|x| x.abs() < 1e-16))
        );
        let mut shear = [Traction::ZERO; MODES];
        shear[m].shear = [
            [-f64::from(n[1]) * 0.003, 0.0],
            [f64::from(n[0]) * 0.003, 0.0],
        ];
        let mut state = op.rest(0.0).unwrap();
        let cell = op.traction_cell(0.0, dt, shear, shear).unwrap();
        let receipt = state
            .prepare(&plan, &cell, limits(), &mut budget())
            .unwrap()
            .commit();
        assert!(receipt.endpoint()[m].transverse.iter().any(|v| v[0] != 0.0));
        assert_eq!(receipt.endpoint()[m].height, [0.0; 2]);
        assert_eq!(receipt.endpoint()[m].poloidal, [[0.0; 2]; T9_DOF]);
        assert!(receipt.diagnostics().endpoint_energy.kinetic > 0.0);
        assert!(receipt.diagnostics().stage_work.transverse > 0.0);
    }
}

#[test]
fn nonaxis_shear_work_and_radau_temporal_loss_use_physical_forms() {
    let op = standard();
    let dt = 1.0 / 32.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits(), &mut budget()).unwrap();
    let mut loads = [Traction::ZERO; MODES];
    loads[2].shear = [[3.0, 2.0], [-1.0, 4.0]];
    let mut state = op.rest(0.0).unwrap();
    let cell = op.traction_cell(0.0, dt, loads, loads).unwrap();
    let receipt = state
        .prepare(&plan, &cell, limits(), &mut budget())
        .unwrap()
        .commit();
    let mut longitudinal = 0.0;
    let mut transverse = 0.0;
    for (s, w) in [0.75, 0.25].into_iter().enumerate() {
        let c = op.field(&receipt.stages()[s], 2, 0, 8, 1.0).unwrap();
        let t = op.field(&receipt.stages()[s], 2, 1, 8, 1.0).unwrap();
        longitudinal += dt * w * (-2.0 * c.v + 0.2 * t.v);
        transverse += dt * w * (-3.5 * c.b);
    }
    close(
        receipt.diagnostics().stage_work.longitudinal,
        longitudinal,
        1e-13,
    );
    close(
        receipt.diagnostics().stage_work.transverse,
        transverse,
        1e-13,
    );
    let mut d = [PiecewiseModeCoefficients::ZERO; MODES];
    for (m, out) in d.iter_mut().enumerate() {
        for p in 0..2 {
            out.height[p] =
                3.0 * receipt.stages()[0][m].height[p] - receipt.stages()[1][m].height[p];
            for i in 0..T9_DOF {
                out.poloidal[i][p] = 3.0 * receipt.stages()[0][m].poloidal[i][p]
                    - receipt.stages()[1][m].poloidal[i][p];
                out.transverse[i][p] = 3.0 * receipt.stages()[0][m].transverse[i][p]
                    - receipt.stages()[1][m].transverse[i][p];
            }
        }
    }
    close(
        receipt.diagnostics().stage_work.temporal,
        op.energy(&d).unwrap().total() / 4.0,
        1e-14,
    );
    assert!(receipt.diagnostics().stage_work.temporal > 0.0);
    assert!(receipt.diagnostics().stage_work.relative_balance < 1e-12);
    assert!(receipt.diagnostics().cell_work.relative_balance < 1e-12);
}

#[test]
fn cached_water_plan_preserves_forced_then_unforced_multicycle_history() {
    let op = operator([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]);
    let dt = 1.0 / 8.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits(), &mut budget()).unwrap();
    let mut work = budget();
    let mut state = op.rest(0.0).unwrap();
    let mut previous_endpoint = None;
    let mut switch_energy = 0.0;
    let mut final_energy = 0.0;
    let mut maximum_unforced_increase = 0.0_f64;
    let mut maximum_roundoff_allowance = 0.0_f64;
    let forcing = |time: f64| {
        let triangle = if time <= 0.5 {
            2.0 * time
        } else if time <= 1.0 {
            2.0 * (1.0 - time)
        } else {
            0.0
        };
        let mut loads = [Traction::ZERO; MODES];
        for (m, load) in loads.iter_mut().enumerate() {
            let mode = (m + 1) as f64;
            load.normal = [10.0 * triangle / mode, -3.0 * triangle / mode];
            load.shear = [
                [0.002 * triangle * mode, -0.001 * triangle],
                [-0.0015 * triangle, 0.0007 * triangle * mode],
            ];
        }
        loads
    };
    // Eight seconds spans several oscillations of the existing wave catalogue.
    // Only the first second is forced; one immutable plan serves every cell.
    for index in 0..64 {
        let start = index as f64 * dt;
        let cell = op
            .traction_cell(start, dt, forcing(start), forcing(start + dt))
            .unwrap();
        let receipt = state
            .prepare(&plan, &cell, limits(), &mut work)
            .unwrap()
            .commit();
        let packet = receipt.capture();
        if let Some(previous) = previous_endpoint {
            assert_eq!(packet.source, previous, "source word join at cell {index}");
        }
        previous_endpoint = Some(packet.stages[1]);
        assert_eq!(state.steps(), index + 1);
        assert_eq!(state.time().to_bits(), ((index + 1) as f64 * dt).to_bits());
        assert_eq!(packet.start, start.to_bits());
        assert_eq!(packet.duration, dt.to_bits());
        let incoming = op.energy(receipt.source()).unwrap().total();
        let outgoing = op.energy(state.values()).unwrap().total();
        if index == 8 {
            switch_energy = incoming;
            assert!(incoming > 1e-6);
            for mode in receipt.source() {
                for phase in 0..2 {
                    assert!(mode.poloidal.iter().any(|v| v[phase].abs() > 1e-12));
                    assert!(mode.transverse.iter().any(|v| v[phase].abs() > 1e-12));
                }
            }
            let point = [
                TurnCoordinate::from_word(3 << 59),
                TurnCoordinate::from_word(7 << 58),
            ];
            let velocity = op.readout(receipt.source(), point, 0.6).unwrap().velocity;
            assert!(velocity.iter().all(|component| component.abs() > 1e-8));
        }
        if index >= 8 {
            assert_eq!(cell.start_load(), &[Traction::ZERO; MODES]);
            assert_eq!(cell.end_load(), &[Traction::ZERO; MODES]);
            assert!(incoming > 0.0 && outgoing > 0.0);
            // Physical energy is independently integrated from the actual
            // fields. Permit local-polynomial/quadrature rounding at 4096
            // eps times the two positive energies, not a solver tolerance.
            let rounding = 4096.0 * f64::EPSILON * (incoming + outgoing);
            assert!(
                outgoing <= incoming + rounding,
                "unforced cell {index}: E_in={incoming:e}, E_out={outgoing:e}, allowance={rounding:e}"
            );
            maximum_unforced_increase = maximum_unforced_increase.max(outgoing - incoming);
            maximum_roundoff_allowance = maximum_roundoff_allowance.max(rounding);
        }
        final_energy = outgoing;
    }
    // Require observable ring-down while retaining a live wave field. These
    // broad regression margins are not a continuum damping-rate statement.
    assert!(final_energy < 0.999 * switch_energy);
    assert!(final_energy > 0.25 * switch_energy);
    eprintln!(
        "cached water history: 64 cells, 56 unforced; E_switch={switch_energy:e}, E_final={final_energy:e}, max positive increase={maximum_unforced_increase:e}, max rounding allowance={maximum_roundoff_allowance:e}"
    );
}

#[test]
fn receipt_preserves_original_affine_and_actual_stage_load_words() {
    let op = standard();
    let dt = 0.01;
    let start = 1_000_000_000.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits(), &mut budget()).unwrap();
    let mut a = [Traction::ZERO; MODES];
    let mut b = a;
    a[0].normal = [0.1, -0.0];
    b[0].normal = [0.2, 0.0];
    a[1].shear[0] = [0.003, -0.004];
    b[1].shear[0] = [-0.001, 0.002];
    let mut values = [PiecewiseModeCoefficients::ZERO; MODES];
    values[2].poloidal[3][1] = -0.0;
    let mut state = op.state(values, start).unwrap();
    let cell = op.traction_cell(start, dt, a, b).unwrap();
    let pending = state
        .prepare(&plan, &cell, limits(), &mut budget())
        .unwrap();
    let packet = pending.receipt().capture();
    assert_eq!(packet.parameters, op.parameters().bits());
    assert_eq!(packet.integer_waves, WAVES);
    assert_eq!(packet.source[2].poloidal[3][1], (-0.0_f64).to_bits());
    assert_eq!(packet.duration, dt.to_bits());
    assert_ne!(
        (f64::from_bits(packet.stage_times[1]) - start).to_bits(),
        packet.duration
    );
    assert_eq!(packet.endpoint_load[0][0][0], a[0].normal.map(f64::to_bits));
    assert_eq!(packet.endpoint_load[1][0][0], b[0].normal.map(f64::to_bits));
    assert_eq!(
        packet.stage_load[0][0][0],
        pending.receipt().stage_loads()[0][0]
            .normal
            .map(f64::to_bits)
    );
    let exact = (Q::from_float(a[0].normal[0]).unwrap() * q(2)
        + Q::from_float(b[0].normal[0]).unwrap())
        / q(3);
    assert_ne!(
        Q::from_float(f64::from_bits(packet.stage_load[0][0][0][0])).unwrap(),
        exact
    );
    for (sample, expected) in [
        (0.0, pending.receipt().source()),
        (1.0, pending.receipt().endpoint()),
    ] {
        assert_eq!(pending.receipt().sample(sample).unwrap(), *expected);
    }
    let derivative = pending.receipt().derivative(0.0).unwrap();
    close(
        derivative[0].height[0],
        (-4.0 * values[0].height[0] + 4.5 * pending.receipt().stages()[0][0].height[0]
            - 0.5 * pending.receipt().stages()[1][0].height[0])
            / dt,
        1e-15,
    );
    pending.cancel();
    assert_eq!(state.steps(), 0);
    assert_eq!(state.time().to_bits(), start.to_bits());
    assert_eq!(
        state.values()[2].poloidal[3][1].to_bits(),
        (-0.0_f64).to_bits()
    );
}

#[test]
fn preparation_refusals_drop_and_commit_preserve_the_actual_owner() {
    let op = standard();
    let other = standard();
    let dt = 1.0 / 64.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits(), &mut budget()).unwrap();
    let mut loads = [Traction::ZERO; MODES];
    loads[0].normal[0] = 0.1;
    let cell = op.traction_cell(0.0, dt, loads, loads).unwrap();
    let wrong = other.traction_cell(0.0, dt, loads, loads).unwrap();
    let mut state = op.rest(0.0).unwrap();
    assert!(matches!(
        state.prepare(&plan, &wrong, limits(), &mut budget()),
        Err(PiecewiseFlowError::Owner)
    ));
    let mut short = Budget::new(PIECEWISE_FLOW_STEP_WORK - 1);
    assert!(matches!(
        state.prepare(&plan, &cell, limits(), &mut short),
        Err(PiecewiseFlowError::Budget)
    ));
    assert_eq!(short.remaining(), PIECEWISE_FLOW_STEP_WORK - 1);
    let cancellation = Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Budget::with_cancellation(PIECEWISE_FLOW_STEP_WORK, cancellation);
    assert!(matches!(
        state.prepare(&plan, &cell, limits(), &mut cancelled),
        Err(PiecewiseFlowError::Cancelled)
    ));
    assert_eq!(cancelled.remaining(), 0);
    let small = PiecewiseFlowLimits {
        workspace_values: PIECEWISE_FLOW_WORKSPACE_VALUES - 1,
        ..limits()
    };
    assert!(matches!(
        state.prepare(&plan, &cell, small, &mut budget()),
        Err(PiecewiseFlowError::Storage { .. })
    ));
    let different_duration = op.traction_cell(0.0, dt * 2.0, loads, loads).unwrap();
    assert!(matches!(
        state.prepare(&plan, &different_duration, limits(), &mut budget()),
        Err(PiecewiseFlowError::Time)
    ));
    drop(
        state
            .prepare(&plan, &cell, limits(), &mut budget())
            .unwrap(),
    );
    assert_eq!(state.steps(), 0);
    assert_eq!(*state.values(), [PiecewiseModeCoefficients::ZERO; MODES]);
    let receipt = state
        .prepare(&plan, &cell, limits(), &mut budget())
        .unwrap()
        .commit();
    assert_eq!(state.steps(), 1);
    assert_eq!(state.time(), dt);
    assert_eq!(state.values(), receipt.endpoint());
    let zero_limits = PiecewiseFlowLimits {
        relative_stage_residual: 0.0,
        ..limits()
    };
    let next = op.traction_cell(dt, dt, loads, loads).unwrap();
    let before = *state.values();
    assert!(matches!(
        state.prepare(&plan, &next, zero_limits, &mut budget()),
        Err(PiecewiseFlowError::Diagnostic { .. })
    ));
    assert_eq!(*state.values(), before);
    assert_eq!(state.steps(), 1);
}

#[test]
fn huge_finite_gradients_refuse_an_overflowing_graph_normal_length() {
    let op = operator([1.0, 1.0, 0.1, 1.0, 0.2, 0.5]);
    let mut values = [PiecewiseModeCoefficients::ZERO; MODES];
    values[2].height[1] = 1.2e308;
    assert_eq!(
        op.readout(&values, [TurnCoordinate::from_word(0); 2], 0.5)
            .unwrap_err(),
        PiecewiseFlowError::Range("graph normal length")
    );
}

#[test]
fn finite_queries_have_no_slip_and_preserve_normalized_incompressibility() {
    let op = standard();
    let mut values = [PiecewiseModeCoefficients::ZERO; MODES];
    for (m, mode) in values.iter_mut().enumerate() {
        mode.height = [0.001 * (m + 1) as f64, -0.002];
        for i in 0..T9_DOF {
            mode.poloidal[i] = [0.001 * (i + 1) as f64, -0.0003];
            mode.transverse[i] = [0.0001, -0.0002 * (i + 1) as f64];
        }
    }
    let point = [
        TurnCoordinate::from_word(1 << 61),
        TurnCoordinate::from_word(1 << 60),
    ];
    let bottom = op.readout(&values, point, 0.0).unwrap();
    assert_eq!(bottom.velocity, [0.0; 3]);
    let readout = op.readout(&values, point, 0.4).unwrap();
    close(readout.graph_normal.iter().map(|v| v * v).sum(), 1.0, 1e-14);
    assert!(readout.velocity.iter().all(|v| v.is_finite()));
    assert_ne!(readout.velocity[1], 0.0);
    // Exercise each mode/phase with both sectors present, then their sum.
    let mut fields = Vec::new();
    for m in 0..MODES {
        for p in 0..2 {
            let mut field = [PiecewiseModeCoefficients::ZERO; MODES];
            field[m].height[p] = values[m].height[p];
            for i in 0..T9_DOF {
                field[m].poloidal[i][p] = values[m].poloidal[i][p];
                field[m].transverse[i][p] = values[m].transverse[i][p];
            }
            fields.push(field);
        }
    }
    fields.push(values);
    let sites = [
        ([3 << 59, 7 << 58], 0.21),
        ([5 << 58, 3 << 59], 0.43),
        ([5 << 59, 1 << 60], 0.76),
    ];
    let mut maximum_divergence = 0.0_f64;
    let mut maximum_truncation = 0.0_f64;
    for (index, field) in fields.iter().enumerate() {
        for (turns, depth) in sites {
            let point = turns.map(TurnCoordinate::from_word);
            // Both stencils stay inside the central element, away from joins.
            let coarse = velocity_derivatives(&op, field, point, depth, 9);
            let fine = velocity_derivatives(&op, field, point, depth, 10);
            let divergence: f64 = fine.iter().sum();
            // Fourth-order stencil truncation is estimated by step halving.
            // The 2e-9 /s floor allows Q48 phase-midpoint error and floating
            // Horner cancellation amplified by the physical differentiation.
            // This is a numerical regression tolerance, not an error enclosure.
            let truncation: f64 = coarse
                .iter()
                .zip(fine)
                .map(|(a, b)| (a - b).abs() / 15.0)
                .sum();
            let tolerance = 2e-9 + 2.0 * truncation;
            assert!(fine.iter().map(|v| v.abs()).sum::<f64>() > 1e-8);
            assert!(
                divergence.abs() <= tolerance,
                "field {index}, depth {depth}: derivatives {fine:?}, divergence {divergence:e}, tolerance {tolerance:e}"
            );
            maximum_divergence = maximum_divergence.max(divergence.abs());
            maximum_truncation = maximum_truncation.max(truncation);
        }
    }
    eprintln!(
        "actual-readout divergence: 21 mode/phase/site controls, max |div u|={maximum_divergence:e} /s, max stencil truncation estimate={maximum_truncation:e} /s"
    );
    assert!(op.field(&values, MODES, 0, 0, 0.0).is_err());
    assert!(op.readout(&values, point, f64::NAN).is_err());
}

fn velocity_derivatives(
    op: &PiecewiseOperator,
    values: &PiecewiseCoefficients,
    point: [TurnCoordinate; 2],
    depth: f64,
    step_bits: u32,
) -> [f64; 3] {
    let [h, _, _, _, _, k0] = op.parameters().values();
    let turn_word = 1_u64 << (64 - step_bits);
    let fraction = 2.0_f64.powi(-(step_bits as i32));
    let horizontal_step_m = std::f64::consts::TAU * fraction / k0;
    let vertical_step_m = h * fraction;
    std::array::from_fn(|axis| {
        let samples = [-2_i64, -1, 1, 2].map(|offset| {
            let mut site = point;
            let mut r = depth;
            if axis < 2 {
                let delta = turn_word * offset.unsigned_abs();
                let word = if offset < 0 {
                    point[axis].word().wrapping_sub(delta)
                } else {
                    point[axis].word().wrapping_add(delta)
                };
                site[axis] = TurnCoordinate::from_word(word);
            } else {
                r += offset as f64 * fraction;
            }
            op.readout(values, site, r).unwrap().velocity[axis]
        });
        let physical_step = if axis < 2 {
            horizontal_step_m
        } else {
            vertical_step_m
        };
        (samples[0] - 8.0 * samples[1] + 8.0 * samples[2] - samples[3]) / (12.0 * physical_step)
    })
}

use super::*;
use navier::free_surface::response::piecewise_flow::charge::{
    kernel::mixed::evaluate_cell as mixed_cell,
    radius::{
        DimensionalRadius, RadiusRefusal, RadiusWordsV1,
        kernel::mixed::evaluate_radius as mixed_radius, propose_mixed_radius,
    },
};

fn scalar_square(value: &[Q; 3]) -> Q {
    (0..3)
        .map(|t| {
            (0..3)
                .map(|u| &value[t] * &value[u] / q((t + u + 1) as i64))
                .sum::<Q>()
        })
        .sum()
}

fn exact(words: RadiusWordsV1) -> Q {
    if words.exponent >= 0 {
        Q::from_integer(BigInt::from(words.significand) << words.exponent as usize)
    } else {
        Q::new(
            BigInt::from(words.significand),
            BigInt::from(1) << (-words.exponent) as usize,
        )
    }
}

// Independent Newton interpolation and full signed monomial moments. No
// cleared native factors, diagonal Gram coefficients or split row are used.
fn block_oracle(
    packet: &PiecewiseCellWordsV1,
    dual: &DualNodeWords,
    m: usize,
    p: usize,
) -> (Q, Q, Q) {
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
    let delta = [&eta[2] / q(3), -q(4) * &eta[2] / q(3), eta[2].clone()];
    let load = |component: usize, phase: usize| {
        let [a, b] = affine(
            packet.endpoint_load[0][m][component][phase],
            packet.endpoint_load[1][m][component][phase],
        );
        [a, b, q(0)]
    };
    let normal = load(0, p);
    let sx = load(1, 1 - p);
    let sy = load(2, 1 - p);
    let tx = load(1, p);
    let ty = load(2, p);
    let nx = q(i64::from(WAVES[m][0]));
    let ny = q(i64::from(WAVES[m][1]));
    let sign = if p == 0 { q(-1) } else { q(1) };
    let shear = std::array::from_fn(|t| &sign * &k0 * (&nx * &sx[t] + &ny * &sy[t]) / (&q2 * &h));
    let transverse = std::array::from_fn(|t| &k0 * (-&ny * &tx[t] + &nx * &ty[t]));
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
        let left = q(DepthDescriptorV1::NODES_Q32[e] as i64) / q(1_i64 << 32);
        let mut alpha = outer(&normal, &[q(1)]);
        add_tensor(&mut alpha, &outer(&eta, &[q(1)]), -&restoring);
        add_tensor(&mut alpha, &outer(&delta, &[q(1)]), restoring.clone());
        add_tensor(
            &mut alpha,
            &time_derivative(v, &duration),
            -&rho * &h / &relative,
        );
        add_tensor(&mut alpha, v, -q(4) * &mu / &h);
        add_tensor(&mut alpha, &time_derivative(&tail_w, &duration), -&rho * &h);
        add_tensor(
            &mut alpha,
            &outer(&shear, &[q(1) - left, -&width]),
            -&relative,
        );
        add_tensor(&mut alpha, &space_derivative(z, &width), q(1));
        add_tensor(&mut alpha, &tail_z, -&relative);
        let mut beta = outer(&shear, &[q(1)]);
        add_tensor(
            &mut beta,
            &space_derivative(v, &width),
            -&mu / (&h * &relative),
        );
        add_tensor(&mut beta, w, -&mu / &h);
        add_tensor(&mut beta, z, q(1));
        let mut a = outer(&transverse, &[q(1)]);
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
    let eta_rate = [&eta[1] / &duration, q(2) * &eta[2] / &duration, q(0)];
    let kappa = std::array::from_fn(|t| &wp[t] - &eta_rate[t]);
    let j = &duration
        * (&restoring * scalar_square(&kappa)
            + &q2 * &h / &rho * &restoring * &restoring * scalar_square(&delta));
    let eta_end: Q = eta.into_iter().sum();
    energy += restoring * &eta_end * &eta_end / q(2);
    (duration * i, j, energy)
}

#[test]
fn mixed_all_six_signed_original_blocks_match_independent_rational_oracle() {
    let mut packet = empty([2.0, 3.0, 5.0, 7.0, 11.0, 0.5], 0.125);
    let mut dual = DualNodeWords::ZERO;
    for node in 0..3 {
        let states = if node == 0 {
            &mut packet.source
        } else {
            &mut packet.stages[node - 1]
        };
        for (m, state) in states.iter_mut().enumerate() {
            for p in 0..2 {
                let sign = if (m + p + node) % 2 == 0 { 1.0 } else { -1.0 };
                state.height[p] = (sign * (node + m + p + 1) as f64 / 16.0).to_bits();
                for (j, index) in [0, 8, 9, 53].into_iter().enumerate() {
                    state.poloidal[index][p] = (sign * (node + j + 1) as f64 / 32.0).to_bits();
                    state.transverse[index][p] =
                        (-sign * (m + node + j + 1) as f64 / 64.0).to_bits();
                }
                for (j, index) in [0, 8, 9, 71].into_iter().enumerate() {
                    dual.values[node][m].poloidal[index][p] =
                        (-sign * (node + j + 1) as f64 / 16.0).to_bits();
                    dual.values[node][m].transverse[index][p] =
                        (sign * (node + p + j + 1) as f64 / 32.0).to_bits();
                }
            }
        }
    }
    for (side, loads) in packet.endpoint_load.iter_mut().enumerate() {
        for (m, components) in loads.iter_mut().enumerate() {
            for (component, phases) in components.iter_mut().enumerate() {
                for (p, value) in phases.iter_mut().enumerate() {
                    let sign = if (side + m + component + p) % 2 == 0 {
                        1.0
                    } else {
                        -1.0
                    };
                    *value = (sign * (side + component + p + 1) as f64 / 8.0).to_bits();
                }
            }
        }
    }
    let before = (packet.clone(), dual.clone());
    let expected = (0..3)
        .flat_map(|m| (0..2).map(move |p| (m, p)))
        .map(|(m, p)| block_oracle(&packet, &dual, m, p))
        .fold((q(0), q(0), q(0)), |a, b| (a.0 + b.0, a.1 + b.1, a.2 + b.2));
    let actual = mixed_cell(&packet, &dual).unwrap();
    assert_eq!(ratio(actual.strain_dual()), expected.0);
    assert_eq!(ratio(actual.hilbert()), expected.1);
    assert_eq!(ratio(actual.endpoint_energy()), expected.2);
    assert_eq!(before, (packet, dual));
    eprintln!("all-six mixed oracle stats {:?}", actual.statistics());
}

#[test]
fn fixed_curvature_is_charged_and_affine_height_recovers_baseline() {
    let mut packet = empty([1.0; 6], 0.1);
    packet.source[0].height[0] = 1.0_f64.to_bits();
    let baseline = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    let mixed = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert!(mixed.strain_dual().is_zero());
    assert!(ratio(mixed.hilbert()) > ratio(baseline.kinematic()));
    let expected = block_oracle(&packet, &DualNodeWords::ZERO, 0, 0);
    assert_eq!(ratio(mixed.hilbert()), expected.1);
    assert!(mixed.endpoint_energy().is_zero());
    packet.source[0].height[0] = 0;
    packet.stages[0][0].height[0] = 1.0_f64.to_bits();
    packet.stages[1][0].height[0] = 3.0_f64.to_bits();
    let baseline = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    let mixed = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert_eq!(ratio(mixed.strain_dual()), ratio(baseline.momentum()));
    assert_eq!(ratio(mixed.hilbert()), ratio(baseline.kinematic()));
    assert_eq!(
        ratio(mixed.endpoint_energy()),
        ratio(baseline.endpoint_energy())
    );
    packet.stage_times = [27.0_f64.to_bits(), (-4.0_f64).to_bits()];
    let changed_clocks = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    assert_eq!(
        ratio(changed_clocks.strain_dual()),
        ratio(mixed.strain_dual())
    );
    assert_eq!(ratio(changed_clocks.hilbert()), ratio(mixed.hilbert()));
}

#[test]
fn mixed_radius_actual_roots_sum_and_refusals_use_complete_operands() {
    let mut packet = empty([1.0; 6], 0.1);
    packet.source[0].height[0] = 1.0_f64.to_bits();
    let mixed = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    for words in [
        RadiusWordsV1::ZERO,
        RadiusWordsV1 {
            significand: 3 << 62,
            exponent: -63,
        },
    ] {
        let prior = DimensionalRadius::admit(words).unwrap();
        let proposed = propose_mixed_radius(&prior, packet.duration, &mixed).unwrap();
        let result = mixed_radius(&prior, packet.duration, &mixed, &proposed).unwrap();
        let x = exact(words);
        let a = exact(proposed.combined_root);
        let b = exact(proposed.hilbert_root);
        let next = exact(result.radius().words());
        assert!(&a * &a >= &x * &x + ratio(mixed.strain_dual()) / q(4));
        assert!(&b * &b >= word(packet.duration) * ratio(mixed.hilbert()) / q(2));
        assert!(next >= a + b);
        let mut bad = proposed;
        bad.hilbert_root = RadiusWordsV1::ZERO;
        assert!(matches!(
            mixed_radius(&prior, packet.duration, &mixed, &bad),
            Err(RadiusRefusal::InsufficientRoot)
        ));
        bad = proposed;
        bad.next = RadiusWordsV1::ZERO;
        assert!(matches!(
            mixed_radius(&prior, packet.duration, &mixed, &bad),
            Err(RadiusRefusal::InsufficientSum)
        ));
    }
    let before = packet.clone();
    packet.duration = f64::NAN.to_bits();
    assert!(matches!(
        mixed_cell(&packet, &DualNodeWords::ZERO),
        Err(ChargeRefusal::Nonfinite)
    ));
    packet = before;
    packet.parameters[0] = 0;
    assert!(matches!(
        mixed_cell(&packet, &DualNodeWords::ZERO),
        Err(ChargeRefusal::Nonpositive)
    ));
}

#[test]
fn useful_mixed_dual_reoptimizes_the_actual_residual_without_moving_the_reference() {
    use navier::free_surface::response::piecewise_flow::{
        PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
    };
    use navier::free_surface::response::{Budget, Traction};
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let op = PiecewiseOperator::new(
        Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let dt = 1.0 / 256.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let dual_plan = PiecewiseDualPlan::new(&op, cl, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let zero = [Traction::ZERO; 3];
    let mut end = zero;
    end[0].normal[0] = 20.0 * dt;
    let cell = op.traction_cell(0.0, dt, zero, end).unwrap();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let packet = pending.receipt().capture();
    let baseline_dual = dual_plan
        .propose(pending.receipt(), cl, &mut budget)
        .unwrap();
    let mixed_dual = dual_plan
        .propose_mixed(pending.receipt(), cl, &mut budget)
        .unwrap();
    assert_ne!(baseline_dual, mixed_dual);
    for node in 0..3 {
        for m in 0..3 {
            assert_eq!(
                baseline_dual.values[node][m].transverse,
                mixed_dual.values[node][m].transverse
            );
        }
    }
    let old_dual = mixed_cell(&packet, &baseline_dual).unwrap();
    let zero_dual = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    let corrected = mixed_cell(&packet, &mixed_dual).unwrap();
    assert!(ratio(corrected.strain_dual()) < ratio(old_dual.strain_dual()));
    assert!(ratio(corrected.strain_dual()) < ratio(zero_dual.strain_dual()));
    assert_eq!(ratio(corrected.hilbert()), ratio(old_dual.hilbert()));
    assert_eq!(
        ratio(corrected.endpoint_energy()),
        ratio(old_dual.endpoint_energy())
    );
    assert_eq!(packet, pending.receipt().capture());
    eprintln!(
        "mixed optimizer I/old_dual={} I/zero={} stats={:?}",
        ratio(corrected.strain_dual()) / ratio(old_dual.strain_dual()),
        ratio(corrected.strain_dual()) / ratio(zero_dual.strain_dual()),
        corrected.statistics()
    );
    pending.cancel();
    assert_eq!(state.steps(), 0);
}

#[test]
fn compared_history_drop_second_failure_terminal_cancel_and_commit_are_atomic() {
    use navier::free_surface::response::piecewise_flow::{
        PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
    };
    use navier::free_surface::response::{Budget, Cancellation, Traction};
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let op = PiecewiseOperator::new(
        Parameters::new([1.0, 1000.0, 0.001, 9.81, 0.072, 0.7]).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let dt = 1.0 / 256.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let mut state = op.rest(0.0).unwrap();
    let initial_radius = DimensionalRadius::admit(RadiusWordsV1 {
        significand: 1 << 63,
        exponent: -80,
    })
    .unwrap();
    let initial = InitialDiscrepancyAssumption::bind(&state, initial_radius).unwrap();
    let mut history = ComparedHistory::new(&state, initial, cl).unwrap();
    let original = *state.values();
    let zero = [Traction::ZERO; 3];
    let mut end = zero;
    end[0].normal[0] = 1.0;
    let cell = op.traction_cell(0.0, dt, zero, end).unwrap();
    for cancel in [false, true] {
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let before = budget.remaining();
        let assessed = pending
            .assess_compared(
                &mut history,
                &DualNodeWords::ZERO,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut budget,
            )
            .unwrap();
        if cancel {
            assessed.cancel();
        } else {
            drop(assessed);
        }
        assert!(budget.remaining() < before);
        assert_eq!(*state.values(), original);
        assert_eq!(history.baseline().cells(), 0);
        assert_eq!(history.baseline().radius().words(), initial_radius.words());
        assert_eq!(history.mixed_radius().words(), initial_radius.words());
    }
    let mut bad = DualNodeWords::ZERO;
    bad.values[2][2].poloidal[71][1] = f64::NAN.to_bits();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    assert!(
        pending
            .assess_compared(
                &mut history,
                &DualNodeWords::ZERO,
                &bad,
                TractionJoin::Continuous,
                cl,
                &mut budget
            )
            .is_err()
    );
    assert!(budget.remaining() < before - PIECEWISE_CELL_CHARGE_WORK);
    assert_eq!(*state.values(), original);
    assert_eq!(history.baseline().cells(), 0);
    let cancellation = Cancellation::default();
    let mut cb = Budget::with_cancellation(1 << 60, cancellation.clone());
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let assessed = pending
        .assess_compared(
            &mut history,
            &DualNodeWords::ZERO,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut cb,
        )
        .unwrap();
    let spent = cb.remaining();
    cancellation.cancel();
    assert!(assessed.commit(&mut cb).is_err());
    assert_eq!(cb.remaining(), spent);
    assert_eq!(*state.values(), original);
    assert_eq!(state.steps(), 0);
    assert_eq!(history.baseline().cells(), 0);
    assert_eq!(history.mixed_radius().words(), initial_radius.words());
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let mut limited = Budget::new(
        2 * PIECEWISE_CELL_CHARGE_WORK
            + PIECEWISE_RADIUS_PROPOSAL_WORK
            + PIECEWISE_RADIUS_CHECK_WORK
            - 1,
    );
    assert!(
        pending
            .assess_compared(
                &mut history,
                &DualNodeWords::ZERO,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut limited
            )
            .is_err()
    );
    assert_eq!(limited.remaining(), PIECEWISE_CELL_CHARGE_WORK - 1);
    assert_eq!(state.steps(), 0);
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let checked = pending
        .assess_compared(
            &mut history,
            &DualNodeWords::ZERO,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget,
        )
        .unwrap()
        .commit(&mut budget)
        .unwrap();
    assert_eq!(history.baseline().cells(), 1);
    assert_eq!(state.steps(), 1);
    assert_eq!(
        checked.receipt().capture().stages[1],
        state.values().map(|m| PiecewiseModeWords {
            poloidal: m.poloidal.map(|v| v.map(f64::to_bits)),
            transverse: m.transverse.map(|v| v.map(f64::to_bits)),
            height: m.height.map(f64::to_bits)
        })
    );
    assert!(exact(history.baseline().radius().words()) >= exact(initial_radius.words()));
    assert!(exact(history.mixed_radius().words()) >= exact(initial_radius.words()));
    assert_eq!(
        ratio(checked.mixed_charge().endpoint_energy()),
        ratio(checked.baseline().charge().endpoint_energy())
    );
}

#[test]
fn mixed_input_capacity_boundaries_and_borrowed_words_are_preserved() {
    let mut p = empty([1.0; 6], 1.0);
    p.source[0].height[0] = 2.0_f64.powi(-256).to_bits();
    assert_eq!(
        mixed_cell(&p, &DualNodeWords::ZERO)
            .unwrap()
            .statistics()
            .fractional_bits,
        256
    );
    p.source[0].height[0] = 2.0_f64.powi(-257).to_bits();
    let before = p.clone();
    assert!(matches!(
        mixed_cell(&p, &DualNodeWords::ZERO),
        Err(ChargeRefusal::InputCapacity)
    ));
    assert_eq!(p, before);
    p = empty([1.0; 6], 1.0);
    p.parameters[0] = 2.0_f64.powi(63).to_bits();
    assert_eq!(
        mixed_cell(&p, &DualNodeWords::ZERO)
            .unwrap()
            .statistics()
            .integer_bits,
        64
    );
    p.parameters[0] = 2.0_f64.powi(64).to_bits();
    assert!(matches!(
        mixed_cell(&p, &DualNodeWords::ZERO),
        Err(ChargeRefusal::InputCapacity)
    ));
    p = empty([2.0_f64.powi(63); 6], 2.0_f64.powi(63));
    p.source[0].height[0] = 2.0_f64.powi(-256).to_bits();
    let before = p.clone();
    assert!(matches!(
        mixed_cell(&p, &DualNodeWords::ZERO),
        Err(ChargeRefusal::ArithmeticCapacity(_))
    ));
    assert_eq!(p, before);
}

#[test]
fn compared_variable_duration_jump_and_stale_legacy_paths_preserve_complete_priors() {
    use navier::free_surface::response::piecewise_flow::{
        PiecewiseFlowLimits, PiecewiseOperator, PiecewiseRadauPlan,
    };
    use navier::free_surface::response::{Budget, Traction};
    let mut budget = Budget::new(1 << 60);
    let limits = PiecewiseFlowLimits::default();
    let cl = PiecewiseChargeLimits::default();
    let op = PiecewiseOperator::new(
        Parameters::new([2.0, 3.0, 5.0, 7.0, 11.0, 0.5]).unwrap(),
        limits,
        &mut budget,
    )
    .unwrap();
    let mut state = op.rest(10.0).unwrap();
    let incoming = DimensionalRadius::admit(RadiusWordsV1 {
        significand: 1 << 63,
        exponent: -67,
    })
    .unwrap();
    let initial = InitialDiscrepancyAssumption::bind(&state, incoming).unwrap();
    let mut history = ComparedHistory::new(&state, initial, cl).unwrap();
    let zero = [Traction::ZERO; 3];
    let mut load = zero;
    for (m, value) in load.iter_mut().enumerate() {
        for p in 0..2 {
            value.normal[p] = (m + p + 1) as f64 / 16.0;
            value.shear[0][p] = -((m + p + 2) as f64) / 32.0;
            value.shear[1][p] = (2 * m + p + 1) as f64 / 64.0;
        }
    }
    let mut semantic = q(10);
    for (index, dt) in [0.1_f64, 0.2, 0.125].into_iter().enumerate() {
        let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
        let source = if index == 0 { zero } else { load };
        let endpoint = if index == 2 { zero } else { load };
        let cell = op
            .traction_cell(state.time(), dt, source, endpoint)
            .unwrap();
        let old = history.baseline().radius().words();
        let mixed = history.mixed_radius().words();
        if index == 1 {
            let wrong = op.traction_cell(state.time(), dt, zero, load).unwrap();
            let pending = state.prepare(&plan, &wrong, limits, &mut budget).unwrap();
            let before = budget.remaining();
            assert!(matches!(
                pending.assess_compared(
                    &mut history,
                    &DualNodeWords::ZERO,
                    &DualNodeWords::ZERO,
                    TractionJoin::Continuous,
                    cl,
                    &mut budget
                ),
                Err(PiecewiseChargeError::LoadJoin)
            ));
            assert_eq!(budget.remaining(), before);
            assert_eq!(history.baseline().radius().words(), old);
            assert_eq!(history.mixed_radius().words(), mixed);
        }
        let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
        let packet = pending.receipt().capture();
        if index == 0 {
            assert_ne!(
                word(packet.duration),
                word(packet.stage_times[1]) - word(packet.start)
            );
        }
        let checked = pending
            .assess_compared(
                &mut history,
                &DualNodeWords::ZERO,
                &DualNodeWords::ZERO,
                TractionJoin::Continuous,
                cl,
                &mut budget,
            )
            .unwrap()
            .commit(&mut budget)
            .unwrap();
        let a = exact(checked.baseline().radius_candidates().combined_root);
        let ma = exact(checked.mixed_radius_candidates().combined_root);
        assert!(
            &a * &a
                >= &exact(old) * &exact(old) + ratio(checked.baseline().charge().momentum()) / q(4)
        );
        assert!(
            &ma * &ma
                >= &exact(mixed) * &exact(mixed)
                    + ratio(checked.mixed_charge().strain_dual()) / q(4)
        );
        semantic += word(dt.to_bits());
        let time = history.baseline().semantic_end();
        let signed = if time.negative() {
            -natural(time.magnitude())
        } else {
            natural(time.magnitude())
        };
        assert_eq!(
            Q::new(signed, BigInt::from(1) << time.fractional_bits() as usize),
            semantic
        );
    }
    let dt = 1.0 / 64.0;
    let plan = PiecewiseRadauPlan::new(&op, dt, limits, &mut budget).unwrap();
    let jump = op.traction_cell(state.time(), dt, load, load).unwrap();
    let old = history.baseline().radius().words();
    let mixed = history.mixed_radius().words();
    let pending = state.prepare(&plan, &jump, limits, &mut budget).unwrap();
    let checked = pending
        .assess_compared(
            &mut history,
            &DualNodeWords::ZERO,
            &DualNodeWords::ZERO,
            TractionJoin::DeclaredJump,
            cl,
            &mut budget,
        )
        .unwrap()
        .commit(&mut budget)
        .unwrap();
    assert_eq!(
        checked.baseline().traction_join(),
        TractionJoin::DeclaredJump
    );
    assert!(exact(history.baseline().radius().words()) >= exact(old));
    assert!(exact(history.mixed_radius().words()) >= exact(mixed));
    let cell = op.traction_cell(state.time(), dt, load, load).unwrap();
    state
        .prepare(&plan, &cell, limits, &mut budget)
        .unwrap()
        .commit();
    let cell = op.traction_cell(state.time(), dt, load, load).unwrap();
    let pending = state.prepare(&plan, &cell, limits, &mut budget).unwrap();
    let before = budget.remaining();
    assert!(matches!(
        pending.assess_compared(
            &mut history,
            &DualNodeWords::ZERO,
            &DualNodeWords::ZERO,
            TractionJoin::Continuous,
            cl,
            &mut budget
        ),
        Err(PiecewiseChargeError::History(_))
    ));
    assert_eq!(budget.remaining(), before);
    assert_eq!(history.baseline().cells(), 4);
}

#[test]
fn mixed_zero_targets_and_outward_loose_candidates_follow_actual_guards() {
    use navier::free_surface::response::piecewise_flow::charge::radius::{
        MixedRadiusCandidates, RADIUS_MAX_EXPONENT,
    };
    let packet = empty([1.0; 6], 0.1);
    let charge = mixed_cell(&packet, &DualNodeWords::ZERO).unwrap();
    let one = RadiusWordsV1 {
        significand: 1 << 63,
        exponent: -63,
    };
    for words in [RadiusWordsV1::ZERO, one] {
        let prior = DimensionalRadius::admit(words).unwrap();
        let proposed = propose_mixed_radius(&prior, packet.duration, &charge).unwrap();
        assert_eq!(
            mixed_radius(&prior, packet.duration, &charge, &proposed)
                .unwrap()
                .radius()
                .words(),
            words
        );
    }
    let doubled = RadiusWordsV1 {
        exponent: -62,
        ..one
    };
    let loose = MixedRadiusCandidates {
        combined_root: doubled,
        hilbert_root: RadiusWordsV1::ZERO,
        next: doubled,
    };
    // With a positive prior, a loose outward result is valid; equality belongs
    // to this particular proposer, not to the pure checker contract.
    assert!(
        mixed_radius(
            &DimensionalRadius::admit(one).unwrap(),
            packet.duration,
            &charge,
            &loose
        )
        .is_ok()
    );
    assert!(matches!(
        mixed_radius(&DimensionalRadius::ZERO, packet.duration, &charge, &loose),
        Err(RadiusRefusal::NonzeroForZero)
    ));
    let mut invalid = MixedRadiusCandidates {
        combined_root: RadiusWordsV1::ZERO,
        hilbert_root: RadiusWordsV1::ZERO,
        next: one,
    };
    assert!(matches!(
        mixed_radius(&DimensionalRadius::ZERO, packet.duration, &charge, &invalid),
        Err(RadiusRefusal::NonzeroForZero)
    ));
    invalid.next = RadiusWordsV1 {
        significand: 1,
        exponent: 0,
    };
    assert!(matches!(
        mixed_radius(&DimensionalRadius::ZERO, packet.duration, &charge, &invalid),
        Err(RadiusRefusal::Noncanonical)
    ));
    invalid.next = RadiusWordsV1 {
        exponent: RADIUS_MAX_EXPONENT + 1,
        ..one
    };
    assert!(matches!(
        mixed_radius(&DimensionalRadius::ZERO, packet.duration, &charge, &invalid),
        Err(RadiusRefusal::Range)
    ));
    let proposed =
        propose_mixed_radius(&DimensionalRadius::ZERO, packet.duration, &charge).unwrap();
    for duration in [0.0_f64, -1.0] {
        assert!(matches!(
            mixed_radius(
                &DimensionalRadius::ZERO,
                duration.to_bits(),
                &charge,
                &proposed
            ),
            Err(RadiusRefusal::NonpositiveDuration)
        ));
    }
    assert!(matches!(
        mixed_radius(
            &DimensionalRadius::ZERO,
            f64::NAN.to_bits(),
            &charge,
            &proposed
        ),
        Err(RadiusRefusal::NonfiniteDuration)
    ));
}

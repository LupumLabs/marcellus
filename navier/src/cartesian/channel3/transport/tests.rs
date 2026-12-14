use super::*;
use std::f64::consts::TAU;

mod capture;

struct TrackedBudget {
    budget: ChannelBudget3,
    initial: u64,
}
impl TrackedBudget {
    fn new(initial: u64) -> Self {
        Self {
            budget: ChannelBudget3::new(initial),
            initial,
        }
    }
    fn with_cancellation(initial: u64, cancel: ChannelCancellation3) -> Self {
        Self {
            budget: ChannelBudget3::with_cancellation(initial, cancel),
            initial,
        }
    }
}
impl std::ops::Deref for TrackedBudget {
    type Target = ChannelBudget3;
    fn deref(&self) -> &ChannelBudget3 {
        &self.budget
    }
}
impl std::ops::DerefMut for TrackedBudget {
    fn deref_mut(&mut self) -> &mut ChannelBudget3 {
        &mut self.budget
    }
}
impl Drop for TrackedBudget {
    fn drop(&mut self) {
        eprintln!(
            "centered unit credits: {} ({})",
            self.initial - self.budget.remaining(),
            std::thread::current().name().unwrap_or("unnamed")
        );
    }
}

fn operator(ny: usize) -> ChannelStokes3 {
    ChannelStokes3::new(
        [3, ny, 4],
        [3.0, ny as f64 / 2.0, 4.0 / 3.0],
        0.25,
        GridLimits {
            cells: usize::MAX,
            faces: usize::MAX,
        },
    )
    .unwrap()
}
fn encode([nx, ny, nz]: [usize; 3], a: usize, [x, y, z]: [usize; 3]) -> usize {
    match a {
        0 => x + nx * (y + ny * z),
        1 => nx * ny * nz + x + nx * (y + (ny - 1) * z),
        _ => nx * (2 * ny - 1) * nz + x + nx * (y + ny * z),
    }
}
fn decode(op: &ChannelStokes3, face: usize) -> (usize, [usize; 3]) {
    let [nx, ny, nz] = op.shape();
    let n = nx * ny * nz;
    let v = nx * (ny - 1) * nz;
    let (a, local, rows) = if face < n {
        (0, face, ny)
    } else if face < n + v {
        (1, face - n, ny - 1)
    } else {
        (2, face - n - v, ny)
    };
    (a, [local % nx, local / nx % rows, local / nx / rows])
}
fn oracle(op: &ChannelStokes3, u: &[f64], face: usize) -> (f64, f64, [f64; 2]) {
    let shape = op.shape();
    let (a, c) = decode(op, face);
    let rows = shape[1] - usize::from(a == 1);
    let mut convection = 0.0;
    let mut divergence = 0.0;
    let mut cuts = [0.0; 2];
    for b in 0..3 {
        for forward in [false, true] {
            let sign = if forward { 1.0 } else { -1.0 };
            let cut = b == 1 && ((!forward && c[1] == 0) || (forward && c[1] + 1 == rows));
            let (speed, transported) = if cut {
                if a == 1 {
                    (u[face] / 2.0, u[face] / 2.0)
                } else {
                    (0.0, 0.0)
                }
            } else {
                let mut minus = c;
                if !forward {
                    minus[b] = (minus[b] + shape[b] - 1) % shape[b];
                }
                let mut plus = minus;
                plus[b] = (plus[b] + 1) % shape[b];
                let mut head = minus;
                head[a] = (head[a] + 1) % shape[a];
                (
                    (u[encode(shape, b, minus)] + u[encode(shape, b, head)]) / 2.0,
                    (u[encode(shape, a, minus)] + u[encode(shape, a, plus)]) / 2.0,
                )
            };
            let transfer = sign * op.inverse[b] * speed * transported;
            convection += transfer;
            divergence += sign * op.inverse[b] * speed;
            if cut && a == 1 {
                cuts[usize::from(forward)] = -op.volume * transfer;
            }
        }
    }
    (convection, divergence, cuts)
}
fn policy() -> ChannelTransportLimits3 {
    ChannelTransportLimits3 {
        flow: ChannelLimits3 {
            workspace_values: 1_000_000,
            source_divergence: 1e-9,
            momentum: 1e-11,
            divergence: 1e-9,
            velocity_imaginary: 1e-9,
            pressure_imaginary: 1e-8,
            clock_error: 1e-14,
            residual_work: 1e-7,
            pressure_work: 1e-7,
            external_work: 1e6,
            temporal_loss: 1e6,
            viscous_loss: 1e6,
            wall_momentum: 1e6,
            momentum_balance: 1e-8,
            work_balance: 1e-8,
            reconstruction: 1e-10,
            derivative_rounding: 1e-9,
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        divergence_inheritance: 1e-11,
        absolute_divergence_work: 1e-7,
        convection_pairing: 1e-8,
        cut_balance: 1e-8,
        residual_rounding: 1e-9,
    }
}
#[derive(Debug, PartialEq, Eq)]
struct FrameSnapshot {
    velocity: Vec<u64>,
    pressure: Vec<u64>,
    time: u64,
    step: u64,
    velocity_allocation: usize,
    pressure_allocation: usize,
}
type Snapshot = Vec<FrameSnapshot>;
fn snapshot(s: &ChannelState3<'_>) -> Snapshot {
    std::iter::once(s.current())
        .chain(s.previous())
        .map(|f| FrameSnapshot {
            velocity: f.velocity().values().iter().map(|x| x.to_bits()).collect(),
            pressure: f.pressure().values().iter().map(|x| x.to_bits()).collect(),
            time: f.time().to_bits(),
            step: f.step(),
            velocity_allocation: f.velocity().values().as_ptr() as usize,
            pressure_allocation: f.pressure().values().as_ptr() as usize,
        })
        .collect()
}
fn solenoidal(op: &ChannelStokes3) -> Vec<f64> {
    let shape = op.shape();
    let [nx, ny, nz] = shape;
    let psi = |x: usize, y: usize, z: usize| {
        if y == 0 || y == ny {
            0.0
        } else {
            0.02 * (TAU * x as f64 / nx as f64).sin()
                * (std::f64::consts::PI * y as f64 / ny as f64).sin().powi(2)
                * (TAU * (z as f64 + 0.5) / nz as f64).sin()
        }
    };
    let chi = |x: usize, y: usize, z: usize| {
        0.015
            * (2.0 * TAU * x as f64 / nx as f64).cos()
            * (std::f64::consts::PI * (y as f64 + 0.5) / ny as f64)
                .sin()
                .powi(2)
            * (TAU * z as f64 / nz as f64).cos()
    };
    (0..op.face_count())
        .map(|f| {
            let (a, [x, y, z]) = decode(op, f);
            match a {
                0 => {
                    op.inverse[1] * (psi((x + 1) % nx, y + 1, z) - psi((x + 1) % nx, y, z))
                        + op.inverse[2]
                            * (chi((x + 1) % nx, y, (z + 1) % nz) - chi((x + 1) % nx, y, z))
                }
                1 => -op.inverse[0] * (psi((x + 1) % nx, y + 1, z) - psi(x, y + 1, z)),
                _ => {
                    -op.inverse[0] * (chi((x + 1) % nx, y, (z + 1) % nz) - chi(x, y, (z + 1) % nz))
                }
            }
        })
        .collect()
}

#[test]
fn coordinate_flux_oracle_covers_nine_pairs_seams_dual_inheritance_and_cut_balance() {
    for ny in [1, 2, 3, 5] {
        let op = operator(ny);
        assert_eq!(op.inverse, [1.0, 2.0, 3.0]);
        let u: Vec<_> = (0..op.face_count())
            .map(|f| ((f * 7 % 17) as f64 - 8.0) / 8.0)
            .collect();
        let e = if ny == 1 {
            2 * op.face_count()
        } else {
            3 * op.face_count() - 12
        };
        let mut work = TrackedBudget::new((e + op.face_count()) as u64);
        let rhs = flux::effective_force(&op, &u, &vec![0.0; u.len()], &mut work).unwrap();
        assert_eq!(work.remaining(), 0);
        let mut left = 0.0;
        let mut right = 0.0;
        let mut momentum = [0.0; 3];
        let mut cuts = [0.0; 2];
        let mut d = vec![0.0; op.cells()];
        for (f, &value) in u.iter().enumerate() {
            let (a, c) = decode(&op, f);
            let mut h = c;
            h[a] = (h[a] + 1) % op.shape()[a];
            let tail = c[0] + 3 * (c[1] + ny * c[2]);
            let head = h[0] + 3 * (h[1] + ny * h[2]);
            d[tail] += op.inverse[a] * value;
            d[head] -= op.inverse[a] * value;
        }
        for face in 0..op.face_count() {
            let (c, dual, cut) = oracle(&op, &u, face);
            let actual = flux::row(&op, &u, face).unwrap();
            assert_eq!(rounded(actual.convection, "test").unwrap(), c);
            assert_eq!(rhs[face], -c);
            assert_eq!(rounded(actual.divergence, "test").unwrap(), dual);
            let f = op.layout.face(face).unwrap();
            assert_eq!(dual, 0.5 * (d[f.tail()] + d[f.head()]));
            for side in 0..2 {
                assert!(
                    (rounded(actual.cut_reaction[side], "test").unwrap() - cut[side]).abs() < 1e-14
                );
                cuts[side] += cut[side];
            }
            left += u[face] * c;
            right += 0.5 * dual * u[face] * u[face];
            momentum[f.axis().index()] += op.volume * c;
        }
        assert_eq!(left, right);
        assert!(momentum[0].abs() < 1e-12);
        assert!(momentum[2].abs() < 1e-12);
        assert!((momentum[1] + cuts[0] + cuts[1]).abs() < 1e-12);
    }
}
#[test]
fn coincident_normal_cuts_are_nonzero_even_when_convection_and_total_reaction_cancel() {
    let op = operator(2);
    let mut u = vec![0.0; op.face_count()];
    u[op.cells()..op.cells() + op.layout.normal_faces()].fill(1.0);
    for face in op.cells()..op.cells() + op.layout.normal_faces() {
        let row = flux::row(&op, &u, face).unwrap();
        assert!(row.convection.is_none());
        let lower = rounded(row.cut_reaction[0], "test").unwrap();
        let upper = rounded(row.cut_reaction[1], "test").unwrap();
        assert!(lower > 0.0);
        assert_eq!(lower, -upper);
    }
}
#[test]
fn exact_cfl_selects_original_words_by_the_exact_sum_sign() {
    let tiny = f64::from_bits(1);
    let words = [
        0.0,
        -0.0,
        tiny,
        -tiny,
        f64::MIN_POSITIVE,
        -f64::MIN_POSITIVE,
        0.25,
        -0.25,
        0.25_f64.next_up(),
        -0.25_f64.next_up(),
        1.0,
        -1.0,
        f64::MAX,
        -f64::MAX,
    ];
    let interior = CenteredBoundary3::Interior {
        minus: 0,
        plus: 1,
        advector_minus: 0,
        advector_plus: 1,
    };
    let zero = num_rational::BigRational::from_integer(0.into());
    for a in words {
        for b in words {
            let sum = num_rational::BigRational::from_float(a).unwrap()
                + num_rational::BigRational::from_float(b).unwrap();
            for forward in [false, true] {
                let expected = if forward { sum > zero } else { sum < zero };
                assert_eq!(
                    flux::outgoing_advector_words(&[a, b], interior, forward)
                        .map(|v| v.map(f64::to_bits)),
                    expected.then_some([a.to_bits(), b.to_bits()])
                );
            }
        }
        for side in [ChannelSide3::Lower, ChannelSide3::Upper] {
            for forward in [false, true] {
                let cut = CenteredBoundary3::NormalCut { side, face: 0 };
                let expected = if forward { a > 0.0 } else { a < 0.0 };
                assert_eq!(
                    flux::outgoing_advector_words(&[a], cut, forward).map(|v| v.map(f64::to_bits)),
                    expected.then_some([a.to_bits(), 0.0_f64.to_bits()])
                );
                assert!(
                    flux::outgoing_advector_words(
                        &[a],
                        CenteredBoundary3::ClosedTangentialWall { side },
                        forward
                    )
                    .is_none()
                );
            }
        }
    }
}

#[test]
fn exact_cfl_refuses_half_average_ties_hidden_by_the_readout() {
    let op = ChannelStokes3::new(
        [3, 1, 3],
        [3.0, 1.0, 3.0],
        0.25,
        GridLimits {
            cells: usize::MAX,
            faces: usize::MAX,
        },
    )
    .unwrap();
    for sign in [1.0, -1.0] {
        let mut u = vec![0.0; op.face_count()];
        u[..op.cells()].fill(sign * 0.25);
        u[0] = sign * 0.25_f64.next_up();
        assert!(matches!(
            flux::cfl(
                &op,
                &u,
                1.0,
                0.25,
                3,
                Some(1),
                &mut TrackedBudget::new(op.face_count() as u64)
            ),
            Err(Error::Cfl {
                iteration: 3,
                stage: Some(1),
                limit: 0.25,
                reading: 0.25,
                ..
            })
        ));
        let mut state = op.state(u, vec![0.0; op.cells()], 0.0).unwrap();
        let before = snapshot(&state);
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
            let credits = op.transport_cost(method, 12).unwrap().worst_case_operations;
            let mut work = TrackedBudget::new(credits);
            assert!(matches!(
                match method {
                    ChannelMethod3::BackwardEuler => {
                        state.prepare_centered_backward_euler(f(), 1.0, policy(), &mut work)
                    }
                    ChannelMethod3::RadauIIA => {
                        state.prepare_centered_radau(f(), f(), 1.0, policy(), &mut work)
                    }
                },
                Err(Error::Cfl {
                    iteration: 0,
                    stage: None,
                    reading: 0.25,
                    ..
                })
            ));
            assert!(work.remaining() < credits);
            assert_eq!(snapshot(&state), before);
        }
    }
}

#[test]
fn exact_cfl_keeps_geometry_and_timestep_word_limits() {
    let tiny = f64::from_bits(1);
    for (x_length, dt, velocity, admitted) in [
        (6.0, 0.5, 1.0, true),
        (6.0, 0.5_f64.next_up(), 1.0, false),
        (6.0_f64.next_down(), 0.5, 1.0, false),
        (6.0, f64::MAX, tiny, true),
        (6.0, tiny, f64::MAX, true),
        (6.0, f64::MAX, 1.0, false),
    ] {
        let op = ChannelStokes3::new(
            [3, 1, 3],
            [x_length, 1.0, 12.0],
            0.25,
            GridLimits {
                cells: usize::MAX,
                faces: usize::MAX,
            },
        )
        .unwrap();
        let mut u = vec![0.0; op.face_count()];
        u[..op.cells()].fill(velocity);
        let result = flux::cfl(
            &op,
            &u,
            dt,
            0.25,
            0,
            None,
            &mut TrackedBudget::new(op.face_count() as u64),
        );
        if admitted {
            assert!(result.unwrap() <= 0.25);
        } else {
            assert!(matches!(result, Err(Error::Cfl { .. })));
        }
    }
}

#[test]
fn exact_cfl_handles_signs_half_cell_cuts_and_rounded_at_limit_refusal() {
    let op = operator(1);
    let mut u = vec![0.0; op.face_count()];
    for sign in [1.0, -1.0] {
        u[..op.cells()].fill(sign);
        assert_eq!(
            flux::cfl(
                &op,
                &u,
                0.25,
                0.25,
                0,
                None,
                &mut TrackedBudget::new(op.face_count() as u64)
            )
            .unwrap(),
            0.25
        );
    }
    u[..op.cells()].fill(0.25);
    u[op.cells()..].fill(2.0_f64.powi(-57));
    assert!(matches!(
        flux::cfl(
            &op,
            &u,
            1.0,
            0.25,
            0,
            None,
            &mut TrackedBudget::new(op.face_count() as u64)
        ),
        Err(Error::Cfl { reading: 0.25, .. })
    ));
    // Alternating normal words cancel tangential advectors, isolating the
    // normal half-cell CFL instead of the larger tangential interior speed.
    let op = ChannelStokes3::new(
        [4, 2, 4],
        [4.0, 1.0, 4.0 / 3.0],
        0.25,
        GridLimits {
            cells: usize::MAX,
            faces: usize::MAX,
        },
    )
    .unwrap();
    let mut u = vec![0.0; op.face_count()];
    for sign in [1.0, -1.0] {
        for (face, value) in u
            .iter_mut()
            .enumerate()
            .skip(op.cells())
            .take(op.layout.normal_faces())
        {
            let (_, [x, _, z]) = decode(&op, face);
            *value = if (x + z).is_multiple_of(2) {
                sign
            } else {
                -sign
            };
        }
        assert_eq!(
            flux::cfl(
                &op,
                &u,
                0.25,
                0.25,
                0,
                None,
                &mut TrackedBudget::new(op.face_count() as u64)
            )
            .unwrap(),
            0.25
        );
        assert!(matches!(
            flux::cfl(
                &op,
                &u,
                0.25_f64.next_up(),
                0.25,
                0,
                None,
                &mut TrackedBudget::new(op.face_count() as u64)
            ),
            Err(Error::Cfl { .. })
        ));
    }
}
#[test]
fn nonlinear_histories_retain_original_forces_and_atomic_drop_commit_authority() {
    let op = operator(3);
    let initial = solenoidal(&op);
    let mut state = op
        .state(initial.clone(), vec![0.0; op.cells()], 0.0)
        .unwrap();
    for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
        let before = snapshot(&state);
        let cost = op.transport_cost(method, 12).unwrap();
        let mut work = TrackedBudget::new(cost.worst_case_operations);
        let force = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
        let p = if method == ChannelMethod3::BackwardEuler {
            state.prepare_centered_backward_euler(force(), 1.0 / 128.0, policy(), &mut work)
        } else {
            state.prepare_centered_radau(force(), force(), 1.0 / 128.0, policy(), &mut work)
        }
        .unwrap();
        assert!(p.receipt().refinement().is_none());
        assert!(p.receipt().iterations().len() > 1);
        assert!(p.receipt().operations() <= cost.worst_case_operations);
        assert!(p.receipt().diagnostics().work.defect.abs() < 1e-12);
        assert_eq!(p.receipt().diagnostics().work.external_work, 0.0);
        for i in 0..method.stages() {
            assert!(
                p.receipt()
                    .forcing()
                    .at(i)
                    .unwrap()
                    .values()
                    .iter()
                    .all(|x| *x == 0.0)
            );
        }
        drop(p);
        assert_eq!(snapshot(&state), before);
        assert!(work.remaining() < cost.worst_case_operations);
        let mut work = TrackedBudget::new(cost.worst_case_operations);
        let p = if method == ChannelMethod3::BackwardEuler {
            state.prepare_centered_backward_euler(force(), 1.0 / 128.0, policy(), &mut work)
        } else {
            state.prepare_centered_radau(force(), force(), 1.0 / 128.0, policy(), &mut work)
        }
        .unwrap();
        p.commit();
    }
    assert_eq!(state.current().step(), 2);
    assert_eq!(state.previous().unwrap().step(), 1);
    let mut linear = op.state(initial, vec![0.0; op.cells()], 0.0).unwrap();
    let mut nonlinear = op
        .state(solenoidal(&op), vec![0.0; op.cells()], 0.0)
        .unwrap();
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    linear
        .prepare_backward_euler(
            f(),
            1.0 / 128.0,
            policy().flow,
            &mut TrackedBudget::new(
                op.cost(ChannelMethod3::BackwardEuler)
                    .unwrap()
                    .worst_case_operations,
            ),
        )
        .unwrap()
        .commit();
    nonlinear
        .prepare_centered_backward_euler(
            f(),
            1.0 / 128.0,
            policy(),
            &mut TrackedBudget::new(
                op.transport_cost(ChannelMethod3::BackwardEuler, 12)
                    .unwrap()
                    .worst_case_operations,
            ),
        )
        .unwrap()
        .commit();
    assert!(
        linear
            .current()
            .velocity()
            .values()
            .iter()
            .zip(nonlinear.current().velocity().values())
            .any(|(a, b)| (a - b).abs() > 1e-7)
    );
}
#[test]
fn early_admission_and_spent_iteration_refusals_preserve_complete_history() {
    let op = operator(3);
    let mut state = op
        .state(solenoidal(&op), vec![0.0; op.cells()], 0.0)
        .unwrap();
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
    let before = snapshot(&state);
    let mut limit = policy();
    limit.flow.workspace_values = cost.minimum_workspace_values - 1;
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_centered_radau(f(), f(), 1.0 / 128.0, limit, &mut budget),
        Err(Error::Flow(ChannelError3::Storage { .. }))
    ));
    assert_eq!(budget.remaining(), cost.worst_case_operations);
    let mut budget = TrackedBudget::new(cost.worst_case_operations - 1);
    assert!(matches!(
        state.prepare_centered_radau(f(), f(), 1.0 / 128.0, policy(), &mut budget),
        Err(Error::Flow(ChannelError3::WorkAdmission { .. }))
    ));
    assert_eq!(budget.remaining(), cost.worst_case_operations - 1);
    let mut limit = policy();
    limit.max_iterations = 1;
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_centered_radau(f(), f(), 1.0 / 128.0, limit, &mut budget),
        Err(Error::Iterations { iterations: 1, .. })
    ));
    assert!(budget.remaining() < cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
    let foreign = operator(3);
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_centered_radau(
            foreign
                .acceleration(vec![0.0; foreign.face_count()])
                .unwrap(),
            f(),
            1.0 / 128.0,
            policy(),
            &mut budget
        ),
        Err(Error::Flow(ChannelError3::Owner))
    ));
    assert_eq!(budget.remaining(), cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
    let mut clocked = op
        .state(
            vec![0.0; op.face_count()],
            vec![0.0; op.cells()],
            2.0_f64.powi(-200),
        )
        .unwrap();
    let original = snapshot(&clocked);
    let mut limit = policy();
    limit.flow.clock_error = 0.0;
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    assert!(matches!(
        clocked.prepare_centered_radau(f(), f(), 3.0, limit, &mut budget),
        Err(Error::Flow(ChannelError3::Clock { .. }))
    ));
    assert_eq!(snapshot(&clocked), original);
    assert_eq!(budget.remaining(), cost.worst_case_operations);
}
#[test]
fn prime_fft_scratch_and_prior_debit_cancellation_preserve_state_and_spent_work() {
    let op = ChannelStokes3::new(
        [37, 1, 3],
        [37.0, 1.0, 3.0],
        0.25,
        GridLimits {
            cells: usize::MAX,
            faces: usize::MAX,
        },
    )
    .unwrap();
    let mut state = op
        .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], 0.0)
        .unwrap();
    let before = snapshot(&state);
    let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
    let mut limits = policy();
    limits.flow.workspace_values = cost.minimum_workspace_values;
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    match state.prepare_centered_radau(f(), f(), 1.0 / 128.0, limits, &mut budget) {
        Err(Error::Flow(ChannelError3::Storage { requested, limit })) => {
            assert!(requested > cost.minimum_workspace_values);
            assert_eq!(limit, cost.minimum_workspace_values);
        }
        other => panic!("expected actual scratch refusal, got {other:?}"),
    }
    assert!(budget.remaining() < cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
    let cancel = ChannelCancellation3::default();
    let mut budget = TrackedBudget::with_cancellation(cost.worst_case_operations, cancel.clone());
    budget.charge(7).unwrap();
    let remaining = budget.remaining();
    cancel.cancel();
    let mut enough = policy();
    enough.max_iterations = 11;
    assert!(matches!(
        state.prepare_centered_radau(f(), f(), 1.0 / 128.0, enough, &mut budget),
        Err(Error::Flow(ChannelError3::Cancelled))
    ));
    assert_eq!(budget.remaining(), remaining);
    assert_eq!(snapshot(&state), before);
}
#[test]
fn costs_match_predeclared_matrix_and_actual_accumulator_size() {
    assert_eq!(std::mem::size_of::<Sum>(), 32);
    for (n, be, rk, slots) in [
        (8, 3_673_324, 14_620_776, 47_706),
        (16, 29_763_660, 118_690_104, 306_474),
        (24, 100_874_796, 402_515_592, 1_005_562),
        (32, 239_610_508, 956_404_824, 2_366_154),
    ] {
        let op = ChannelStokes3::new(
            [n; 3],
            [TAU, 1.0, TAU],
            0.15,
            GridLimits {
                cells: usize::MAX,
                faces: usize::MAX,
            },
        )
        .unwrap();
        assert_eq!(
            op.transport_cost(ChannelMethod3::BackwardEuler, 12)
                .unwrap()
                .worst_case_operations,
            be
        );
        let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
        assert_eq!(cost.worst_case_operations, rk);
        assert_eq!(cost.minimum_workspace_values, slots);
    }
}

#[test]
fn once_lagged_solve_and_zero_account_do_not_supply_a_nonlinear_solution() {
    let op = operator(3);
    let source = solenoidal(&op);
    let zero = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
        let mut budget =
            TrackedBudget::new(op.transport_cost(method, 12).unwrap().worst_case_operations);
        let mut fields = Vec::new();
        for _ in 0..method.stages() {
            let values =
                flux::effective_force(&op, &source, &vec![0.0; op.face_count()], &mut budget)
                    .unwrap();
            fields.push(op.acceleration(values).unwrap());
        }
        let effective = if method == ChannelMethod3::BackwardEuler {
            ChannelForcing3::BackwardEuler(fields.pop().unwrap())
        } else {
            let endpoint = fields.pop().unwrap();
            ChannelForcing3::RadauIIA {
                one_third: fields.pop().unwrap(),
                endpoint,
            }
        };
        let solved = spectral::solve(
            &op,
            &source,
            &effective,
            1.0 / 128.0,
            policy().flow.workspace_values,
            &mut budget,
        )
        .unwrap();
        let refs: Vec<_> = solved
            .pairs
            .iter()
            .map(|(u, p)| (u.as_slice(), p.as_slice()))
            .collect();
        let stale = super::super::measure::assess(
            &op,
            &source,
            &refs,
            &effective,
            1.0 / 128.0,
            &mut budget,
        )
        .unwrap();
        assert!(stale.stages().iter().all(|s| s.maximum_momentum() < 1e-11));
        let original = if method == ChannelMethod3::BackwardEuler {
            ChannelForcing3::BackwardEuler(zero())
        } else {
            ChannelForcing3::RadauIIA {
                one_third: zero(),
                endpoint: zero(),
            }
        };
        let fresh =
            measure::assess(&op, &source, &refs, &original, 1.0 / 128.0, &mut budget).unwrap();
        assert!(fresh.residual() > 1e-8);
        assert!(fresh.work.defect.abs() < 1e-12);
        assert!(fresh.work.external_work == 0.0);
    }
}

#[test]
fn both_stage_pressures_and_original_source_enter_fresh_candidate_measurement() {
    let op = operator(3);
    let source = op.velocity(solenoidal(&op)).unwrap();
    let first = op.velocity(source.values().to_vec()).unwrap();
    let endpoint = op
        .velocity(source.values().iter().map(|x| 0.9 * x).collect())
        .unwrap();
    let p0 = op.pressure(vec![0.0; op.cells()]).unwrap();
    let mut words = vec![0.0; op.cells()];
    words[1] = 0.125;
    let p1 = op.pressure(words).unwrap();
    let f1 = op.acceleration(vec![0.015625; op.face_count()]).unwrap();
    let f2 = op.acceleration(vec![-0.03125; op.face_count()]).unwrap();
    let rows = (2 + 4) * op.face_count() + 2 * op.cells();
    let mut work = TrackedBudget::new((rows * 3) as u64);
    let a = op
        .measure_centered_radau(
            &source,
            [(&first, &p0), (&endpoint, &p0)],
            [&f1, &f2],
            1.0 / 128.0,
            policy().flow.workspace_values,
            &mut work,
        )
        .unwrap();
    let b = op
        .measure_centered_radau(
            &source,
            [(&first, &p1), (&endpoint, &p0)],
            [&f1, &f2],
            1.0 / 128.0,
            policy().flow.workspace_values,
            &mut work,
        )
        .unwrap();
    assert!(
        a.stages()[0]
            .momentum_residual()
            .iter()
            .zip(b.stages()[0].momentum_residual())
            .any(|(a, b)| (a - b).abs() > 0.1)
    );
    assert_eq!(
        a.stages()[1].momentum_residual(),
        b.stages()[1].momentum_residual()
    );
    let source2 = op.velocity(vec![0.0; op.face_count()]).unwrap();
    let c = op
        .measure_centered_radau(
            &source2,
            [(&first, &p1), (&endpoint, &p0)],
            [&f1, &f2],
            1.0 / 128.0,
            policy().flow.workspace_values,
            &mut work,
        )
        .unwrap();
    assert!(
        c.stages()[0]
            .momentum_residual()
            .iter()
            .zip(b.stages()[0].momentum_residual())
            .any(|(a, b)| (a - b).abs() > 1.0)
    );
    assert!(
        c.stages()[1]
            .momentum_residual()
            .iter()
            .zip(b.stages()[1].momentum_residual())
            .any(|(a, b)| (a - b).abs() > 1.0)
    );
    assert_eq!(work.remaining(), 0);
}

#[test]
fn one_refinement_cannot_bypass_strict_threshold_or_change_refused_history() {
    let op = operator(3);
    let mut state = op
        .state(solenoidal(&op), vec![0.0; op.cells()], 0.0)
        .unwrap();
    let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
    let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    state
        .prepare_centered_radau(f(), f(), 1.0 / 128.0, policy(), &mut budget)
        .unwrap()
        .commit();
    let before = snapshot(&state);
    let mut impossible = policy();
    impossible.flow.momentum = 0.0;
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    match state.prepare_centered_radau(f(), f(), 1.0 / 128.0, impossible, &mut budget) {
        Err(Error::Noncontraction {
            previous, actual, ..
        }) => assert!(actual > 0.5 * previous),
        other => panic!("expected observed noncontraction under zero tolerance, got {other:?}"),
    }
    assert!(budget.remaining() < cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
}

#[test]
fn candidate_first_and_endpoint_cfl_refusals_preserve_zero_source_and_work() {
    let op = operator(1);
    let mut state = op
        .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], 0.0)
        .unwrap();
    let before = snapshot(&state);
    let force = |amplitude| {
        let mut values = vec![0.0; op.face_count()];
        values[..op.cells()].fill(amplitude);
        op.acceleration(values).unwrap()
    };
    for (first, last, stage) in [(30_000.0, 0.0, 0), (0.0, 30_000.0, 1)] {
        let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
        let mut work = TrackedBudget::new(cost.worst_case_operations);
        match state.prepare_centered_radau(
            force(first),
            force(last),
            1.0 / 128.0,
            policy(),
            &mut work,
        ) {
            Err(Error::Cfl {
                iteration: 1,
                stage: Some(actual),
                ..
            }) => assert_eq!(actual, stage),
            other => panic!("expected candidate-stage CFL refusal, got {other:?}"),
        }
        assert!(work.remaining() < cost.worst_case_operations);
        assert_eq!(snapshot(&state), before);
    }
}

#[test]
fn conservative_average_range_refusal_and_huge_cost_overflow_do_not_claim_admission() {
    let op = operator(2);
    let mut u = vec![0.0; op.face_count()];
    u[op.cells()] = f64::from_bits(1);
    let mut state = op.state(u, vec![0.0; op.cells()], 0.0).unwrap();
    let before = snapshot(&state);
    let cost = op
        .transport_cost(ChannelMethod3::BackwardEuler, 12)
        .unwrap();
    let mut budget = TrackedBudget::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_centered_backward_euler(
            op.acceleration(vec![0.0; op.face_count()]).unwrap(),
            1.0 / 128.0,
            policy(),
            &mut budget
        ),
        Err(Error::Flow(ChannelError3::Arithmetic(
            "centered dual average"
        )))
    ));
    assert!(budget.remaining() < cost.worst_case_operations);
    assert_eq!(snapshot(&state), before);
    #[cfg(target_pointer_width = "64")]
    {
        let huge = ChannelStokes3::new(
            [1 << 52, 1, 1536],
            [(1_u64 << 52) as f64, 1.0, 1536.0],
            0.25,
            GridLimits {
                cells: usize::MAX,
                faces: usize::MAX,
            },
        )
        .unwrap();
        assert!(matches!(
            huge.transport_cost(ChannelMethod3::RadauIIA, 12),
            Err(Error::Flow(ChannelError3::StorageOverflow))
        ));
    }
}

// Dense evidence uses coordinate equations, without native topology or stencils.
struct DenseVisits(u64, u64);
impl DenseVisits {
    fn charge(&mut self, n: usize) {
        self.0 += n as u64;
        assert!(self.0 <= self.1, "independent dense-entry admission");
    }
}
impl Drop for DenseVisits {
    fn drop(&mut self) {
        eprintln!("refinement independent dense-entry visits: {}", self.0);
    }
}
fn mixed_action(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    dt: f64,
    pairs: &[(Vec<f64>, Vec<f64>)],
    visits: &mut DenseVisits,
) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
    let shape = op.shape();
    let [nx, ny, nz] = shape;
    let m = op.face_count();
    let n = op.cells();
    let s = method.stages();
    let c = op.inverse_spacing();
    let rates = op.rates();
    let (scale, temporal) = match method {
        ChannelMethod3::BackwardEuler => (1.0, [[1.0, 0.0], [0.0, 0.0]]),
        ChannelMethod3::RadauIIA => (2.0, [[3.0, 1.0], [-9.0, 5.0]]),
    };
    let lambda = scale * dt;
    let cell = |[x, y, z]: [usize; 3]| x + nx * (y + ny * z);
    let mut rhs = vec![vec![0.0; m]; s];
    let mut g = vec![vec![0.0; n]; s];
    for stage in 0..s {
        for (face, rhs_face) in rhs[stage].iter_mut().enumerate() {
            let (a, at) = decode(op, face);
            let value = pairs[stage].0[face];
            visits.charge(1);
            let rows = ny - usize::from(a == 1);
            let mut loss = 0.0;
            for axis in 0..3 {
                for forward in [false, true] {
                    let mut there = at;
                    let neighbor = if axis == 1 {
                        if forward {
                            if at[1] + 1 < rows {
                                there[1] += 1;
                                true
                            } else {
                                false
                            }
                        } else if at[1] > 0 {
                            there[1] -= 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        let count = [nx, ny, nz][axis];
                        there[axis] = (at[axis] + if forward { 1 } else { count - 1 }) % count;
                        true
                    };
                    if neighbor {
                        visits.charge(1);
                        loss += rates[axis] * (value - pairs[stage].0[encode(shape, a, there)]);
                    } else {
                        loss += rates[1] * if a == 1 { value } else { 2.0 * value };
                    }
                }
            }
            let mut head = at;
            head[a] = (head[a] + 1) % shape[a];
            visits.charge(2 + s);
            let gradient = c[a] * (pairs[stage].1[cell(head)] - pairs[stage].1[cell(at)]);
            *rhs_face = lambda * (loss + gradient);
            for other in 0..s {
                *rhs_face += temporal[stage][other] * pairs[other].0[face];
            }
            g[stage][cell(at)] += c[a] * value;
            g[stage][cell(head)] -= c[a] * value;
            visits.charge(3);
        }
    }
    (rhs, g)
}
fn dense_mixed(
    op: &ChannelStokes3,
    method: ChannelMethod3,
    dt: f64,
    rhs: &[Vec<f64>],
    g: &[Vec<f64>],
    visits: &mut DenseVisits,
) -> Vec<(Vec<f64>, Vec<f64>)> {
    let m = op.face_count();
    let n = op.cells();
    let s = method.stages();
    let width = m + n;
    let len = s * width;
    let mut a = vec![0.0; len * len];
    let mut b = vec![0.0; len];
    for col in 0..len {
        let mut basis = vec![(vec![0.0; m], vec![0.0; n]); s];
        let stage = col / width;
        let local = col % width;
        if local < m {
            basis[stage].0[local] = 1.0;
        } else {
            basis[stage].1[local - m] = 1.0;
        }
        let (h, d) = mixed_action(op, method, dt, &basis, visits);
        for stage in 0..s {
            for face in 0..m {
                visits.charge(1);
                a[(stage * width + face) * len + col] = h[stage][face];
            }
            for cell in 0..n {
                visits.charge(1);
                a[(stage * width + m + cell) * len + col] = if cell == 0 {
                    f64::from(col == stage * width + m)
                } else {
                    d[stage][cell]
                };
            }
        }
    }
    let horizontal = (op.shape()[0] * op.shape()[2]) as f64;
    for stage in 0..s {
        let sum: f64 = g[stage].iter().sum();
        visits.charge(n);
        for face in 0..m {
            visits.charge(1);
            b[stage * width + face] = rhs[stage][face];
        }
        for cell in 1..n {
            visits.charge(1);
            let y = cell / op.shape()[0] % op.shape()[1];
            b[stage * width + m + cell] =
                g[stage][cell] - if y == 0 { sum / horizontal } else { 0.0 };
        }
    }
    for col in 0..len {
        let mut pivot = col;
        for row in col + 1..len {
            visits.charge(2);
            if a[row * len + col].abs() > a[pivot * len + col].abs() {
                pivot = row;
            }
        }
        assert!(
            a[pivot * len + col].abs() > 1e-14,
            "independent dense pivot"
        );
        if pivot != col {
            for j in col..len {
                visits.charge(2);
                a.swap(col * len + j, pivot * len + j);
            }
            visits.charge(2);
            b.swap(col, pivot);
        }
        for row in col + 1..len {
            visits.charge(2);
            let ratio = a[row * len + col] / a[col * len + col];
            for j in col + 1..len {
                visits.charge(3);
                a[row * len + j] -= ratio * a[col * len + j];
            }
            visits.charge(3);
            b[row] -= ratio * b[col];
        }
    }
    for row in (0..len).rev() {
        for col in row + 1..len {
            visits.charge(3);
            b[row] -= a[row * len + col] * b[col];
        }
        visits.charge(3);
        b[row] /= a[row * len + row];
    }
    (0..s)
        .map(|stage| {
            (
                b[stage * width..stage * width + m].to_vec(),
                b[stage * width + m..(stage + 1) * width].to_vec(),
            )
        })
        .collect()
}
#[test]
fn refinement_dense_mixed_rhs_covers_modes_walls_gauge_and_projection() {
    let mut visits = DenseVisits(0, 56_000_000);
    for ny in [1, 2] {
        let op = operator(ny);
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let s = method.stages();
            let m = op.face_count();
            let n = op.cells();
            let dt = 0.01;
            let pairs = (0..s)
                .map(|stage| {
                    let u = (0..m)
                        .map(|i| ((i * 7 + stage * 5) % 19) as f64 / 32.0 - 0.25)
                        .collect();
                    let mut p: Vec<_> = (0..n)
                        .map(|i| ((i * 11 + stage * 3) % 17) as f64 / 16.0)
                        .collect();
                    let gauge = p[0];
                    for v in &mut p {
                        *v -= gauge;
                    }
                    (u, p)
                })
                .collect::<Vec<_>>();
            let (rhs, g) = mixed_action(&op, method, dt, &pairs, &mut visits);
            assert!(g.iter().flatten().any(|v| v.abs() > 0.01));
            for incompatible in [false, true] {
                let mut g = g.clone();
                if incompatible {
                    for values in &mut g {
                        values[0] += 0.125;
                    }
                }
                let reference = dense_mixed(&op, method, dt, &rhs, &g, &mut visits);
                let cost = refine::operations(&op, method).unwrap();
                let mut work = TrackedBudget::new(cost);
                let corrected = spectral::correct(
                    &op,
                    method,
                    &rhs,
                    &g,
                    dt,
                    policy().flow.workspace_values,
                    &mut work,
                    None,
                )
                .unwrap();
                assert!(cost - work.remaining() <= cost);
                let actual = &corrected.solved.pairs;
                for stage in 0..s {
                    assert_eq!(actual[stage].1[0].to_bits(), 0.0_f64.to_bits());
                    for (x, y) in actual[stage]
                        .0
                        .iter()
                        .chain(&actual[stage].1)
                        .zip(reference[stage].0.iter().chain(&reference[stage].1))
                    {
                        visits.charge(2);
                        assert!(
                            (x - y).abs() < 2e-11,
                            "ny={ny} method={method:?} incompatible={incompatible} actual={x} dense={y}"
                        );
                    }
                    let sum: f64 = g[stage].iter().sum();
                    visits.charge(n);
                    assert!((corrected.compatibility_sum[stage][0] - sum).abs() < 2e-12);
                    assert!(corrected.compatibility_sum[stage][1].abs() < 2e-12);
                    assert_eq!(corrected.inverse_horizontal_normalization, 1.0 / 12.0);
                    assert!(corrected.solved.imaginary[stage][0] < 1e-12);
                    assert!(corrected.solved.imaginary[stage][1] < 1e-11);
                }
                let (observed, divergence) = mixed_action(&op, method, dt, actual, &mut visits);
                for stage in 0..s {
                    let sum: f64 = g[stage].iter().sum();
                    visits.charge(n);
                    for face in 0..m {
                        visits.charge(2);
                        assert!((observed[stage][face] - rhs[stage][face]).abs() < 2e-12);
                    }
                    for cell in 0..n {
                        let y = cell / op.shape()[0] % ny;
                        let expected = g[stage][cell] - if y == 0 { sum / 12.0 } else { 0.0 };
                        visits.charge(2);
                        assert!((divergence[stage][cell] - expected).abs() < 2e-12);
                    }
                    if incompatible {
                        assert!(sum.abs() > 0.1);
                        assert!((divergence[stage][0] - g[stage][0]).abs() > 0.005);
                    }
                }
            }
        }
    }
}
#[derive(Default)]
struct RefineAudit {
    raw: usize,
    refined: usize,
    correction: usize,
    cancel_raw: Option<ChannelCancellation3>,
    cancel_correction: Option<ChannelCancellation3>,
    cancel_rhs: Option<ChannelCancellation3>,
    cancel_compatibility: Option<ChannelCancellation3>,
    compatibility: usize,
}
impl step::Capture for RefineAudit {
    fn baseline(&mut self, _: f64, _: f64) {}
    fn solved(
        &mut self,
        trial: step::CapturedTrial,
        _: &ChannelForcing3<'_>,
        _: &[(Vec<f64>, Vec<f64>)],
    ) {
        match trial {
            step::CapturedTrial::Raw(_) => self.raw += 1,
            step::CapturedTrial::Refined(_) => self.refined += 1,
        }
    }
    fn defect(&mut self, _: usize, _: &[Vec<f64>], _: &[Vec<f64>], _: [f64; 2], _: [f64; 2]) {
        if let Some(c) = &self.cancel_rhs {
            c.cancel();
        }
    }
    fn compatibility(&mut self, _: usize, _: [[f64; 2]; 2], _: [[f64; 2]; 2], _: f64) {
        self.compatibility += 1;
        if let Some(c) = &self.cancel_compatibility {
            c.cancel();
        }
    }
    fn refinement(&mut self, _: step::CapturedRefinement, _: &ChannelTransportRefinement3) {}
    fn correction(&mut self, _: usize, _: &[(Vec<f64>, Vec<f64>)]) {
        self.correction += 1;
        if let Some(c) = &self.cancel_correction {
            c.cancel();
        }
    }
    fn measured(&mut self, sample: step::CapturedMeasurement<'_>) {
        if matches!(sample.trial, step::CapturedTrial::Raw(_))
            && !sample.converged
            && sample.actual > 0.5 * sample.previous_residual
            && let Some(c) = &self.cancel_raw
        {
            c.cancel();
        }
    }
}
#[test]
fn refinement_fixed_one_cancellation_and_strict_gate_preserve_source() {
    let op = operator(3);
    for phase in 0..5 {
        let mut state = op
            .state(solenoidal(&op), vec![0.0; op.cells()], 0.0)
            .unwrap();
        let before = snapshot(&state);
        let mut limits = policy();
        limits.flow.momentum = 0.0;
        let cancel = ChannelCancellation3::default();
        let mut audit = RefineAudit {
            cancel_raw: if phase == 1 {
                Some(cancel.clone())
            } else {
                None
            },
            cancel_correction: if phase == 2 {
                Some(cancel.clone())
            } else {
                None
            },
            cancel_rhs: if phase == 3 {
                Some(cancel.clone())
            } else {
                None
            },
            cancel_compatibility: if phase == 4 {
                Some(cancel.clone())
            } else {
                None
            },
            ..RefineAudit::default()
        };
        let mut work = TrackedBudget::with_cancellation(
            op.transport_cost(ChannelMethod3::RadauIIA, 12)
                .unwrap()
                .worst_case_operations,
            cancel,
        );
        let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
        let outcome = state.prepare_centered_captured(
            ChannelForcing3::RadauIIA {
                one_third: f(),
                endpoint: f(),
            },
            1.0 / 128.0,
            limits,
            &mut work,
            &mut audit,
        );
        match phase {
            0 => {
                assert!(matches!(outcome, Err(Error::Noncontraction { .. })));
                assert_eq!(audit.correction, 1);
                assert_eq!(audit.refined, 1);
            }
            1 => {
                assert!(matches!(
                    outcome,
                    Err(Error::Flow(ChannelError3::Cancelled))
                ));
                assert_eq!(audit.correction, 0);
            }
            2 => {
                assert!(matches!(
                    outcome,
                    Err(Error::Flow(ChannelError3::Cancelled))
                ));
                assert_eq!(audit.correction, 1);
                assert_eq!(audit.refined, 0);
            }
            3 => {
                assert!(matches!(
                    outcome,
                    Err(Error::Flow(ChannelError3::Cancelled))
                ));
                assert_eq!(audit.correction, 0);
                assert_eq!(audit.refined, 0);
            }
            _ => {
                assert!(matches!(
                    outcome,
                    Err(Error::Flow(ChannelError3::Cancelled))
                ));
                assert_eq!(audit.compatibility, 1);
                assert_eq!(audit.correction, 0);
                assert_eq!(audit.refined, 0);
            }
        }
        assert_eq!(snapshot(&state), before);
    }
    let op = operator(2);
    let method = ChannelMethod3::RadauIIA;
    let rhs = vec![vec![0.0; op.face_count()]; 2];
    let g = vec![vec![0.0; op.cells()]; 2];
    for (limit, credits) in [(0, 1_000_000), (1_000_000, 1)] {
        let mut work = TrackedBudget::new(credits);
        let result = spectral::correct(&op, method, &rhs, &g, 0.01, limit, &mut work, None);
        if limit == 0 {
            assert!(matches!(result, Err(ChannelError3::Storage { .. })));
            assert_eq!(work.remaining(), credits);
        } else {
            assert!(matches!(result, Err(ChannelError3::Work)));
            assert_eq!(work.remaining(), 0);
        }
    }
}

#[test]
fn refinement_defect_preserves_original_source_force_pressure_and_time_scaling() {
    let mut visits = DenseVisits(0, 100_000);
    for ny in [1, 2] {
        let op = operator(ny);
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let s = method.stages();
            let (scale, coefficients) = match method {
                ChannelMethod3::BackwardEuler => (1.0, [1.0, 0.0]),
                ChannelMethod3::RadauIIA => (2.0, [4.0, -4.0]),
            };
            let m = op.face_count();
            let n = op.cells();
            let source: Vec<_> = (0..m)
                .map(|i| ((i * 3) % 13) as f64 / 32.0 - 0.125)
                .collect();
            let pairs: Vec<_> = (0..s)
                .map(|stage| {
                    let u = (0..m)
                        .map(|i| ((i * 5 + stage) % 17) as f64 / 64.0 - 0.125)
                        .collect();
                    let mut p: Vec<_> = (0..n)
                        .map(|i| ((i * 11 + 2 * stage) % 19) as f64 / 32.0)
                        .collect();
                    let gauge = p[0];
                    for v in &mut p {
                        *v -= gauge;
                    }
                    (u, p)
                })
                .collect();
            let f = |stage: usize| {
                op.acceleration(
                    (0..m)
                        .map(|i| ((i * 7 + 3 * stage) % 23) as f64 / 64.0 - 0.0625)
                        .collect(),
                )
                .unwrap()
            };
            let effective = if s == 1 {
                ChannelForcing3::BackwardEuler(f(0))
            } else {
                ChannelForcing3::RadauIIA {
                    one_third: f(0),
                    endpoint: f(1),
                }
            };
            for dt in [0.01, 1.0 / 768.0] {
                let (h, d) = mixed_action(&op, method, dt, &pairs, &mut visits);
                let mut work = TrackedBudget::new((s * (2 * m + n)) as u64);
                let observed =
                    refine::defect(&op, &source, &pairs, &effective, dt, &mut work).unwrap();
                assert_eq!(work.remaining(), 0);
                for stage in 0..s {
                    for face in 0..m {
                        visits.charge(6);
                        let expected = h[stage][face]
                            - coefficients[stage] * source[face]
                            - scale * dt * effective.at(stage).unwrap().values[face];
                        assert!((observed.momentum[stage][face] + expected).abs() < 2e-14);
                        assert!((observed.momentum[stage][face] / (scale * dt)).is_finite());
                    }
                    for (cell, &divergence) in d[stage][..n].iter().enumerate() {
                        visits.charge(2);
                        assert!((observed.divergence[stage][cell] + divergence).abs() < 1e-14);
                    }
                }
            }
        }
    }
    assert_eq!(refine::imaginary_bound(1.0, 0.0).unwrap(), 1.0);
    assert_eq!(refine::imaginary_bound(0.0, 0.0).unwrap().to_bits(), 0);
    assert_eq!(
        refine::imaginary_bound(1.0, 2.0_f64.powi(-54)).unwrap(),
        1.0_f64.next_up()
    );
    assert_eq!(
        refine::imaginary_bound(2.0_f64.powi(-54), 1.0).unwrap(),
        1.0_f64.next_up()
    );
    assert_eq!(
        refine::imaginary_bound(f64::from_bits(1), f64::from_bits(1))
            .unwrap()
            .to_bits(),
        2
    );
    assert!(refine::imaginary_bound(f64::MAX, f64::from_bits(1)).is_err());
    assert!(refine::imaginary_bound(f64::MAX, f64::MAX).is_err());
}

use super::*;

#[path = "reference.rs"]
pub(super) mod reference;

// Frozen before the first reference run. All use h=rho=g=1, mu=.1,
// gamma=.2,k0=.7 and the same absolute interval [0,2] seconds.
const HEIGHT_TARGET: f64 = 0.005;
const PHASE_TARGET: f64 = 0.005;
const DAMPING_TARGET: f64 = 0.01;
const VELOCITY_TARGET: f64 = 0.01;
const STRESS_TARGET: f64 = 0.05;
const PHASE_FLOOR: f64 = 1e-5;
// Fixed after the separate pressure degree/time sensitivity runs. These are
// empirical limits for this history and sampling grid, not error enclosures.
const PRESSURE_TARGET: f64 = 0.01;
const NORMAL_STRESS_TARGET: f64 = 0.01;
const JOINT_TARGETS: [f64; 10] = [
    HEIGHT_TARGET,
    HEIGHT_TARGET,
    HEIGHT_TARGET,
    VELOCITY_TARGET,
    VELOCITY_TARGET,
    VELOCITY_TARGET,
    PRESSURE_TARGET,
    STRESS_TARGET,
    STRESS_TARGET,
    NORMAL_STRESS_TARGET,
];

#[derive(Clone, Copy, Debug, Default)]
struct Metrics {
    height: Phase,
    velocity: [[f64; 2]; 2],
    stress: [[f64; 2]; 2],
}

#[derive(Default)]
struct Trajectory {
    modal: Vec<[Metrics; MODES]>,
    fields: Vec<reference::Field>,
    boundary_residual: Vec<[f64; 3]>,
    applied_traction: Vec<[f64; 3]>,
}

fn physical_queries(
    mut visit: impl FnMut([f64; 2], [navier::free_surface::phase::TurnCoordinate; 2], f64),
) {
    use navier::free_surface::phase::TurnCoordinate;
    for depth in [0.0, 0.25, 0.5, 1.0] {
        for x in 0..8 {
            for y in 0..8 {
                visit(
                    [x as f64 / 8.0, y as f64 / 8.0],
                    [
                        TurnCoordinate::from_word(x << 61),
                        TurnCoordinate::from_word(y << 61),
                    ],
                    depth,
                );
            }
        }
    }
}

fn pulse(t: f64, mode: usize) -> Traction {
    if t == 0.0 || t == 2.0 {
        return Traction::ZERO;
    }
    let envelope = (0.5 * std::f64::consts::PI * t).sin().powi(2) / (mode + 1) as f64;
    let n = WAVES[mode];
    let scale = (f64::from(n[0] * n[0] + n[1] * n[1])).sqrt();
    let mut load = Traction {
        normal: [0.02 * envelope, -0.01 * envelope],
        shear: [[0.0; 2]; 2],
    };
    // Both longitudinal and transverse shear, in both real phases.
    for p in 0..2 {
        let longitudinal = [0.003, 0.004][p] * envelope;
        let transverse = [-0.004, 0.002][p] * envelope;
        load.shear[0][p] = (f64::from(n[0]) * longitudinal - f64::from(n[1]) * transverse) / scale;
        load.shear[1][p] = (f64::from(n[1]) * longitudinal + f64::from(n[0]) * transverse) / scale;
    }
    load
}
fn loads(t: f64, damping: bool) -> Loads {
    if damping {
        return [Traction::ZERO; MODES];
    }
    // One fixed piecewise-affine original force on 1/32-second cells.
    let cell = (t * 32.0).floor().min(63.0);
    let fraction = t * 32.0 - cell;
    let mut out = [Traction::ZERO; MODES];
    for (m, value) in out.iter_mut().enumerate() {
        let a = pulse(cell / 32.0, m);
        let b = pulse((cell + 1.0) / 32.0, m);
        for p in 0..2 {
            value.normal[p] = (1.0 - fraction) * a.normal[p] + fraction * b.normal[p];
            for j in 0..2 {
                value.shear[j][p] = (1.0 - fraction) * a.shear[j][p] + fraction * b.shear[j][p];
            }
        }
    }
    out
}
fn native(order: usize, steps_per_second: usize, damping: bool) -> Trajectory {
    let profile = if order == 2 {
        VerticalOrder::STARTING
    } else {
        VerticalOrder::new(order, order).unwrap()
    };
    let op = Operator::new(parameters(), profile).unwrap();
    let mut initial = [ModeCoefficients::ZERO; MODES];
    if damping {
        for (m, value) in initial.iter_mut().enumerate() {
            value.height = [0.01 / (m + 1) as f64, 0.004 / (m + 1) as f64];
        }
    }
    let mut state = op.state(initial, 0.0).unwrap();
    let mut out = Trajectory::default();
    for step in 0..2 * steps_per_second {
        let t = step as f64 / steps_per_second as f64;
        let dt = 1.0 / steps_per_second as f64;
        let cell = op
            .traction_cell(t, dt, loads(t, damping), loads(t + dt, damping))
            .unwrap();
        let receipt = state
            .prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
            .unwrap()
            .commit();
        if [
            steps_per_second / 4,
            steps_per_second / 2,
            steps_per_second,
            2 * steps_per_second,
        ]
        .contains(&(step + 1))
        {
            let mut snapshot = [Metrics::default(); MODES];
            for m in 0..MODES {
                let mut isolated = [ModeCoefficients::ZERO; MODES];
                isolated[m] = state.values()[m];
                let zero = navier::free_surface::phase::TurnCoordinate::from_word(0);
                let quarter = navier::free_surface::phase::TurnCoordinate::from_word(1 << 62);
                let eighth = navier::free_surface::phase::TurnCoordinate::from_word(1 << 61);
                let point = if WAVES[m][0] == 1 {
                    [quarter, zero]
                } else {
                    [zero, eighth]
                };
                let cosine = op.readout(&isolated, [zero, zero], 1.0).unwrap();
                let sine = op.readout(&isolated, point, 1.0).unwrap();
                snapshot[m].height = state.values()[m].height;
                for j in 0..2 {
                    snapshot[m].velocity[j] = [
                        cosine.velocity[j] / 2.0_f64.sqrt(),
                        sine.velocity[j] / 2.0_f64.sqrt(),
                    ];
                    snapshot[m].stress[j] = [
                        cosine.tangential_viscous_stress[j] / 2.0_f64.sqrt(),
                        sine.tangential_viscous_stress[j] / 2.0_f64.sqrt(),
                    ];
                }
            }
            out.modal.push(snapshot);
            physical_queries(|_, point, depth| {
                let read = receipt.bulk_readout(1.0, point, depth).unwrap();
                out.fields.push(reference::Field {
                    height: read.spatial.height,
                    gradient: read.spatial.gradient,
                    velocity: read.spatial.velocity,
                    pressure: read.dynamic_pressure,
                    shear: read.spatial.tangential_viscous_stress,
                    normal: read.normal_traction,
                });
                if depth == 1.0 {
                    let surface = receipt.surface_load_readout(1.0, point).unwrap();
                    out.boundary_residual.push(surface.traction_residual);
                    out.applied_traction.push(surface.applied_traction);
                }
            });
        }
    }
    out
}
fn independent(order: usize, steps_per_second: usize, damping: bool) -> Trajectory {
    let mut solvers: Vec<_> = (0..MODES)
        .map(|m| reference::Reference::new(parameters(), m, order, 1.0 / steps_per_second as f64))
        .collect();
    assert!(solvers.iter().all(reference::Reference::generator_finite));
    if damping {
        for (m, s) in solvers.iter_mut().enumerate() {
            s.values[0][2 * order] = 0.01 / (m + 1) as f64;
            s.values[1][2 * order] = 0.004 / (m + 1) as f64;
        }
    }
    let mut out = Trajectory::default();
    for step in 0..2 * steps_per_second {
        let t = step as f64 / steps_per_second as f64;
        let dt = 1.0 / steps_per_second as f64;
        let a = loads(t, damping);
        let b = loads(t + dt, damping);
        for m in 0..MODES {
            solvers[m].advance(a[m], b[m]);
        }
        if [
            steps_per_second / 4,
            steps_per_second / 2,
            steps_per_second,
            2 * steps_per_second,
        ]
        .contains(&(step + 1))
        {
            let mut snapshot = [Metrics::default(); MODES];
            for m in 0..MODES {
                snapshot[m] = Metrics {
                    height: solvers[m].height(),
                    velocity: solvers[m].shear_velocity(),
                    stress: solvers[m].shear_stress(),
                };
            }
            out.modal.push(snapshot);
            let [_, rho, _, g, gamma, k0] = parameters().values();
            physical_queries(|turns, _, depth| {
                let mut field = reference::Field::default();
                let mut restoring = 0.0;
                let mut applied = [0.0; 3];
                for m in 0..MODES {
                    let mode_field = solvers[m].readout(1.0, turns, depth);
                    field.accumulate(mode_field);
                    let square = k0 * k0 * f64::from(WAVES[m][0].pow(2) + WAVES[m][1].pow(2));
                    restoring += (rho * g + gamma * square) * mode_field.height;
                    let angle = 2.0
                        * std::f64::consts::PI
                        * (f64::from(WAVES[m][0]) * turns[0] + f64::from(WAVES[m][1]) * turns[1]);
                    let phase = [2.0_f64.sqrt() * angle.cos(), 2.0_f64.sqrt() * angle.sin()];
                    for (p, &component) in phase.iter().enumerate() {
                        applied[0] += component * b[m].shear[0][p];
                        applied[1] += component * b[m].shear[1][p];
                        applied[2] += component * b[m].normal[p];
                    }
                }
                out.fields.push(field);
                if depth == 1.0 {
                    out.boundary_residual.push([
                        field.shear[0] - applied[0],
                        field.shear[1] - applied[1],
                        field.normal + restoring - applied[2],
                    ]);
                    out.applied_traction.push(applied);
                }
            });
        }
    }
    out
}
#[derive(Clone, Copy, Debug, Default)]
struct Errors {
    height: f64,
    phase: f64,
    velocity: f64,
    stress: f64,
    phase_samples: usize,
    phase_unavailable: usize,
    stress_endpoint_absolute: f64,
}
fn norm(v: impl IntoIterator<Item = f64>) -> f64 {
    v.into_iter().map(|x| x * x).sum::<f64>().sqrt()
}
fn compare(actual: &Trajectory, reference: &Trajectory) -> Errors {
    let actual = &actual.modal;
    let reference = &reference.modal;
    let mut e = Errors::default();
    let peak: [f64; MODES] = std::array::from_fn(|m| {
        reference
            .iter()
            .map(|b| norm(b[m].stress.into_iter().flatten()))
            .fold(0.0_f64, f64::max)
    });
    assert!(peak.iter().all(|v| v.is_finite()));
    for (a, b) in actual.iter().zip(reference) {
        for m in 0..MODES {
            let amplitude = norm(b[m].height);
            assert!(amplitude > 0.0);
            e.height = e
                .height
                .max((norm(a[m].height) - amplitude).abs() / amplitude);
            let dot = a[m].height[0] * b[m].height[0] + a[m].height[1] * b[m].height[1];
            let cross = a[m].height[1] * b[m].height[0] - a[m].height[0] * b[m].height[1];
            if amplitude > PHASE_FLOOR {
                assert!(
                    norm(a[m].height) > PHASE_FLOOR,
                    "candidate phase lost admission"
                );
                e.phase = e.phase.max(cross.atan2(dot).abs());
                e.phase_samples += 1;
            } else {
                e.phase_unavailable += 1;
            }
            let velocity_error = norm(
                (0..2).flat_map(|j| (0..2).map(move |p| a[m].velocity[j][p] - b[m].velocity[j][p])),
            );
            let stress_error = norm(
                (0..2).flat_map(|j| (0..2).map(move |p| a[m].stress[j][p] - b[m].stress[j][p])),
            );
            e.velocity = e
                .velocity
                .max(velocity_error / norm(b[m].velocity.into_iter().flatten()).max(1e-12));
            e.stress = e.stress.max(if peak[m] > 0.0 {
                stress_error / peak[m]
            } else if stress_error == 0.0 {
                0.0
            } else {
                f64::INFINITY
            });
        }
    }
    if let (Some(a), Some(b)) = (actual.last(), reference.last()) {
        for m in 0..MODES {
            e.stress_endpoint_absolute = e.stress_endpoint_absolute.max(norm(
                (0..2).flat_map(|j| (0..2).map(move |p| a[m].stress[j][p] - b[m].stress[j][p])),
            ));
        }
    }
    assert!(e.phase_samples > 0);
    e
}

#[derive(Clone, Copy, Debug, Default)]
struct JointErrors {
    /// Peak absolute error divided by each reference channel's peak magnitude:
    /// height, slope x/y, velocity x/y/z, pressure, shear x/y, normal stress.
    relative_peak: [f64; 10],
    absolute_peak: [f64; 10],
}

fn joint_compare(actual: &Trajectory, reference: &Trajectory) -> JointErrors {
    assert_eq!(actual.fields.len(), reference.fields.len());
    let mut scale = [0.0_f64; 10];
    let mut errors = JointErrors::default();
    for (a, b) in actual.fields.iter().zip(&reference.fields) {
        let a = a.components();
        let b = b.components();
        for j in 0..10 {
            assert!(a[j].is_finite() && b[j].is_finite());
            scale[j] = scale[j].max(b[j].abs());
            errors.absolute_peak[j] = errors.absolute_peak[j].max((a[j] - b[j]).abs());
        }
    }
    for (j, &scale) in scale.iter().enumerate() {
        errors.relative_peak[j] = if scale > 0.0 {
            errors.absolute_peak[j] / scale
        } else if errors.absolute_peak[j] == 0.0 {
            0.0
        } else {
            f64::INFINITY
        };
    }
    errors
}

fn assert_joint_limits(errors: JointErrors, fraction: f64) {
    for (channel, target) in JOINT_TARGETS.into_iter().enumerate() {
        assert!(
            errors.relative_peak[channel] < fraction * target,
            "joint channel {channel}: {} exceeds limit {}",
            errors.relative_peak[channel],
            fraction * target,
        );
    }
}

fn boundary_relative_peak(trajectory: &Trajectory) -> [f64; 3] {
    let mut scale = [0.0_f64; 3];
    let mut residual = [0.0_f64; 3];
    for (applied, defect) in trajectory
        .applied_traction
        .iter()
        .zip(&trajectory.boundary_residual)
    {
        for j in 0..3 {
            scale[j] = scale[j].max(applied[j].abs());
            residual[j] = residual[j].max(defect[j].abs());
        }
    }
    std::array::from_fn(|j| {
        if scale[j] > 0.0 {
            residual[j] / scale[j]
        } else {
            residual[j]
        }
    })
}

#[test]
fn exact_zero_stress_branch_and_pulse_endpoints_are_explicit() {
    for mode in 0..MODES {
        assert_eq!(pulse(0.0, mode), Traction::ZERO);
        assert_eq!(pulse(2.0, mode), Traction::ZERO);
        let mut reference = reference::Reference::new(parameters(), mode, 12, 1.0 / 1024.0);
        reference.advance(Traction::ZERO, Traction::ZERO);
        assert_eq!(reference.shear_stress(), [[0.0; 2]; 2]);
    }
    let op = operator(8);
    let read = op
        .readout(
            &[ModeCoefficients::ZERO; MODES],
            [navier::free_surface::phase::TurnCoordinate::from_word(0); 2],
            1.0,
        )
        .unwrap();
    assert_eq!(read.tangential_viscous_stress, [0.0; 2]);
}

#[test]
fn fixed_physical_targets_against_independent_higher_degree_reference() {
    let reference = independent(12, 1024, false);
    let degree_reference = independent(10, 1024, false);
    let time_reference = independent(12, 2048, false);
    let degree = compare(&degree_reference, &reference);
    let time = compare(&time_reference, &reference);
    eprintln!("reference degree10/12={degree:?}; reference dt1/1024s vs1/2048s={time:?}");
    assert_eq!(reference.fields.len(), 4 * 4 * 64);
    eprintln!(
        "joint reference degree10/12={:?}; dt1/1024s vs1/2048s={:?}; boundary={:?}",
        joint_compare(&degree_reference, &reference),
        joint_compare(&time_reference, &reference),
        boundary_relative_peak(&reference),
    );
    // Pressure differentiates the vertical field one order beyond shear.
    // Keep its reference degree/time controls separate from the original metrics.
    let pressure_reference = independent(14, 1024, false);
    let pressure_time_reference = independent(14, 2048, false);
    let pressure_degree = joint_compare(&reference, &pressure_reference);
    let pressure_time = joint_compare(&pressure_time_reference, &pressure_reference);
    eprintln!(
        "joint pressure reference degree12/14={:?}; degree14 dt1/1024s vs1/2048s={:?}; boundary={:?}",
        pressure_degree,
        pressure_time,
        boundary_relative_peak(&pressure_reference),
    );
    for sensitivity in [pressure_degree, pressure_time] {
        assert_joint_limits(sensitivity, 0.1);
    }
    for e in [degree, time] {
        assert!(e.height < HEIGHT_TARGET / 10.0);
        assert!(e.phase < PHASE_TARGET / 10.0);
        assert!(e.velocity < VELOCITY_TARGET / 10.0);
        assert!(e.stress < STRESS_TARGET / 10.0);
    }
    let mut enriched = Errors::default();
    let mut starting = Errors::default();
    for order in [2, 4, 6, 8] {
        let trajectory = native(order, 128, false);
        let errors = compare(&trajectory, &reference);
        let joint = joint_compare(&trajectory, &pressure_reference);
        eprintln!("native order{order} dt1/128={errors:?}");
        eprintln!(
            "joint native order{order} dt1/128={:?}; boundary={:?}",
            joint,
            boundary_relative_peak(&trajectory),
        );
        if order == 2 {
            starting = errors;
        }
        if order == 8 {
            enriched = errors;
            assert_joint_limits(joint, 1.0);
        }
    }
    assert!(
        starting.height > HEIGHT_TARGET
            || starting.velocity > VELOCITY_TARGET
            || starting.stress > STRESS_TARGET,
        "starting profile unexpectedly meets every target; retain measured result"
    );
    assert!(enriched.height < HEIGHT_TARGET);
    assert!(enriched.phase < PHASE_TARGET);
    assert!(enriched.velocity < VELOCITY_TARGET);
    assert!(enriched.stress < STRESS_TARGET);
    let fine_trajectory = native(8, 256, false);
    let finer = compare(&fine_trajectory, &reference);
    let fine_joint = joint_compare(&fine_trajectory, &pressure_reference);
    eprintln!("native order8 dt1/256={finer:?}");
    eprintln!(
        "joint native order8 dt1/256={:?}; boundary={:?}",
        fine_joint,
        boundary_relative_peak(&fine_trajectory),
    );
    assert!(finer.height < HEIGHT_TARGET);
    assert!(finer.phase < PHASE_TARGET);
    assert!(finer.velocity < VELOCITY_TARGET);
    assert!(finer.stress < STRESS_TARGET);
    assert_joint_limits(fine_joint, 1.0);
    let damping_reference = independent(12, 1024, true);
    let damping_degree = compare(&independent(10, 1024, true), &damping_reference);
    let damping_time = compare(&independent(12, 2048, true), &damping_reference);
    let damping = compare(&native(8, 128, true), &damping_reference);
    eprintln!(
        "damping degree10/12={damping_degree:?}; dt1/1024s vs1/2048s={damping_time:?}; native={damping:?}"
    );
    assert!(damping_degree.height < DAMPING_TARGET / 10.0);
    assert!(damping_time.height < DAMPING_TARGET / 10.0);
    assert!(damping.height < DAMPING_TARGET);
}

#[test]
fn bounded_enrichment_keeps_trace_meanings_and_temporal_convergence() {
    for order in [2, 4, 6, 8] {
        let op = operator(order);
        for i in 2..order {
            let mut values = [ModeCoefficients::ZERO; MODES];
            values[0].poloidal[i][0] = 1.0;
            let read = op
                .readout(
                    &values,
                    [navier::free_surface::phase::TurnCoordinate::from_word(0); 2],
                    1.0,
                )
                .unwrap();
            close(read.velocity[2], 0.0, 1e-8);
            close(read.velocity[0], 0.0, 1e-8);
        }
    }
    // A fixed-horizon comparison; a separate higher-degree reference is added
    // below rather than treating timestep refinement as vertical convergence.
    fn run(steps: usize) -> Phase {
        let op = operator(6);
        let mut s = op.rest(0.0).unwrap();
        let mut f = [Traction::ZERO; MODES];
        f[0].normal = [0.01, 0.02];
        for i in 0..steps {
            let cell = op
                .traction_cell(i as f64 / steps as f64, 1.0 / steps as f64, f, f)
                .unwrap();
            s.prepare(&cell, Method::RadauIIA, Limits::default(), &mut budget())
                .unwrap()
                .commit();
        }
        s.values()[0].height
    }
    let coarse = run(16);
    let medium = run(32);
    let fine = run(64);
    assert!((medium[0] - fine[0]).abs() < (coarse[0] - medium[0]).abs() / 4.0);
}

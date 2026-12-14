use super::*;
use coordinates::Grid;
use resources::{Harness, Native};

fn measurement(
    op: &ChannelStokes3,
    u: &[f64],
    p: &[f64],
    f: &[f64],
    dt: f64,
) -> ChannelTransportDiagnostics3 {
    let mut native = Native::new(resources::assessment(op.shape(), 1));
    let u = op.velocity(u.to_vec()).unwrap();
    let p = op.pressure(p.to_vec()).unwrap();
    let f = op.acceleration(f.to_vec()).unwrap();
    let d = op
        .measure_centered_backward_euler(
            &u,
            &u,
            &p,
            &f,
            dt,
            policy(op, 1e-11).flow.workspace_values,
            &mut native.budget,
        )
        .unwrap();
    native.finish("arbitrary-measurement");
    d
}
#[test]
fn coordinate_stencil_covers_nine_pairs_periodic_seams_and_distinct_cuts() {
    let mut h = Harness::small();
    for ny in [1, 2, 3, 5] {
        let op = operator([3, ny, 4], [3.0, ny as f64 / 2.0, 4.0 / 3.0], 0.25);
        let g = Grid::new(&op);
        assert_eq!(g.inv, [1.0, 2.0, 3.0]);
        let u = (0..g.m)
            .map(|k| ((k * 17 + 3) % 19) as f64 / 8.0 - 1.0)
            .collect::<Vec<_>>();
        let (c, dual, cut) = g.convection(&u, &mut h);
        let div = g.divergence(&u, &mut h);
        let lap = g.dyadic_viscous(&u, &mut h);
        let forcing = lap.iter().map(|v| -v).collect::<Vec<_>>();
        let d = measurement(&op, &u, &h.zeros(g.n), &forcing, 0.125);
        let mut pairing = 0.0;
        let mut qwork = 0.0;
        let mut momentum = [0.0; 3];
        g.each(|k, a, q| {
            h.rows(1);
            assert_eq!(dual[k], g.inherited(&div, a, q));
            assert_eq!(d.stages()[0].momentum_residual()[k], c[k]);
            pairing += u[k] * c[k];
            qwork += 0.5 * dual[k] * u[k] * u[k];
            momentum[a] += g.volume * c[k];
        });
        assert_eq!(pairing, qwork);
        for a in 0..3 {
            close(momentum[a] + cut[0][a] + cut[1][a], 0.0, 1e-13);
            for (side, cut) in cut.iter().enumerate() {
                close(d.stages()[0].work.cut_reaction[side][a], cut[a], 1e-13);
            }
        }
        if ny == 1 {
            assert_eq!(cut, [[0.0; 3]; 2]);
        }
    }
    let op = operator([3, 2, 4], [3.0, 1.0, 4.0 / 3.0], 0.25);
    let g = Grid::new(&op);
    let mut u = h.zeros(g.m);
    g.each(|k, a, _| {
        if a == 1 {
            u[k] = 1.0
        }
    });
    let (c, _, cut) = g.convection(&u, &mut h);
    assert!(c.iter().all(|&c| c == 0.0));
    assert!(cut[0][1] > 0.0);
    assert_eq!(cut[0][1], -cut[1][1]);
    let mut poiseuille = h.zeros(g.m);
    g.each(|k, a, [_, y, _]| {
        if a == 0 {
            let yc = (y as f64 + 0.5) / g.inv[1];
            poiseuille[k] = yc * (1.0 - yc);
        }
    });
    assert!(
        g.convection(&poiseuille, &mut h)
            .0
            .iter()
            .all(|&c| c == 0.0)
    );
    eprintln!(
        "HARNESS stencil units={} peak_slots={}",
        h.units, h.peak_slots
    );
}

#[test]
fn dropping_normal_cuts_breaks_the_exact_solenoidal_energy_counterexample() {
    let mut h = Harness::small();
    let op = operator([3; 3], [3.0; 3], 0.25);
    let g = Grid::new(&op);
    let mut u = h.zeros(g.m);
    g.each(|k, a, [x, y, _]| {
        u[k] = match a {
            0 => [-1.0, -1.0, 2.0][y] * [1.0, 2.0, 0.0][x],
            1 => [1.0, 2.0][y] * [1.0, 1.0, -2.0][x],
            2 => 0.0,
            _ => unreachable!(),
        };
    });
    assert_eq!(maximum(&g.divergence(&u, &mut h)), 0.0);
    let (c, d, cut) = g.convection(&u, &mut h);
    assert_eq!(maximum(&d), 0.0);
    assert_eq!(u.iter().zip(&c).map(|(u, c)| u * c).sum::<f64>(), 0.0);
    let mut omitted = c.clone();
    g.each(|k, a, [_, y, _]| {
        if a == 1 {
            let flux = 0.25 * u[k] * u[k];
            if y == 0 {
                omitted[k] += flux;
            }
            if y == 1 {
                omitted[k] -= flux;
            }
        }
    });
    assert_eq!(
        u.iter().zip(&omitted).map(|(u, c)| u * c).sum::<f64>(),
        31.5
    );
    assert_eq!(cut[0][1], 4.5);
    assert_eq!(cut[1][1], -18.0);
    let lap = g.viscous(&u, &mut h);
    let d = measurement(
        &op,
        &u,
        &h.zeros(g.n),
        &lap.iter().map(|v| -v).collect::<Vec<_>>(),
        0.125,
    );
    assert_eq!(d.stages()[0].work.convection_work, 0.0);
    close(d.stages()[0].work.cut_reaction[0][1], 4.5, 0.0);
    close(d.stages()[0].work.cut_reaction[1][1], -18.0, 0.0);
}

type Snapshot = Vec<(Vec<u64>, Vec<u64>, u64, u64, usize, usize)>;
fn snapshot(state: &ChannelState3<'_>) -> Snapshot {
    std::iter::once(state.current())
        .chain(state.previous())
        .map(|f| {
            (
                f.velocity().values().iter().map(|v| v.to_bits()).collect(),
                f.pressure().values().iter().map(|v| v.to_bits()).collect(),
                f.time().to_bits(),
                f.step(),
                f.velocity().values().as_ptr() as usize,
                f.pressure().values().as_ptr() as usize,
            )
        })
        .collect()
}
fn zero(op: &ChannelStokes3) -> ChannelAcceleration3<'_> {
    op.acceleration(vec![0.0; op.face_count()]).unwrap()
}
fn seed<'a>(op: &'a ChannelStokes3, h: &mut Harness) -> ChannelState3<'a> {
    let g = Grid::new(op);
    let mut state = op
        .state(dense::source(g, 0.02, h), h.zeros(g.n), 0.0)
        .unwrap();
    let mut work = Native::new(resources::nonlinear(g.shape, 2, 12));
    state
        .prepare_centered_radau(
            zero(op),
            zero(op),
            1.0 / 128.0,
            policy(op, 1e-11),
            &mut work.budget,
        )
        .unwrap()
        .commit();
    work.finish("seed-history");
    state
}
#[test]
fn centered_prepare_commit_drop_refusals_preserve_full_history_words_and_allocations() {
    let mut h = Harness::small();
    let op = operator([3, 3, 4], [1.5, 2.25, 5.0], 0.25);
    let mut state = seed(&op, &mut h);
    let before = snapshot(&state);
    let bound = resources::nonlinear(op.shape(), 2, 12);
    let mut work = Native::new(bound);
    let prepared = state
        .prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut work.budget,
        )
        .unwrap();
    assert_eq!(prepared.source().time(), 1.0 / 128.0);
    assert_eq!(prepared.candidate().time(), 1.0 / 64.0);
    assert_eq!(
        prepared.receipt().intermediate().unwrap().time(),
        1.0 / 128.0 + (1.0 / 128.0) / 3.0
    );
    drop(prepared);
    assert_eq!(snapshot(&state), before);
    assert!(work.finish("drop-history") > 0);
    for mode in 0..5 {
        let mut l = policy(&op, 1e-11);
        let mut work = Native::new(bound);
        match mode {
            0 => {
                l.flow.workspace_values = op
                    .transport_cost(ChannelMethod3::RadauIIA, 12)
                    .unwrap()
                    .minimum_workspace_values
                    - 1
            }
            1 => l.max_iterations = 0,
            2 => l.max_iterations = 13,
            3 => l.outgoing_cfl = f64::from_bits(0.25_f64.to_bits() + 1),
            4 => l.flow.clock_error = 0.0,
            _ => unreachable!(),
        };
        let err = state
            .prepare_centered_radau(zero(&op), zero(&op), 1.0 / 128.0, l, &mut work.budget)
            .unwrap_err();
        if mode == 0 {
            assert!(matches!(
                err,
                ChannelTransportError3::Flow(ChannelError3::Storage { .. })
            ));
        } else if mode == 4 {
            assert!(matches!(
                err,
                ChannelTransportError3::Flow(ChannelError3::Clock { .. })
            ));
        } else {
            assert!(matches!(err, ChannelTransportError3::Limits));
        }
        assert_eq!(snapshot(&state), before);
        assert_eq!(work.finish("early-refusal"), 0);
    }
    let foreign = operator(op.shape(), op.lengths(), op.viscosity());
    let mut work = Native::new(bound);
    assert!(matches!(
        state.prepare_centered_radau(
            zero(&foreign),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut work.budget
        ),
        Err(ChannelTransportError3::Flow(ChannelError3::Owner))
    ));
    assert_eq!(work.finish("owner-refusal"), 0);
    assert_eq!(snapshot(&state), before);
    let mut l = policy(&op, 1e-11);
    l.max_iterations = 1;
    let mut work = Native::new(bound);
    assert!(matches!(
        state.prepare_centered_radau(zero(&op), zero(&op), 1.0 / 128.0, l, &mut work.budget),
        Err(ChannelTransportError3::Iterations { iterations: 1, .. })
    ));
    assert!(work.finish("exhaustion") > 0);
    assert_eq!(snapshot(&state), before);
    let mut l = policy(&op, 0.0);
    l.flow.momentum = 0.0;
    let mut work = Native::new(bound);
    assert!(matches!(
        state.prepare_centered_radau(zero(&op), zero(&op), 1.0 / 128.0, l, &mut work.budget),
        Err(ChannelTransportError3::Noncontraction { .. })
    ));
    assert!(work.finish("noncontraction") > 0);
    assert_eq!(snapshot(&state), before);
    let cancellation = ChannelCancellation3::default();
    let mut work = Native::new(2 * bound);
    work.budget = ChannelBudget3::with_cancellation(2 * bound, cancellation.clone());
    drop(
        state
            .prepare_centered_radau(
                zero(&op),
                zero(&op),
                1.0 / 128.0,
                policy(&op, 1e-11),
                &mut work.budget,
            )
            .unwrap(),
    );
    let remaining = work.budget.remaining();
    cancellation.cancel();
    assert!(matches!(
        state.prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut work.budget
        ),
        Err(ChannelTransportError3::Flow(ChannelError3::Cancelled))
    ));
    assert_eq!(work.budget.remaining(), remaining);
    assert!(work.finish("cancellation-after-spend") > 0);
    assert_eq!(snapshot(&state), before);
    let mut work = Native::new(bound);
    let outcome = state
        .prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut work.budget,
        )
        .unwrap()
        .commit();
    assert_eq!(outcome.retired.unwrap().time(), 0.0);
    assert_eq!(state.current().time(), 1.0 / 64.0);
    assert_eq!(state.previous().unwrap().time(), 1.0 / 128.0);
    work.finish("commit-history");
}

pub(super) struct ResidualFixture<'a> {
    pub label: &'static str,
    pub grid: Grid,
    pub method: ChannelMethod3,
    pub source: &'a [f64],
    pub pairs: &'a [(&'a [f64], &'a [f64])],
    pub forces: &'a [&'a [f64]],
    pub dt: f64,
    pub exact_observer: bool,
    pub native_summary: Option<String>,
}
#[test]
fn original_residual_detects_stale_convection_wrong_pressure_missing_wall_and_corrupt_first_stage()
{
    let mut h = Harness::small();
    original_residual_controls(&mut h, |_, _| {});
}
pub(super) fn original_residual_controls(
    h: &mut Harness,
    mut capture: impl FnMut(ResidualFixture<'_>, &mut Harness),
) {
    let op = operator([3, 3, 4], [1.5, 2.25, 5.0], 0.25);
    let g = Grid::new(&op);
    let old = dense::source(g, 0.02, h);
    let dt = 1.0 / 128.0;
    let forcing = [h.zeros(g.m), h.zeros(g.m)];
    let (c, _, _) = g.convection(&old, h);
    let effective = c.iter().map(|v| -v).collect::<Vec<_>>();
    let mut state = op.state(old.clone(), h.zeros(g.n), 0.0).unwrap();
    let mut native = Native::new(resources::linear(g.shape, 2));
    capture(
        ResidualFixture {
            label: "original_nonlinear_inputs",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[],
            forces: &[&forcing[0], &forcing[1]],
            dt,
            exact_observer: false,
            native_summary: None,
        },
        h,
    );
    capture(
        ResidualFixture {
            label: "generator_linear_inputs",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[],
            forces: &[&effective, &effective],
            dt,
            exact_observer: false,
            native_summary: None,
        },
        h,
    );
    let lagged = state
        .prepare_radau(
            op.acceleration(effective.clone()).unwrap(),
            op.acceleration(effective.clone()).unwrap(),
            dt,
            policy(&op, 1e-11).flow,
            &mut native.budget,
        )
        .unwrap();
    assert!(
        lagged
            .receipt()
            .diagnostics()
            .stages()
            .iter()
            .all(|s| s.maximum_momentum() < 1e-11)
    );
    let first = lagged.receipt().intermediate().unwrap();
    let last = lagged.candidate();
    let pairs = [
        (first.velocity().values(), first.pressure().values()),
        (last.velocity().values(), last.pressure().values()),
    ];
    let f = [forcing[0].as_slice(), forcing[1].as_slice()];
    capture(
        ResidualFixture {
            label: "stale_convection",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &pairs,
            forces: &f,
            dt,
            exact_observer: true,
            native_summary: Some(format!(
                "operations={} remaining={} work={:?} stages={:?}",
                lagged.receipt().operations(),
                native.budget.remaining(),
                lagged.receipt().diagnostics().work,
                lagged.receipt().diagnostics().stages()
            )),
        },
        h,
    );
    let own = observer::assess(g, ChannelMethod3::RadauIIA, &old, &pairs, &f, dt, h);
    assert!(own.stages.iter().any(|s| maximum(&s.residual) > 1e-8));
    close(own.work.defect, 0.0, 1e-12);
    let source = op.velocity(old.clone()).unwrap();
    let f0 = zero(&op);
    let f1 = zero(&op);
    let mut native_measure = Native::new(3 * resources::assessment(g.shape, 2));
    let d = op
        .measure_centered_radau(
            &source,
            [
                (first.velocity(), first.pressure()),
                (last.velocity(), last.pressure()),
            ],
            [&f0, &f1],
            dt,
            policy(&op, 1e-11).flow.workspace_values,
            &mut native_measure.budget,
        )
        .unwrap();
    observer::compare(&own, &d, 1e-11);
    let mut corrupt = first.velocity().values().to_vec();
    corrupt[0] += 0.125;
    let corrupt = op.velocity(corrupt).unwrap();
    capture(
        ResidualFixture {
            label: "native_corrupt_velocity",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[(corrupt.values(), first.pressure().values()), pairs[1]],
            forces: &f,
            dt,
            exact_observer: false,
            native_summary: None,
        },
        h,
    );
    let dv = op
        .measure_centered_radau(
            &source,
            [
                (&corrupt, first.pressure()),
                (last.velocity(), last.pressure()),
            ],
            [&f0, &f1],
            dt,
            policy(&op, 1e-11).flow.workspace_values,
            &mut native_measure.budget,
        )
        .unwrap();
    capture(
        ResidualFixture {
            label: "native_corrupt_velocity_result",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[],
            forces: &[],
            dt,
            exact_observer: false,
            native_summary: Some(format!(
                "remaining={} diagnostics={dv:?}",
                native_measure.budget.remaining()
            )),
        },
        h,
    );
    assert!(maximum(dv.stages()[0].momentum_residual()) > 1.0);
    assert!(maximum(dv.stages()[1].momentum_residual()) > 1.0);
    let mut corruptp = first.pressure().values().to_vec();
    corruptp[1] += 0.25;
    let corruptp = op.pressure(corruptp).unwrap();
    capture(
        ResidualFixture {
            label: "native_corrupt_pressure",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[(first.velocity().values(), corruptp.values()), pairs[1]],
            forces: &f,
            dt,
            exact_observer: false,
            native_summary: None,
        },
        h,
    );
    let dp = op
        .measure_centered_radau(
            &source,
            [
                (first.velocity(), &corruptp),
                (last.velocity(), last.pressure()),
            ],
            [&f0, &f1],
            dt,
            policy(&op, 1e-11).flow.workspace_values,
            &mut native_measure.budget,
        )
        .unwrap();
    capture(
        ResidualFixture {
            label: "native_corrupt_pressure_result",
            grid: g,
            method: ChannelMethod3::RadauIIA,
            source: &old,
            pairs: &[],
            forces: &[],
            dt,
            exact_observer: false,
            native_summary: Some(format!(
                "remaining={} diagnostics={dp:?}",
                native_measure.budget.remaining()
            )),
        },
        h,
    );
    assert!(maximum(dp.stages()[0].momentum_residual()) > 0.1);
    assert_eq!(
        dp.stages()[1].momentum_residual(),
        d.stages()[1].momentum_residual()
    );
    native_measure.finish("fresh-corrupt-stages");
    drop(lagged);
    native.finish("once-lagged-linear");
    let op = operator([3, 1, 4], [3.0, 0.5, 4.0], 0.25);
    let g = Grid::new(&op);
    let mut p = h.zeros(g.n);
    p[1] = 1.0;
    let zero_u = h.zeros(g.m);
    let zero_f = h.zeros(g.m);
    capture(
        ResidualFixture {
            label: "native_wrong_pressure",
            grid: g,
            method: ChannelMethod3::BackwardEuler,
            source: &zero_u,
            pairs: &[(&zero_u, &p)],
            forces: &[&zero_f],
            dt,
            exact_observer: false,
            native_summary: None,
        },
        h,
    );
    let d = measurement(&op, &zero_u, &p, &zero_f, dt);
    capture(
        ResidualFixture {
            label: "native_wrong_pressure_result",
            grid: g,
            method: ChannelMethod3::BackwardEuler,
            source: &zero_u,
            pairs: &[],
            forces: &[],
            dt,
            exact_observer: false,
            native_summary: Some(format!(
                "measurement_bound={} diagnostics={d:?}",
                resources::assessment(g.shape, 1)
            )),
        },
        h,
    );
    assert_eq!(d.work.defect, 0.0);
    assert_eq!(d.stages()[0].maximum_divergence(), 0.0);
    assert!(d.stages()[0].maximum_momentum() > 0.1);
    let mut old = h.zeros(g.m);
    g.each(|k, a, _| {
        if a == 0 {
            old[k] = 1.0;
        }
    });
    let mut candidate = old.clone();
    for u in &mut candidate {
        *u /= 1.0 + 2.0 * dt * g.rates[1];
    }
    let zero_p = h.zeros(g.n);
    let zero_f = h.zeros(g.m);
    capture(
        ResidualFixture {
            label: "missing_wall_sink",
            grid: g,
            method: ChannelMethod3::BackwardEuler,
            source: &old,
            pairs: &[(&candidate, &zero_p)],
            forces: &[&zero_f],
            dt,
            exact_observer: true,
            native_summary: None,
        },
        h,
    );
    let own = observer::assess(
        g,
        ChannelMethod3::BackwardEuler,
        &old,
        &[(&candidate, &zero_p)],
        &[&zero_f],
        dt,
        h,
    );
    assert_eq!(maximum(&own.stages[0].divergence), 0.0);
    assert!(maximum(&own.stages[0].residual) > 0.1);
    close(own.work.defect, 0.0, 1e-12);
}

#[test]
fn exact_source_and_candidate_cfl_refusals_keep_history_and_spent_credits() {
    let mut h = Harness::small();
    let op = operator([3, 1, 4], [3.0, 0.5, 4.0 / 3.0], 0.25);
    let g = Grid::new(&op);
    let bound = resources::nonlinear(g.shape, 2, 12);
    let mut u = h.zeros(g.m);
    u[..g.n].fill(0.25);
    u[g.n..].fill(2.0_f64.powi(-57));
    assert_eq!(g.cfl(&u, 1.0, &mut h), 0.25);
    let mut state = op.state(u, h.zeros(g.n), 0.0).unwrap();
    let before = snapshot(&state);
    let mut native = Native::new(bound);
    assert!(matches!(
        state.prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0,
            policy(&op, 1e-11),
            &mut native.budget
        ),
        Err(ChannelTransportError3::Cfl {
            iteration: 0,
            stage: None,
            reading: 0.25,
            ..
        })
    ));
    assert_eq!(snapshot(&state), before);
    assert!(native.finish("source-exact-cfl") > 0);
    let mut state = op.state(h.zeros(g.m), h.zeros(g.n), 0.0).unwrap();
    let before = snapshot(&state);
    for (first, last, stage) in [(30000.0, 0.0, 0), (0.0, 30000.0, 1)] {
        let force = |amplitude| {
            let mut f = vec![0.0; g.m];
            f[..g.n].fill(amplitude);
            op.acceleration(f).unwrap()
        };
        let mut native = Native::new(bound);
        assert!(
            matches!(state.prepare_centered_radau(force(first),force(last),1.0/128.0,
            policy(&op,1e-11),&mut native.budget),Err(ChannelTransportError3::Cfl{iteration:1,stage:Some(i),..})if i==stage)
        );
        assert_eq!(snapshot(&state), before);
        assert!(native.finish("candidate-cfl") > 0);
    }
}

#[test]
fn actual_prime_fft_scratch_refusal_is_late_and_preserves_source_allocations() {
    let mut h = Harness::small();
    let op = operator([37, 2, 3], [2.0, 1.0, 3.0], 0.25);
    let g = Grid::new(&op);
    let mut state = op.state(h.zeros(g.m), h.zeros(g.n), 0.0).unwrap();
    let before = snapshot(&state);
    let cost = op.transport_cost(ChannelMethod3::RadauIIA, 12).unwrap();
    let mut l = policy(&op, 1e-11);
    l.flow.workspace_values = cost.minimum_workspace_values;
    let mut native = Native::new(resources::nonlinear(g.shape, 2, 12));
    let error = state
        .prepare_centered_radau(zero(&op), zero(&op), 1.0 / 128.0, l, &mut native.budget)
        .unwrap_err();
    assert!(
        matches!(error,ChannelTransportError3::Flow(ChannelError3::Storage{requested,limit})if requested>limit&&limit==cost.minimum_workspace_values),
        "{error:?}"
    );
    assert!(native.finish("prime-fft-scratch") > 0);
    assert_eq!(snapshot(&state), before);
}

#[test]
fn centered_count_work_clock_and_source_divergence_refusals_are_bounded() {
    let mut h = Harness::small();
    let op = operator([3, 3, 4], [1.5, 2.25, 5.0], 0.25);
    let g = Grid::new(&op);
    let bound = resources::nonlinear(g.shape, 2, 12);
    let mut state = op.state(h.zeros(g.m), h.zeros(g.n), 0.0).unwrap();
    let before = snapshot(&state);
    let mut native = Native::new(bound - 1);
    assert!(matches!(
        state.prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut native.budget
        ),
        Err(ChannelTransportError3::Flow(
            ChannelError3::WorkAdmission { .. }
        ))
    ));
    assert_eq!(native.finish("work-preflight"), 0);
    assert_eq!(snapshot(&state), before);
    for (source, dt) in [(2.0_f64.powi(53), 1.0), (f64::MAX, f64::MAX)] {
        let mut state = op.state(h.zeros(g.m), h.zeros(g.n), source).unwrap();
        let before = snapshot(&state);
        let mut native = Native::new(bound);
        assert!(matches!(
            state.prepare_centered_radau(
                zero(&op),
                zero(&op),
                dt,
                policy(&op, 1e-11),
                &mut native.budget
            ),
            Err(ChannelTransportError3::Flow(ChannelError3::Time))
        ));
        assert_eq!(native.finish("time-overflow"), 0);
        assert_eq!(snapshot(&state), before);
    }
    let mut u = h.zeros(g.m);
    u[0] = 0.125;
    let mut state = op.state(u, h.zeros(g.n), 0.0).unwrap();
    let before = snapshot(&state);
    let mut native = Native::new(bound);
    assert!(matches!(
        state.prepare_centered_radau(
            zero(&op),
            zero(&op),
            1.0 / 128.0,
            policy(&op, 1e-11),
            &mut native.budget
        ),
        Err(ChannelTransportError3::Flow(ChannelError3::Diagnostic {
            quantity: ChannelQuantity3::SourceDivergence,
            ..
        }))
    ));
    assert!(native.finish("source-divergence") > 0);
    assert_eq!(snapshot(&state), before);
    #[cfg(target_pointer_width = "64")]
    {
        let huge = operator(
            [1 << 52, 1, 1536],
            [(1_u64 << 52) as f64, 1.0, 1536.0],
            0.25,
        );
        assert!(matches!(
            huge.transport_cost(ChannelMethod3::RadauIIA, 12),
            Err(ChannelTransportError3::Flow(ChannelError3::StorageOverflow))
        ));
    }
    assert!(matches!(
        op.pressure(vec![1.0; g.n]),
        Err(ChannelError3::Gauge)
    ));
    assert!(matches!(
        op.velocity(vec![0.0; g.m - 1]),
        Err(ChannelError3::Length { .. })
    ));
}

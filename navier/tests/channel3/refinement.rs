// Fixed-horizon continuum and independent semidiscrete studies live here.
use super::oracle::Coordinates;
use super::*;
use std::{f64::consts::TAU, time::Instant};

const CAMPAIGN_CAP: u64 = 10_000_000_000;
const PROBE_CREDITS: u64 = 114_878_313;
const HORIZON: f64 = 1.0 / 8.0;

fn g(t: f64) -> f64 {
    (-t).exp() * (1.0 + 0.25 * (4.0 * t).sin())
}
fn gd(t: f64) -> f64 {
    (-t).exp() * (-1.0 - 0.25 * (4.0 * t).sin() + (4.0 * t).cos())
}
fn mean(t: f64) -> f64 {
    0.2 + 0.1 * (3.0 * t).sin()
}
fn mean_d(t: f64) -> f64 {
    0.3 * (3.0 * t).cos()
}
fn pressure_time(t: f64) -> f64 {
    (-2.0 * t).exp() * (1.0 + 0.3 * (5.0 * t).sin())
}
fn sinc(t: f64) -> f64 {
    if t == 0.0 { 1.0 } else { t.sin() / t }
}
fn trig(k: f64, i: usize, h: f64, normal: bool) -> (f64, f64) {
    let center = (i as f64 + if normal { 1.0 } else { 0.5 }) * h;
    let factor = if normal { 1.0 } else { sinc(k * h / 2.0) };
    ((k * center).sin() * factor, (k * center).cos() * factor)
}
struct Fields {
    coordinates: Coordinates,
    base: Vec<f64>,
    mean: Vec<f64>,
    lap: Vec<f64>,
    mean_lap: Vec<f64>,
    analytic_lap: Vec<f64>,
    gradient: Vec<f64>,
    analytic_gradient: Vec<f64>,
    pressure: Vec<f64>,
}
impl Fields {
    fn new(op: &ChannelStokes3) -> Self {
        let c = Coordinates::new(op);
        let [nx, ny, nz] = c.shape;
        let [hx, hy, hz] = op.spacing();
        let pi = std::f64::consts::PI;
        let mut base = vec![0.0; c.m];
        let mut mean = vec![0.0; c.m];
        let mut analytic_lap = vec![0.0; c.m];
        let mut analytic_gradient = vec![0.0; c.m];
        c.each(|face, comp, [x, y, z]| {
            let (sx, cx) = trig(1.0, x, hx, comp == 0);
            let (s2x, c2x) = trig(2.0, x, hx, comp == 0);
            let (sz, cz) = trig(1.0, z, hz, comp == 2);
            let (sy, cy) = trig(2.0 * pi, y, hy, comp == 1);
            let q = 0.5 - 0.5 * cy;
            let q1 = pi * sy;
            let q2 = 2.0 * pi * pi * cy;
            let q3 = -4.0 * pi.powi(3) * sy;
            let yc = (y as f64 + 0.5) * hy;
            match comp {
                0 => {
                    base[face] = q1 * sx * sz - q * c2x * sz;
                    analytic_lap[face] = (q3 - 2.0 * q1) * sx * sz - (q2 - 5.0 * q) * c2x * sz;
                    mean[face] = yc * (1.0 - yc) - hy * hy / 12.0;
                    analytic_gradient[face] = -(1.0 + yc) * sx * cz;
                }
                1 => {
                    base[face] = -q * cx * sz;
                    analytic_lap[face] = -(q2 - 2.0 * q) * cx * sz;
                    analytic_gradient[face] = cx * cz;
                }
                2 => {
                    base[face] = 2.0 * q * s2x * cz;
                    analytic_lap[face] = 2.0 * (q2 - 5.0 * q) * s2x * cz;
                    analytic_gradient[face] = -(1.0 + yc) * cx * sz;
                }
                _ => unreachable!(),
            }
        });
        let mut pressure = vec![0.0; c.n];
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    let (_, cx) = trig(1.0, x, hx, false);
                    let (_, cz) = trig(1.0, z, hz, false);
                    pressure[c.cell([x, y, z])] = (1.0 + (y as f64 + 0.5) * hy) * cx * cz;
                }
            }
        }
        let p0 = pressure[0];
        for p in &mut pressure {
            *p -= p0;
        }
        let lap = c.viscous(&base);
        let mean_lap = c.viscous(&mean);
        let gradient = c.gradient(&pressure);
        let d = c.divergence(&base);
        assert!(d.iter().all(|x| x.abs() < 1e-11));
        Self {
            coordinates: c,
            base,
            mean,
            lap,
            mean_lap,
            analytic_lap,
            gradient,
            analytic_gradient,
            pressure,
        }
    }
    fn exact(&self, t: f64) -> (Vec<f64>, Vec<f64>) {
        (
            self.base
                .iter()
                .zip(&self.mean)
                .map(|(u, m)| g(t) * u + mean(t) * m)
                .collect(),
            self.pressure.iter().map(|p| pressure_time(t) * p).collect(),
        )
    }
    fn force(&self, op: &ChannelStokes3, t: f64, continuum: bool) -> Vec<f64> {
        let mut f = vec![0.0; self.coordinates.m];
        self.coordinates.each(|k, comp, _| {
            let diffusion = if continuum {
                -op.viscosity()
                    * (g(t) * self.analytic_lap[k] + if comp == 0 { -2.0 * mean(t) } else { 0.0 })
            } else {
                -g(t) * self.lap[k] - mean(t) * self.mean_lap[k]
            };
            let pressure = pressure_time(t)
                * if continuum {
                    self.analytic_gradient[k]
                } else {
                    self.gradient[k]
                };
            f[k] = gd(t) * self.base[k] + mean_d(t) * self.mean[k] + diffusion + pressure;
        });
        f
    }
    fn shear_error(&self, op: &ChannelStokes3, u: &[f64], t: f64) -> f64 {
        let [nx, ny, nz] = self.coordinates.shape;
        let [hx, hy, hz] = op.spacing();
        let mut sum = 0.0;
        for side in 0..2 {
            for comp in [0, 2] {
                for z in 0..nz {
                    for x in 0..nx {
                        let y = if side == 0 { 0 } else { ny - 1 };
                        let face = self.coordinates.face(comp, [x, y, z]);
                        let measured = -2.0 * op.rates()[1] * hy * u[face];
                        let exact = if comp == 0 {
                            let (sx, _) = trig(1.0, x, hx, true);
                            let (sz, _) = trig(1.0, z, hz, false);
                            op.viscosity()
                                * if side == 0 {
                                    -(2.0 * std::f64::consts::PI.powi(2) * g(t) * sx * sz + mean(t))
                                } else {
                                    2.0 * std::f64::consts::PI.powi(2) * g(t) * sx * sz - mean(t)
                                }
                        } else {
                            0.0
                        };
                        sum += (measured - exact).powi(2) * hx * hz;
                    }
                }
            }
        }
        sum.sqrt()
    }
}
struct Run {
    u: Vec<f64>,
    p: Vec<f64>,
    eu: f64,
    ep: f64,
    shear: f64,
    credits: u64,
    workspace: usize,
    seconds: f64,
    initial_energy: f64,
}
fn l2(a: &[f64], b: &[f64], volume: f64) -> f64 {
    rms(a, b) * (volume * a.len() as f64).sqrt()
}
fn run(
    n: usize,
    method: ChannelMethod3,
    steps: usize,
    continuum: bool,
    budget: &mut ChannelBudget3,
    label: &str,
) -> Run {
    let start = Instant::now();
    let op = operator([n; 3], [TAU, 1.0, TAU], 0.15);
    let fields = Fields::new(&op);
    let (u, p) = fields.exact(0.0);
    let initial_energy = 0.5 * op.volume() * u.iter().map(|x| x * x).sum::<f64>();
    let mut state = op.state(u, p, 0.0).unwrap();
    let dt = HORIZON / steps as f64;
    let before = budget.remaining();
    let mut workspace = 0;
    for step in 1..=steps {
        let times = state.stage_times(method, dt).unwrap();
        let first = op
            .acceleration(fields.force(&op, times.stages[0], continuum))
            .unwrap();
        let prepared = if method == ChannelMethod3::BackwardEuler {
            state.prepare_backward_euler(first, dt, policy(&op), budget)
        } else {
            state.prepare_radau(
                first,
                op.acceleration(fields.force(&op, times.stages[1], continuum))
                    .unwrap(),
                dt,
                policy(&op),
                budget,
            )
        }
        .unwrap();
        workspace = workspace.max(prepared.receipt().workspace_values());
        let d = prepared.receipt().diagnostics();
        let max_r = d
            .stages()
            .iter()
            .map(|s| s.maximum_momentum())
            .fold(0.0_f64, f64::max);
        let max_d = d
            .stages()
            .iter()
            .map(|s| s.maximum_divergence())
            .fold(0.0_f64, f64::max);
        println!(
            "HISTORY case={label} step={step} source={:.17e} endpoint={:.17e} momentum={max_r:.9e} divergence={max_d:.9e} old_energy={:.17e} energy={:.17e} temporal={:.17e} interior={:.17e} wall={:.17e} external={:.17e} abs_external={:.17e} residual={:.17e} abs_residual={:.17e} pressure={:.17e} abs_pressure={:.17e} defect={:.17e} momentum_defect={:?} credits={}",
            times.source,
            prepared.candidate().time(),
            d.work.old_energy,
            d.work.energy,
            d.work.temporal_loss,
            d.work.interior_loss,
            d.work.wall_loss,
            d.work.external_work,
            d.work.absolute_external_work,
            d.work.residual_work,
            d.work.absolute_residual_work,
            d.work.pressure_work,
            d.work.absolute_pressure_work,
            d.work.defect,
            d.work.momentum_defect,
            prepared.receipt().operations()
        );
        prepared.commit();
    }
    assert_eq!(state.current().time(), HORIZON);
    let (exact_u, exact_p) = fields.exact(HORIZON);
    let u = state.current().velocity().values().to_vec();
    let p = state.current().pressure().values().to_vec();
    let result = Run {
        eu: l2(&u, &exact_u, op.volume()),
        ep: l2(&p, &exact_p, op.volume()),
        shear: fields.shear_error(&op, &u, HORIZON),
        u,
        p,
        credits: before - budget.remaining(),
        workspace,
        seconds: start.elapsed().as_secs_f64(),
        initial_energy,
    };
    println!(
        "RESULT case={label} n={n} method={method:?} steps={steps} dt={dt:.17e} horizon={HORIZON:.17e} continuum={continuum} velocity_l2={:.17e} pressure_l2={:.17e} shear_l2={:.17e} actual_credits={} workspace={} seconds={:.6} raw_initial_energy={:.17e}",
        result.eu,
        result.ep,
        result.shear,
        result.credits,
        result.workspace,
        result.seconds,
        result.initial_energy
    );
    if let Some(dir) = std::env::var_os("NAVIER_CHANNEL3_ARTIFACT_DIR") {
        use std::io::Write;
        let path = std::path::Path::new(&dir).join(format!("{label}.fields"));
        let file = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .unwrap();
        let mut writer = std::io::BufWriter::new(file);
        writeln!(
            writer,
            "channel3 final little-endian binary64: velocity {} pressure {}",
            result.u.len(),
            result.p.len()
        )
        .unwrap();
        for v in result.u.iter().chain(&result.p) {
            writer.write_all(&v.to_le_bytes()).unwrap();
        }
        writer.flush().unwrap();
    }
    result
}
fn order(coarse: f64, fine: f64, ratio: f64) -> f64 {
    (coarse / fine).ln() / ratio.ln()
}

#[test]
fn all_axis_closed_averages_and_source_stencils_are_distinct_and_divergence_free() {
    let op = operator([6, 5, 7], [TAU, 1.0, TAU], 0.15);
    let f = Fields::new(&op);
    let g = f.coordinates;
    let (u, p) = f.exact(0.0);
    assert!(g.divergence(&u).iter().all(|x| x.abs() < 1e-12));
    assert!(u[..g.n].iter().any(|x| x.abs() > 1.0));
    assert!(u[g.n..g.n + g.v].iter().any(|x| x.abs() > 0.1));
    assert!(u[g.n + g.v..].iter().any(|x| x.abs() > 0.5));
    for component in 0..3 {
        for axis in 0..3 {
            let mut change = 0.0_f64;
            g.each(|k, c, q| {
                if c == component {
                    let mut next = q;
                    if axis == 1 && q[1] + 1 == g.shape[1] - usize::from(c == 1) {
                        return;
                    }
                    next[axis] = (next[axis] + 1) % g.shape[axis];
                    change = change.max((u[k] - u[g.face(c, next)]).abs());
                }
            });
            assert!(change > 1e-3, "component{component} varies in axis{axis}");
        }
    }
    assert_eq!(p[0], 0.0);
    assert!(rms(&f.force(&op, 0.1, true), &f.force(&op, 0.1, false)) > 1e-3);
}

#[test]
#[ignore = "mandatory fixed-horizon release qualification: full spatial/time matrices and retained-field controls"]
fn mandatory_channel_spatial_and_temporal_refinement() {
    let dir = std::env::var_os("NAVIER_CHANNEL3_ARTIFACT_DIR")
        .expect("set a fresh NAVIER_CHANNEL3_ARTIFACT_DIR for immutable qualification artifacts");
    std::fs::create_dir_all(dir).unwrap();
    let mut work = ChannelBudget3::new(CAMPAIGN_CAP - PROBE_CREDITS);
    let a = run(16, ChannelMethod3::RadauIIA, 32, true, &mut work, "space16");
    let b = run(24, ChannelMethod3::RadauIIA, 32, true, &mut work, "space24");
    let c = run(32, ChannelMethod3::RadauIIA, 32, true, &mut work, "space32");
    let half = run(
        32,
        ChannelMethod3::RadauIIA,
        64,
        true,
        &mut work,
        "space32_half",
    );
    let op = operator([32; 3], [TAU, 1.0, TAU], 0.15);
    let uc = l2(&c.u, &half.u, op.volume()) / c.eu;
    let pc = l2(&c.p, &half.p, op.volume()) / c.ep;
    let uorders = [order(a.eu, b.eu, 1.5), order(b.eu, c.eu, 4.0 / 3.0)];
    let porders = [order(a.ep, b.ep, 1.5), order(b.ep, c.ep, 4.0 / 3.0)];
    let shear = [
        order(a.shear, b.shear, 1.5),
        order(b.shear, c.shear, 4.0 / 3.0),
    ];
    println!(
        "SPATIAL velocity_orders={uorders:?} pressure_orders={porders:?} wall_shear_orders={shear:?} actual_field_time_contamination_u={uc:.17e} p={pc:.17e}"
    );
    let mut temporal = Vec::new();
    for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
        let mut results = Vec::new();
        for steps in [4, 8, 16, 32] {
            results.push(run(
                8,
                method,
                steps,
                false,
                &mut work,
                &format!("time_{method:?}_{steps}"),
            ));
        }
        let mut uo = Vec::new();
        let mut po = Vec::new();
        for pair in results.windows(2) {
            uo.push(order(pair[0].eu, pair[1].eu, 2.0));
            po.push(order(pair[0].ep, pair[1].ep, 2.0));
        }
        println!(
            "TEMPORAL method={method:?} velocity_orders={uo:?} endpoint_pressure_orders={po:?}"
        );
        temporal.push((method, uo, po));
    }
    println!(
        "CAMPAIGN cap={CAMPAIGN_CAP} prior_probe_credits={PROBE_CREDITS} qualification_actual={} cumulative_actual={}",
        CAMPAIGN_CAP - PROBE_CREDITS - work.remaining(),
        CAMPAIGN_CAP - work.remaining()
    );
    for o in [uorders, porders] {
        assert!(o[0] >= 1.8 && o[1] >= 1.9, "spatial order {o:?}");
    }
    assert!(
        uc < 0.02 && pc < 0.02,
        "actual field contamination {uc},{pc}"
    );
    assert!(shear.into_iter().all(|o| o >= 0.9));
    for (method, uo, po) in temporal {
        let minimum = if method == ChannelMethod3::BackwardEuler {
            0.9
        } else {
            2.7
        };
        let fine = if method == ChannelMethod3::BackwardEuler {
            0.9
        } else {
            2.8
        };
        for orders in [uo, po] {
            assert!(
                orders.iter().all(|&o| o >= minimum) && orders[2] >= fine,
                "{method:?} temporal orders {orders:?}"
            );
        }
    }
}

#[test]
#[ignore = "bounded one-step work/workspace probe, run in release before campaign admission"]
fn measured_single_step_cost_probe() {
    let mut cases = vec![
        (16, ChannelMethod3::RadauIIA, 256),
        (24, ChannelMethod3::RadauIIA, 256),
        (32, ChannelMethod3::RadauIIA, 256),
        (32, ChannelMethod3::RadauIIA, 512),
    ];
    for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
        for steps in [4, 8, 16, 32] {
            cases.push((8, method, 8 * steps));
        }
    }
    for (n, method, denominator) in cases {
        let op = operator([n; 3], [TAU, 1.0, TAU], 0.15);
        let cost = op.cost(method).unwrap();
        let mut state = op
            .state(vec![0.0; op.face_count()], vec![0.0; op.cells()], 0.0)
            .unwrap();
        let mut work = ChannelBudget3::new(cost.worst_case_operations);
        let f = || op.acceleration(vec![0.0; op.face_count()]).unwrap();
        let start = Instant::now();
        let p = if method == ChannelMethod3::BackwardEuler {
            state.prepare_backward_euler(f(), 1.0 / denominator as f64, policy(&op), &mut work)
        } else {
            state.prepare_radau(f(), f(), 1.0 / denominator as f64, policy(&op), &mut work)
        }
        .unwrap();
        println!(
            "COST n={n} method={method:?} dt=1/{denominator} actual={} worst={} workspace={} minimum={} ceiling={} seconds={:.6}",
            p.receipt().operations(),
            cost.worst_case_operations,
            p.receipt().workspace_values(),
            cost.minimum_workspace_values,
            policy(&op).workspace_values,
            start.elapsed().as_secs_f64()
        );
    }
}

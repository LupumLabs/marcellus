use super::*;
use coordinates::Grid;
use resources::{Harness, Native};
use std::{
    fs::{self, OpenOptions},
    io::{BufWriter, Write},
    path::Path,
    process::Command,
};

fn record(root: &Path, name: &str, fields: &[(&str, &[f64])], h: &mut Harness) {
    let bytes = fields
        .iter()
        .map(|(name, v)| 16 + name.len() + 8 * v.len())
        .sum::<usize>();
    assert!(bytes <= 1_000_000, "small record byte admission");
    let path = root.join(name);
    let mut out = BufWriter::new(
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .unwrap(),
    );
    for (name, v) in fields {
        h.rows(v.len());
        out.write_all(&(name.len() as u64).to_le_bytes()).unwrap();
        out.write_all(name.as_bytes()).unwrap();
        out.write_all(&(v.len() as u64).to_le_bytes()).unwrap();
        for v in *v {
            out.write_all(&v.to_bits().to_le_bytes()).unwrap();
        }
    }
    out.flush().unwrap();
    drop(out);
    let hash = Command::new("shasum")
        .args(["-a", "256"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(hash.status.success());
    eprint!("FROZEN_FIELD {}", String::from_utf8_lossy(&hash.stdout));
    fs::write(path.with_extension("sha256"), hash.stdout).unwrap();
}

pub(super) struct Dense {
    a: Vec<f64>,
    pivots: Vec<usize>,
    n: usize,
}
impl Dense {
    fn factor(mut a: Vec<f64>, n: usize, h: &mut Harness) -> Self {
        let mut pivots = vec![0; n];
        for j in 0..n {
            let mut p = j;
            for i in j..n {
                h.rows(1);
                if a[i * n + j].abs() > a[p * n + j].abs() {
                    p = i;
                }
            }
            assert!(a[p * n + j].abs() > 1e-14, "independent dense pivot {j}");
            for k in 0..n {
                h.rows(1);
                a.swap(j * n + k, p * n + k);
            }
            pivots[j] = p;
            for i in j + 1..n {
                h.rows(1);
                a[i * n + j] /= a[j * n + j];
                let m = a[i * n + j];
                for k in j + 1..n {
                    h.rows(1);
                    a[i * n + k] -= m * a[j * n + k];
                }
            }
        }
        Self { a, pivots, n }
    }
    pub fn solve(&self, mut rhs: Vec<f64>, h: &mut Harness) -> Vec<f64> {
        let n = self.n;
        assert_eq!(rhs.len(), n);
        for (j, &pivot) in self.pivots[..n].iter().enumerate() {
            h.rows(1);
            rhs.swap(j, pivot);
        }
        for j in 0..n {
            for i in j + 1..n {
                h.rows(1);
                rhs[i] -= self.a[i * n + j] * rhs[j];
            }
        }
        for i in (0..n).rev() {
            for k in i + 1..n {
                h.rows(1);
                rhs[i] -= self.a[i * n + k] * rhs[k];
            }
            h.rows(1);
            rhs[i] /= self.a[i * n + i];
        }
        assert!(rhs.iter().all(|x| x.is_finite()));
        rhs
    }
}
pub(super) fn matrix(g: Grid, method: ChannelMethod3, dt: f64, h: &mut Harness) -> Dense {
    let s = stages(method);
    let block = g.m + g.n - 1;
    let n = s * block;
    h.admit(n * n + 24 * n + 40 * g.m + 12 * g.n);
    let mut a = h.zeros(n * n);
    for stage in 0..s {
        for col in 0..g.m {
            let mut u = h.zeros(g.m);
            u[col] = 1.0;
            let lap = g.viscous(&u, h);
            let div = g.divergence(&u, h);
            for row in 0..g.m {
                h.rows(1);
                a[(stage * block + row) * n + stage * block + col] = -lap[row];
            }
            for row in 1..g.n {
                h.rows(1);
                a[(stage * block + g.m + row - 1) * n + stage * block + col] = div[row];
            }
            for other in 0..s {
                h.rows(1);
                a[(stage * block + col) * n + other * block + col] += if s == 1 {
                    1.0 / dt
                } else {
                    [[1.5, 0.5], [-4.5, 2.5]][stage][other] / dt
                };
            }
        }
        for col in 1..g.n {
            let mut p = h.zeros(g.n);
            p[col] = 1.0;
            let grad = g.gradient(&p, h);
            for row in 0..g.m {
                h.rows(1);
                a[(stage * block + row) * n + stage * block + g.m + col - 1] = grad[row];
            }
        }
    }
    Dense::factor(a, n, h)
}
pub(super) fn nonlinear(
    g: Grid,
    method: ChannelMethod3,
    old: &[f64],
    f: &[Vec<f64>],
    dt: f64,
    h: &mut Harness,
) -> Vec<(Vec<f64>, Vec<f64>)> {
    let s = stages(method);
    let block = g.m + g.n - 1;
    let matrix = matrix(g, method, dt, h);
    let mut last = (0..s)
        .map(|_| (old.to_vec(), h.zeros(g.n)))
        .collect::<Vec<_>>();
    for iteration in 1..=40 {
        let mut rhs = h.zeros(s * block);
        for i in 0..s {
            let (c, _, _) = g.convection(&last[i].0, h);
            for k in 0..g.m {
                h.rows(1);
                rhs[i * block + k] = f[i][k] - c[k]
                    + if s == 1 {
                        old[k] / dt
                    } else {
                        [2.0, -2.0][i] * old[k] / dt
                    };
            }
        }
        let solution = matrix.solve(rhs, h);
        let mut next = Vec::with_capacity(s);
        let mut change = 0.0_f64;
        for i in 0..s {
            let mut p = h.zeros(g.n);
            let u = solution[i * block..i * block + g.m].to_vec();
            p[1..].copy_from_slice(&solution[i * block + g.m..(i + 1) * block]);
            for (a, b) in u.iter().zip(&last[i].0).chain(p.iter().zip(&last[i].1)) {
                h.rows(1);
                change = change.max((a - b).abs());
            }
            next.push((u, p));
        }
        last = next;
        if change <= 1e-14 {
            let pairs = last
                .iter()
                .map(|(u, p)| (u.as_slice(), p.as_slice()))
                .collect::<Vec<_>>();
            let forces = f.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let o = observer::assess(g, method, old, &pairs, &forces, dt, h);
            for stage in &o.stages {
                assert!(maximum(&stage.residual) <= 1e-11);
                assert!(maximum(&stage.divergence) <= 2e-11);
            }
            eprintln!(
                "DENSE shape={:?} method={method:?} iterations={iteration} change={change:.17e} units={}",
                g.shape, h.units
            );
            return last;
        }
    }
    panic!("independent dense Picard exhausted 40 iterations")
}

/// A coordinate discrete curl, with all three velocity components. The two
/// stream potentials vanish at both walls and use distinct horizontal modes.
pub(super) fn source(g: Grid, amplitude: f64, h: &mut Harness) -> Vec<f64> {
    let [nx, ny, nz] = g.shape;
    let hx = 1.0 / g.inv[0];
    let hy = 1.0 / g.inv[1];
    let hz = 1.0 / g.inv[2];
    let kx = 2.0 * std::f64::consts::PI / (nx as f64 * hx);
    let kz = 2.0 * std::f64::consts::PI / (nz as f64 * hz);
    let qnode = |j: usize| {
        if j == 0 || j == ny {
            0.0
        } else {
            (std::f64::consts::PI * j as f64 / ny as f64).sin().powi(2)
        }
    };
    let mut u = h.zeros(g.m);
    g.each(|k, a, [x, y, z]| {
        h.rows(1);
        let (x0, x1) = (x as f64 * hx, (x + 1) as f64 * hx);
        let (z0, z1) = (z as f64 * hz, (z + 1) as f64 * hz);
        let ly = ny as f64 * hy;
        let qbar = 0.5
            - ly * ((2.0 * std::f64::consts::PI * (y + 1) as f64 / ny as f64).sin()
                - (2.0 * std::f64::consts::PI * y as f64 / ny as f64).sin())
                / (4.0 * std::f64::consts::PI * hy);
        u[k] = amplitude
            * match a {
                0 => {
                    (qnode(y + 1) - qnode(y)) / hy * (kx * x1).sin() * (kz * (z0 + 0.5 * hz)).sin()
                        + qbar * (2.0 * kx * x1).sin() * ((kz * z1).sin() - (kz * z0).sin()) / hz
                }
                1 => {
                    -qnode(y + 1) * ((kx * x1).sin() - (kx * x0).sin()) / hx
                        * (kz * (z0 + 0.5 * hz)).sin()
                }
                2 => -qbar * ((2.0 * kx * x1).sin() - (2.0 * kx * x0).sin()) / hx * (kz * z1).sin(),
                _ => unreachable!(),
            };
    });
    u
}

#[test]
fn nonlinear_original_source_pair_matches_independent_dense_coordinate_system() {
    let mut h = Harness::small();
    for ny in [1, 2, 3, 5] {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let op = operator([3, ny, 4], [1.5, 0.75 * ny as f64, 5.0], 0.25);
            let g = Grid::new(&op);
            let s = stages(method);
            let dt = 1.0 / 128.0;
            let old = source(g, 0.02, &mut h);
            let source_pressure = h.zeros(g.n);
            assert!(maximum(&g.divergence(&old, &mut h)) < 1e-14);
            let mut force = Vec::new();
            for i in 0..s {
                let mut f = h.zeros(g.m);
                g.each(|k, a, _| {
                    f[k] = 0.015 * ((3 * k + 5 * i + 1) as f64).cos()
                        + 0.025 * i as f64
                        + if a == 1 { 0.02 } else { 0.0 };
                });
                force.push(f);
            }
            let evidence = std::env::var_os("NAVIER_CHANNEL3_SMALL_ARTIFACT_DIR").map(|root| {
                let path = Path::new(&root).join(format!("ny{ny}-{method:?}"));
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::create_dir(&path).unwrap();
                let metadata = [
                    3.0, ny as f64, 4.0, dt, 0.0, 0.25, g.volume, g.inv[0], g.inv[1], g.inv[2],
                    g.rates[0], g.rates[1], g.rates[2],
                ];
                let mut input = vec![
                    ("geometry_dt_source_time", metadata.as_slice()),
                    ("source_u", old.as_slice()),
                    ("source_p", source_pressure.as_slice()),
                    ("force0", force[0].as_slice()),
                ];
                if s == 2 {
                    input.push(("force1", force[1].as_slice()));
                }
                record(&path, "input.bin", &input, &mut h);
                path
            });
            let reference = nonlinear(g, method, &old, &force, dt, &mut h);
            if let Some(path) = &evidence {
                for (i, (u, p)) in reference.iter().enumerate() {
                    record(
                        path,
                        &format!("oracle-{i}.bin"),
                        &[("u", u), ("p", p)],
                        &mut h,
                    );
                }
            }
            let mut state = op.state(old.clone(), source_pressure, 0.0).unwrap();
            let bound = resources::nonlinear(g.shape, s as u64, 12);
            let mut native = Native::new(bound);
            let first = op.acceleration(force[0].clone()).unwrap();
            let prepared = if s == 1 {
                state.prepare_centered_backward_euler(
                    first,
                    dt,
                    policy(&op, 1e-11),
                    &mut native.budget,
                )
            } else {
                state.prepare_centered_radau(
                    first,
                    op.acceleration(force[1].clone()).unwrap(),
                    dt,
                    policy(&op, 1e-11),
                    &mut native.budget,
                )
            }
            .unwrap();
            let receipt = prepared.receipt();
            assert!(receipt.operations() <= bound);
            assert_eq!(receipt.forcing().at(0).unwrap().values(), force[0]);
            let mut pairs = Vec::new();
            if let Some(first) = receipt.intermediate() {
                pairs.push((first.velocity().values(), first.pressure().values()));
            }
            pairs.push((
                prepared.candidate().velocity().values(),
                prepared.candidate().pressure().values(),
            ));
            if let Some(path) = &evidence {
                for (i, (u, p)) in pairs.iter().enumerate() {
                    record(
                        path,
                        &format!("native-{i}.bin"),
                        &[
                            ("u", u),
                            ("p", p),
                            ("R", receipt.diagnostics().stages()[i].momentum_residual()),
                            ("D", receipt.diagnostics().stages()[i].divergence()),
                        ],
                        &mut h,
                    );
                }
                fs::write(path.join("receipt.txt"),format!("times={:?}\ninitial_residual={:.17e}\nsource_cfl={:.17e}\niterations={:?}\nwork={:?}\nstages={:?}\noperations={}\nworkspace={}\n",receipt.times(),receipt.initial_residual(),receipt.source_cfl(),receipt.iterations(),receipt.diagnostics().work,receipt.diagnostics().stages(),receipt.operations(),receipt.workspace_values())).unwrap();
            }
            for i in 0..s {
                assert_eq!(pairs[i].1[0], 0.0);
                assert_eq!(receipt.forcing().at(i).unwrap().values(), force[i]);
                for (&u, &r) in pairs[i].0.iter().zip(&reference[i].0) {
                    close(u, r, 2e-11);
                }
                for (&p, &r) in pairs[i].1.iter().zip(&reference[i].1) {
                    close(p, r, 2e-10);
                }
            }
            let forces = force.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let own = observer::assess(g, method, &old, &pairs, &forces, dt, &mut h);
            if let Some(path) = &evidence {
                for (i, stage) in own.stages.iter().enumerate() {
                    record(
                        path,
                        &format!("observer-{i}.bin"),
                        &[("R", &stage.residual), ("D", &stage.divergence)],
                        &mut h,
                    );
                }
            }
            observer::compare(&own, receipt.diagnostics(), 1e-11);
            for stage in &own.stages {
                assert!(maximum(&stage.residual) < 1e-11);
                assert!(maximum(&stage.divergence) < 2e-11);
            }
            let mut prev = receipt.initial_residual();
            for it in receipt.iterations() {
                let r = maximum(&it.residual[..s]);
                assert!(r <= 1e-11 || r <= 0.5 * prev);
                prev = r;
            }
            drop(prepared);
            native.finish(&format!("dense-ny{ny}-{method:?}"));
        }
    }
    assert!(h.units < 100_000_000);
    eprintln!(
        "HARNESS dense units={} peak_slots={}",
        h.units, h.peak_slots
    );
}

use super::*;

/// Independent coordinate MAC stencils; production indexing, traversal and
/// Fourier/band routines are never used to assemble this oracle.
#[derive(Clone, Copy)]
pub(super) struct Coordinates {
    pub shape: [usize; 3],
    pub n: usize,
    pub v: usize,
    pub m: usize,
    pub inv: [f64; 3],
    pub rates: [f64; 3],
    pub volume: f64,
}
impl Coordinates {
    pub fn new(op: &ChannelStokes3) -> Self {
        let [nx, ny, nz] = op.shape();
        Self {
            shape: op.shape(),
            n: nx * ny * nz,
            v: nx * (ny - 1) * nz,
            m: op.face_count(),
            inv: op.inverse_spacing(),
            rates: op.rates(),
            volume: op.volume(),
        }
    }
    pub fn cell(self, [x, y, z]: [usize; 3]) -> usize {
        x + self.shape[0] * (y + self.shape[1] * z)
    }
    pub fn face(self, comp: usize, [x, y, z]: [usize; 3]) -> usize {
        match comp {
            0 => self.cell([x, y, z]),
            1 => self.n + x + self.shape[0] * (y + (self.shape[1] - 1) * z),
            2 => self.n + self.v + self.cell([x, y, z]),
            _ => panic!("component"),
        }
    }
    pub fn each(self, mut f: impl FnMut(usize, usize, [usize; 3])) {
        for comp in 0..3 {
            for z in 0..self.shape[2] {
                for y in 0..self.shape[1] - usize::from(comp == 1) {
                    for x in 0..self.shape[0] {
                        let q = [x, y, z];
                        f(self.face(comp, q), comp, q);
                    }
                }
            }
        }
    }
    pub fn gradient(self, p: &[f64]) -> Vec<f64> {
        let mut g = vec![0.0; self.m];
        self.each(|face, comp, mut q| {
            let tail = self.cell(q);
            q[comp] = (q[comp] + 1) % self.shape[comp];
            g[face] = (p[self.cell(q)] - p[tail]) * self.inv[comp];
        });
        g
    }
    pub fn divergence(self, u: &[f64]) -> Vec<f64> {
        let [nx, ny, nz] = self.shape;
        let mut d = vec![0.0; self.n];
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    let dx =
                        u[self.face(0, [x, y, z])] - u[self.face(0, [(x + nx - 1) % nx, y, z])];
                    let dy = if y + 1 < ny {
                        u[self.face(1, [x, y, z])]
                    } else {
                        0.0
                    } - if y > 0 {
                        u[self.face(1, [x, y - 1, z])]
                    } else {
                        0.0
                    };
                    let dz =
                        u[self.face(2, [x, y, z])] - u[self.face(2, [x, y, (z + nz - 1) % nz])];
                    d[self.cell([x, y, z])] =
                        self.inv[0] * dx + self.inv[1] * dy + self.inv[2] * dz;
                }
            }
        }
        d
    }
    pub fn viscous(self, u: &[f64]) -> Vec<f64> {
        let mut result = vec![0.0; self.m];
        self.each(|face, comp, q| {
            for axis in 0..3 {
                let rows = self.shape[1] - usize::from(comp == 1);
                let mut back = q;
                let mut ahead = q;
                let b = if axis == 1 && q[1] == 0 {
                    if comp == 1 { 0.0 } else { -u[face] }
                } else {
                    back[axis] = (back[axis] + self.shape[axis] - 1) % self.shape[axis];
                    u[self.face(comp, back)]
                };
                let a = if axis == 1 && q[1] + 1 == rows {
                    if comp == 1 { 0.0 } else { -u[face] }
                } else {
                    ahead[axis] = (ahead[axis] + 1) % self.shape[axis];
                    u[self.face(comp, ahead)]
                };
                result[face] += self.rates[axis] * (a - 2.0 * u[face] + b);
            }
        });
        result
    }
    pub fn wall(self, u: &[f64]) -> ([[f64; 3]; 2], f64) {
        let mut transfer = [[0.0; 3]; 2];
        let mut loss = 0.0;
        self.each(|face, comp, q| {
            let rows = self.shape[1] - usize::from(comp == 1);
            let c = if comp == 1 { 1.0 } else { 2.0 };
            for (side, touch) in [(0, q[1] == 0), (1, q[1] + 1 == rows)] {
                if touch {
                    transfer[side][comp] -= self.volume * c * self.rates[1] * u[face];
                    loss += self.volume * c * self.rates[1] * u[face].powi(2);
                }
            }
        });
        (transfer, loss)
    }
    pub fn interior(self, u: &[f64]) -> f64 {
        let mut loss = 0.0;
        self.each(|face, comp, q| {
            for axis in 0..3 {
                let mut next = q;
                if axis == 1 && q[1] + 1 == self.shape[1] - usize::from(comp == 1) {
                    continue;
                }
                next[axis] = (next[axis] + 1) % self.shape[axis];
                loss +=
                    self.volume * self.rates[axis] * (u[self.face(comp, next)] - u[face]).powi(2);
            }
        });
        loss
    }
}

pub(super) struct Dense {
    a: Vec<Vec<f64>>,
    pivots: Vec<usize>,
}
impl Dense {
    pub fn factor(mut a: Vec<Vec<f64>>) -> Self {
        let n = a.len();
        let mut pivots = vec![0; n];
        for j in 0..n {
            let p = (j..n)
                .max_by(|&a0, &b0| a[a0][j].abs().total_cmp(&a[b0][j].abs()))
                .unwrap();
            assert!(a[p][j].abs() > 1e-14, "independent dense pivot {j}");
            a.swap(j, p);
            pivots[j] = p;
            for i in j + 1..n {
                a[i][j] /= a[j][j];
                let m = a[i][j];
                let (above, below) = a.split_at_mut(i);
                for (value, &pivot) in below[0][j + 1..].iter_mut().zip(&above[j][j + 1..]) {
                    *value -= m * pivot;
                }
            }
        }
        Self { a, pivots }
    }
    pub fn solve(&self, mut rhs: Vec<f64>) -> Vec<f64> {
        let n = rhs.len();
        for (j, &pivot) in self.pivots[..n].iter().enumerate() {
            rhs.swap(j, pivot);
        }
        for j in 0..n {
            for i in j + 1..n {
                rhs[i] -= self.a[i][j] * rhs[j];
            }
        }
        for i in (0..n).rev() {
            for k in i + 1..n {
                rhs[i] -= self.a[i][k] * rhs[k];
            }
            rhs[i] /= self.a[i][i];
        }
        assert!(rhs.iter().all(|x| x.is_finite()));
        rhs
    }
}
pub(super) fn matrix(g: Coordinates, method: ChannelMethod3, dt: f64) -> Dense {
    let stages = if method == ChannelMethod3::BackwardEuler {
        1
    } else {
        2
    };
    let block = g.m + g.n - 1;
    let mut a = vec![vec![0.0; stages * block]; stages * block];
    for stage in 0..stages {
        for col in 0..g.m {
            let mut u = vec![0.0; g.m];
            u[col] = 1.0;
            let lap = g.viscous(&u);
            let d = g.divergence(&u);
            for row in 0..g.m {
                a[stage * block + row][stage * block + col] -= lap[row];
            }
            for row in 1..g.n {
                a[stage * block + g.m + row - 1][stage * block + col] = d[row];
            }
            for other in 0..stages {
                let t = if stages == 1 {
                    1.0
                } else {
                    [[1.5, 0.5], [-4.5, 2.5]][stage][other]
                };
                a[stage * block + col][other * block + col] += t / dt;
            }
        }
        for col in 1..g.n {
            let mut p = vec![0.0; g.n];
            p[col] = 1.0;
            let grad = g.gradient(&p);
            for row in 0..g.m {
                a[stage * block + row][stage * block + g.m + col - 1] = grad[row];
            }
        }
    }
    Dense::factor(a)
}

#[test]
fn horizontal_fft_band_solve_matches_independent_dense_original_source_system() {
    for ny in [1, 2, 3, 5] {
        for method in [ChannelMethod3::BackwardEuler, ChannelMethod3::RadauIIA] {
            let op = operator([3, ny, 4], [1.5, ny as f64 * 0.75, 5.0], 0.25);
            let g = Coordinates::new(&op);
            let dt = 1.0 / 32.0;
            let old = (0..g.m)
                .map(|k| 0.03 * ((k * 7 + 3) as f64).sin())
                .collect::<Vec<_>>();
            let s = if method == ChannelMethod3::BackwardEuler {
                1
            } else {
                2
            };
            let force = (0..s)
                .map(|i| {
                    (0..g.m)
                        .map(|k| 0.1 * ((k * 3 + i * 5 + 1) as f64).cos() + 0.2 * i as f64)
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>();
            let block = g.m + g.n - 1;
            let mut rhs = vec![0.0; s * block];
            for i in 0..s {
                for k in 0..g.m {
                    rhs[i * block + k] = if s == 1 {
                        old[k] / dt
                    } else {
                        [2.0, -2.0][i] * old[k] / dt
                    } + force[i][k];
                }
            }
            let reference = matrix(g, method, dt).solve(rhs);
            // This oracle must solve its own original equations, independently
            // of any comparison with production or its energy ledger.
            for i in 0..s {
                let u = &reference[i * block..i * block + g.m];
                let mut p = vec![0.0; g.n];
                p[1..].copy_from_slice(&reference[i * block + g.m..(i + 1) * block]);
                let lap = g.viscous(u);
                let grad = g.gradient(&p);
                let d = g.divergence(u);
                assert!(d.iter().all(|x| x.abs() < 2e-11));
                for k in 0..g.m {
                    let derivative = if s == 1 {
                        (u[k] - old[k]) / dt
                    } else {
                        ([[1.5, 0.5], [-4.5, 2.5]][i][0] * reference[k]
                            + [[1.5, 0.5], [-4.5, 2.5]][i][1] * reference[block + k]
                            + [-2.0, 2.0][i] * old[k])
                            / dt
                    };
                    assert!(
                        (derivative - lap[k] + grad[k] - force[i][k]).abs() < 2e-10,
                        "dense own residual ny={ny} method={method:?} stage={i} face={k}"
                    );
                }
            }
            let mut state = op.state(old.clone(), vec![0.0; g.n], 0.0).unwrap();
            let mut l = policy(&op);
            l.source_divergence = 1e6;
            l.pressure_work = 1e6;
            let mut budget = ChannelBudget3::new(op.cost(method).unwrap().worst_case_operations);
            let prepared = if s == 1 {
                state.prepare_backward_euler(
                    op.acceleration(force[0].clone()).unwrap(),
                    dt,
                    l,
                    &mut budget,
                )
            } else {
                state.prepare_radau(
                    op.acceleration(force[0].clone()).unwrap(),
                    op.acceleration(force[1].clone()).unwrap(),
                    dt,
                    l,
                    &mut budget,
                )
            }
            .unwrap();
            assert!(
                prepared.receipt().operations() <= op.cost(method).unwrap().worst_case_operations
            );
            let stages = if let Some(first) = prepared.receipt().intermediate() {
                vec![
                    (first.velocity().values(), first.pressure().values()),
                    (
                        prepared.candidate().velocity().values(),
                        prepared.candidate().pressure().values(),
                    ),
                ]
            } else {
                vec![(
                    prepared.candidate().velocity().values(),
                    prepared.candidate().pressure().values(),
                )]
            };
            let mut total_external = 0.0;
            let mut total_residual = 0.0;
            let mut total_pressure = 0.0;
            let mut total_interior = 0.0;
            let mut total_wall = 0.0;
            for i in 0..s {
                let (u, p) = stages[i];
                for k in 0..g.m {
                    close(u[k], reference[i * block + k], 2e-11);
                }
                assert_eq!(p[0], 0.0);
                for k in 1..g.n {
                    close(p[k], reference[i * block + g.m + k - 1], 2e-10);
                }
                let grad = g.gradient(p);
                let lap = g.viscous(u);
                let div = g.divergence(u);
                let d = &prepared.receipt().diagnostics().stages()[i];
                let weight = if s == 1 { 1.0 } else { [0.75, 0.25][i] };
                let mut wf = 0.0;
                let mut wr = 0.0;
                let mut wp = 0.0;
                let mut absf = 0.0;
                let mut absr = 0.0;
                let mut absp = 0.0;
                let mut fm = [0.0; 3];
                let mut rm = [0.0; 3];
                let mut pm = [0.0; 3];
                g.each(|k, comp, _| {
                    let derivative = if s == 1 {
                        (u[k] - old[k]) / dt
                    } else {
                        ([[1.5, 0.5], [-4.5, 2.5]][i][0] * stages[0].0[k]
                            + [[1.5, 0.5], [-4.5, 2.5]][i][1] * stages[1].0[k]
                            + [-2.0, 2.0][i] * old[k])
                            / dt
                    };
                    let r = derivative - lap[k] + grad[k] - force[i][k];
                    close(d.momentum_residual()[k], r, 1e-11);
                    assert!(r.abs() < 2e-10);
                    let a = dt * weight * g.volume * u[k] * force[i][k];
                    let b = dt * weight * g.volume * u[k] * r;
                    wf += a;
                    wr += b;
                    absf += a.abs();
                    absr += b.abs();
                    fm[comp] += g.volume * force[i][k];
                    rm[comp] += g.volume * r;
                    pm[comp] -= g.volume * grad[k];
                });
                for k in 0..g.n {
                    close(d.divergence()[k], div[k], 1e-12);
                    let a = dt * weight * g.volume * p[k] * div[k];
                    wp += a;
                    absp += a.abs();
                }
                let (wm, wall) = g.wall(u);
                let interior = g.interior(u);
                close(d.work.interior_dissipation, interior, 1e-11);
                close(d.work.wall_dissipation, wall, 1e-11);
                for (side, values) in wm.iter().enumerate() {
                    for (axis, &value) in values.iter().enumerate() {
                        close(d.work.wall_momentum[side][axis], value, 1e-11);
                    }
                }
                for axis in 0..3 {
                    close(d.work.external_momentum[axis], fm[axis], 1e-11);
                    close(d.work.residual_momentum[axis], rm[axis], 1e-10);
                    close(d.work.pressure_momentum[axis], pm[axis], 1e-11);
                }
                for (a, b) in [
                    (d.work.external_work, wf),
                    (d.work.absolute_external_work, absf),
                    (d.work.residual_work, wr),
                    (d.work.absolute_residual_work, absr),
                    (d.work.pressure_work, wp),
                    (d.work.absolute_pressure_work, absp),
                ] {
                    close(a, b, 1e-11);
                }
                total_external += wf;
                total_residual += wr;
                total_pressure += wp;
                total_interior += dt * weight * interior;
                total_wall += dt * weight * wall;
            }
            let w = &prepared.receipt().diagnostics().work;
            close(
                w.old_energy,
                0.5 * g.volume * old.iter().map(|u| u * u).sum::<f64>(),
                1e-12,
            );
            close(
                w.energy,
                0.5 * g.volume * stages[s - 1].0.iter().map(|u| u * u).sum::<f64>(),
                1e-12,
            );
            let temporal = if s == 1 {
                0.5 * g.volume
                    * old
                        .iter()
                        .zip(stages[0].0)
                        .map(|(old, u)| (u - old).powi(2))
                        .sum::<f64>()
            } else {
                0.125
                    * g.volume
                    * (0..g.m)
                        .map(|k| (3.0 * stages[0].0[k] - stages[1].0[k] - 2.0 * old[k]).powi(2))
                        .sum::<f64>()
            };
            close(w.temporal_loss, temporal, 1e-12);
            for (a, b) in [
                (w.external_work, total_external),
                (w.residual_work, total_residual),
                (w.pressure_work, total_pressure),
                (w.interior_loss, total_interior),
                (w.wall_loss, total_wall),
            ] {
                close(a, b, 1e-11);
            }
            close(w.defect, 0.0, 1e-11);
            for x in w.momentum_defect {
                close(x, 0.0, 1e-11);
            }
        }
    }
}

#[test]
fn mean_normal_force_produces_a_real_pressure_gradient_at_both_walls() {
    for ny in [1, 2, 3, 5] {
        let op = operator([3, ny, 4], [1.5, 2.0, 5.0], 0.25);
        let g = Coordinates::new(&op);
        let mut f = vec![0.0; g.m];
        g.each(|k, comp, _| {
            if comp == 1 {
                f[k] = 1.25;
            }
        });
        let mut state = op.state(vec![0.0; g.m], vec![0.0; g.n], 0.0).unwrap();
        let method = ChannelMethod3::RadauIIA;
        let p = state
            .prepare_radau(
                op.acceleration(f.clone()).unwrap(),
                op.acceleration(f).unwrap(),
                1.0 / 8.0,
                policy(&op),
                &mut ChannelBudget3::new(op.cost(method).unwrap().worst_case_operations),
            )
            .unwrap();
        assert!(
            p.receipt()
                .intermediate()
                .unwrap()
                .velocity()
                .values()
                .iter()
                .all(|x| x.abs() < 1e-13)
        );
        assert!(
            p.candidate()
                .velocity()
                .values()
                .iter()
                .all(|x| x.abs() < 1e-13)
        );
        for z in 0..g.shape[2] {
            for y in 0..ny {
                for x in 0..g.shape[0] {
                    let exact = 1.25 * y as f64 / op.inverse_spacing()[1];
                    close(
                        p.candidate().pressure().values()[g.cell([x, y, z])],
                        exact,
                        1e-11,
                    );
                    close(
                        p.receipt().intermediate().unwrap().pressure().values()[g.cell([x, y, z])],
                        exact,
                        1e-11,
                    );
                }
            }
        }
    }
}

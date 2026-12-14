use super::*;
use coordinates::Grid;
use resources::Harness;
use std::{collections::BTreeMap, f64::consts::PI};

#[derive(Clone, Copy, Default, Debug)]
struct C {
    r: f64,
    i: f64,
}
impl C {
    fn real(r: f64) -> Self {
        Self { r, i: 0.0 }
    }
    fn add(self, b: Self) -> Self {
        Self {
            r: self.r + b.r,
            i: self.i + b.i,
        }
    }
    fn mul(self, b: Self) -> Self {
        Self {
            r: self.r * b.r - self.i * b.i,
            i: self.r * b.i + self.i * b.r,
        }
    }
    fn scale(self, b: f64) -> Self {
        Self {
            r: self.r * b,
            i: self.i * b,
        }
    }
    fn exp(x: f64) -> Self {
        Self {
            r: x.cos(),
            i: x.sin(),
        }
    }
}
type Key = ([i32; 3], usize);
/// Finite sum c*y^p*exp(i*(kx*x+ky*pi*y+kz*z)). Products are
/// expanded before exact elementary tangential integration.
#[derive(Clone, Default)]
struct Polynomial(BTreeMap<Key, C>);
impl Polynomial {
    fn constant(c: f64) -> Self {
        Self(BTreeMap::from([(([0; 3], 0), C::real(c))]))
    }
    fn y(power: usize) -> Self {
        Self(BTreeMap::from([(([0; 3], power), C::real(1.0))]))
    }
    fn trig(axis: usize, k: i32, sine: bool) -> Self {
        let mut p = Self::default();
        for sign in [-1, 1] {
            let mut modes = [0; 3];
            modes[axis] = sign * k;
            p.0.insert(
                (modes, 0),
                if sine {
                    C {
                        r: 0.0,
                        i: -0.5 * sign as f64,
                    }
                } else {
                    C::real(0.5)
                },
            );
        }
        p
    }
    fn scale(&self, c: f64) -> Self {
        Self(self.0.iter().map(|(&k, &v)| (k, v.scale(c))).collect())
    }
    fn add(&self, b: &Self) -> Self {
        let mut a = self.clone();
        for (&k, &v) in &b.0 {
            let entry = a.0.entry(k).or_default();
            *entry = entry.add(v);
        }
        a.prune();
        a
    }
    fn mul(&self, b: &Self) -> Self {
        let mut a = Self::default();
        for (&(ak, ap), &av) in &self.0 {
            for (&(bk, bp), &bv) in &b.0 {
                let key = ([ak[0] + bk[0], ak[1] + bk[1], ak[2] + bk[2]], ap + bp);
                let entry = a.0.entry(key).or_default();
                *entry = entry.add(av.mul(bv));
            }
        }
        a.prune();
        a
    }
    fn prune(&mut self) {
        self.0.retain(|_, v| v.r != 0.0 || v.i != 0.0);
    }
    fn derivative(&self, axis: usize) -> Self {
        let mut a = Self::default();
        for (&(k, p), &v) in &self.0 {
            let omega = k[axis] as f64 * if axis == 1 { PI } else { 1.0 };
            let entry = a.0.entry((k, p)).or_default();
            *entry = entry.add(v.mul(C { r: 0.0, i: omega }));
            if axis == 1 && p > 0 {
                let entry = a.0.entry((k, p - 1)).or_default();
                *entry = entry.add(v.scale(p as f64));
            }
        }
        a.prune();
        a
    }
    fn laplacian(&self) -> Self {
        let mut p = Self::default();
        for a in 0..3 {
            p = p.add(&self.derivative(a).derivative(a));
        }
        p
    }
    fn evaluate(&self, x: [f64; 3], h: &mut Harness) -> f64 {
        let mut value = C::default();
        for (&(k, p), &v) in &self.0 {
            h.rows(1);
            value = value.add(
                v.mul(C::exp(
                    k[0] as f64 * x[0] + k[1] as f64 * PI * x[1] + k[2] as f64 * x[2],
                ))
                .scale(x[1].powi(p as i32)),
            );
        }
        assert!(value.i.abs() < 1e-10 * (1.0 + value.r.abs()));
        value.r
    }
    fn average(&self, lo: [f64; 3], hi: [f64; 3], normal: Option<usize>, h: &mut Harness) -> f64 {
        let mut value = C::default();
        for (&(k, p), &v) in &self.0 {
            h.rows(1);
            let mut term = v;
            for a in 0..3 {
                term = term.mul(moment(
                    k[a] as f64 * if a == 1 { PI } else { 1.0 },
                    if a == 1 { p } else { 0 },
                    lo[a],
                    hi[a],
                    normal == Some(a),
                ));
            }
            value = value.add(term);
        }
        assert!(value.i.abs() < 1e-9 * (1.0 + value.r.abs()));
        value.r
    }
}
fn moment(w: f64, p: usize, a: f64, b: f64, point: bool) -> C {
    if point {
        return C::exp(w * b).scale(b.powi(p as i32));
    }
    if w == 0.0 {
        return C::real(
            (b.powi((p + 1) as i32) - a.powi((p + 1) as i32)) / ((p + 1) as f64 * (b - a)),
        );
    }
    let anti = |x: f64| {
        let mut coefficient = C {
            r: 0.0,
            i: -1.0 / w,
        };
        let mut sum = coefficient.scale(x.powi(p as i32));
        for j in 1..=p {
            coefficient = coefficient.mul(C {
                r: 0.0,
                i: (p + 1 - j) as f64 / w,
            });
            sum = sum.add(coefficient.scale(x.powi((p - j) as i32)));
        }
        C::exp(w * x).mul(sum)
    };
    anti(b).add(anti(a).scale(-1.0)).scale(1.0 / (b - a))
}

fn basis(asymmetric: bool) -> ([Polynomial; 3], [Polynomial; 3], Polynomial) {
    let sin = |a, k| Polynomial::trig(a, k, true);
    let cos = |a, k| Polynomial::trig(a, k, false);
    let mut q = Polynomial::constant(0.5).add(&cos(1, 2).scale(-0.5));
    if asymmetric {
        q = q.add(&cos(1, 1).scale(0.125)).add(&cos(1, 3).scale(-0.125));
    }
    let b = [
        q.derivative(1)
            .mul(&sin(0, 1))
            .add(&q.mul(&cos(0, 2)).scale(-1.0))
            .mul(&sin(2, 1)),
        q.mul(&cos(0, 1)).mul(&sin(2, 1)).scale(-1.0),
        q.mul(&sin(0, 2)).mul(&cos(2, 1)).scale(2.0),
    ];
    let p = Polynomial::y(1).add(&Polynomial::y(2).scale(-1.0));
    let mean = [p, Polynomial::default(), Polynomial::default()];
    let pressure = Polynomial::constant(1.0)
        .add(&Polynomial::y(1))
        .mul(&cos(0, 1))
        .mul(&cos(2, 1));
    (b, mean, pressure)
}
fn convection(a: &[Polynomial; 3], b: &[Polynomial; 3]) -> [Polynomial; 3] {
    std::array::from_fn(|component| {
        let mut c = Polynomial::default();
        for (axis, advector) in a.iter().enumerate() {
            c = c.add(&advector.mul(&b[component].derivative(axis)));
        }
        c
    })
}
fn limits(g: Grid, a: usize, q: [usize; 3]) -> ([f64; 3], [f64; 3]) {
    let lo = std::array::from_fn(|b| q[b] as f64 / g.inv[b]);
    let hi = std::array::from_fn(|b| (q[b] + 1) as f64 / g.inv[b]);
    let _ = a;
    (lo, hi)
}
fn vector_average(p: &[Polynomial; 3], g: Grid, h: &mut Harness) -> Vec<f64> {
    let mut v = h.zeros(g.m);
    g.each(|k, a, q| {
        let (lo, hi) = limits(g, a, q);
        v[k] = p[a].average(lo, hi, Some(a), h);
    });
    v
}

#[derive(Clone)]
pub(super) struct Fields {
    pub g: Grid,
    pub b: Vec<f64>,
    mean: Vec<f64>,
    bb: Vec<f64>,
    bm: Vec<f64>,
    lap: Vec<f64>,
    mean_lap: Vec<f64>,
    gradient: Vec<f64>,
    pressure: Vec<f64>,
    pub asymmetric: bool,
}
impl Fields {
    pub fn new(g: Grid, asymmetric: bool, h: &mut Harness) -> Self {
        h.admit(16 * g.m + 5 * g.n + 16384);
        // Fixed allowance covers the bounded symbolic map-entry constructors.
        h.rows(65_536);
        let (b, mean, p) = basis(asymmetric);
        let (bb, bm, lap, mlap, grad) = if asymmetric {
            // The autonomous fixture has zero physical force and only needs
            // its initial velocity. It has no continuum manufactured history.
            (
                std::array::from_fn(|_| Polynomial::default()),
                std::array::from_fn(|_| Polynomial::default()),
                std::array::from_fn(|_| Polynomial::default()),
                std::array::from_fn(|_| Polynomial::default()),
                std::array::from_fn(|_| Polynomial::default()),
            )
        } else {
            let bb = convection(&b, &b);
            let bm1 = convection(&b, &mean);
            let bm2 = convection(&mean, &b);
            (
                bb,
                std::array::from_fn(|a| bm1[a].add(&bm2[a])),
                std::array::from_fn(|a| b[a].laplacian()),
                std::array::from_fn(|a| mean[a].laplacian()),
                std::array::from_fn(|a| p.derivative(a)),
            )
        };
        let term_count = b
            .iter()
            .chain(&mean)
            .chain(&bb)
            .chain(&bm)
            .chain(&lap)
            .chain(&mlap)
            .chain(&grad)
            .map(|p| p.0.len())
            .sum::<usize>();
        assert!(term_count <= 1024, "finite analytic basis cardinality");
        let mut pressure = h.zeros(g.n);
        let [nx, ny, nz] = g.shape;
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    let q = [x, y, z];
                    let (lo, hi) = limits(g, 0, q);
                    pressure[g.cell(q)] = p.average(lo, hi, None, h);
                }
            }
        }
        let gauge = pressure[0];
        for p in &mut pressure {
            h.rows(1);
            *p -= gauge;
        }
        // Closed velocity averages use endpoint differences and exact q walls.
        let mut bv = h.zeros(g.m);
        let mut mv = h.zeros(g.m);
        g.each(|k, a, q| {
            h.rows(1);
            let [x, y, z] = q;
            let hy = 1.0 / g.inv[1];
            let (y0, y1) = (y as f64 * hy, (y + 1) as f64 * hy);
            let qbar = (q_integral(y1, asymmetric) - q_integral(y0, asymmetric)) / hy;
            let qpbar = (q_value(y1, asymmetric) - q_value(y0, asymmetric)) / hy;
            let x1 = (x + 1) as f64 / g.inv[0];
            let z1 = (z + 1) as f64 / g.inv[2];
            let xavg = |freq: f64, sine: bool| {
                let lo = x as f64 / g.inv[0];
                let hi = x1;
                if sine {
                    ((freq * lo).cos() - (freq * hi).cos()) / (freq * (hi - lo))
                } else {
                    ((freq * hi).sin() - (freq * lo).sin()) / (freq * (hi - lo))
                }
            };
            let zavg = |sine: bool| {
                let lo = z as f64 / g.inv[2];
                let hi = z1;
                if sine {
                    (lo.cos() - hi.cos()) / (hi - lo)
                } else {
                    (hi.sin() - lo.sin()) / (hi - lo)
                }
            };
            bv[k] = match a {
                0 => (qpbar * x1.sin() - qbar * (2.0 * x1).cos()) * zavg(true),
                1 => -q_value(y1, asymmetric) * xavg(1.0, false) * zavg(true),
                2 => 2.0 * qbar * xavg(2.0, true) * z1.cos(),
                _ => unreachable!(),
            };
            if a == 0 {
                let yc = 0.5 * (y0 + y1);
                mv[k] = yc * (1.0 - yc) - hy * hy / 12.0;
            }
        });
        let spectral = vector_average(&b, g, h);
        for (&a, &b) in bv.iter().zip(&spectral) {
            close(a, b, 1e-12);
        }
        eprintln!(
            "ANALYTIC_BASIS shape={:?} asymmetric={asymmetric} terms={term_count}",
            g.shape
        );
        Self {
            g,
            b: bv,
            mean: mv,
            bb: vector_average(&bb, g, h),
            bm: vector_average(&bm, g, h),
            lap: vector_average(&lap, g, h),
            mean_lap: vector_average(&mlap, g, h),
            gradient: vector_average(&grad, g, h),
            pressure,
            asymmetric,
        }
    }
    pub fn velocity(&self, t: f64, temporal: bool, h: &mut Harness) -> Vec<f64> {
        let (a, m, _, _) = amplitudes(t, temporal);
        self.combine(a, m, &self.b, &self.mean, h)
    }
    pub fn autonomous(&self, h: &mut Harness) -> Vec<f64> {
        self.combine(0.25, 0.1, &self.b, &self.mean, h)
    }
    fn combine(&self, a: f64, b: f64, x: &[f64], y: &[f64], h: &mut Harness) -> Vec<f64> {
        let mut v = h.zeros(self.g.m);
        for k in 0..v.len() {
            h.rows(1);
            v[k] = a * x[k] + b * y[k];
        }
        v
    }
    pub fn pressure(&self, t: f64, h: &mut Harness) -> Vec<f64> {
        let mut p = h.zeros(self.g.n);
        for (k, v) in p.iter_mut().enumerate() {
            h.rows(1);
            *v = pressure_amplitude(t) * self.pressure[k];
        }
        p[0] = 0.0;
        p
    }
    pub fn continuum_force(&self, t: f64, nu: f64, h: &mut Harness) -> Vec<f64> {
        assert!(!self.asymmetric, "autonomous physical forces are zero");
        let (a, m, ad, md) = amplitudes(t, false);
        let mut f = h.zeros(self.g.m);
        for (k, v) in f.iter_mut().enumerate() {
            h.rows(1);
            *v = ad * self.b[k] + md * self.mean[k] + a * a * self.bb[k] + a * m * self.bm[k]
                - nu * (a * self.lap[k] + m * self.mean_lap[k])
                + pressure_amplitude(t) * self.gradient[k];
        }
        f
    }
    pub fn semidiscrete_force(&self, t: f64, h: &mut Harness) -> Vec<f64> {
        let (_, _, ad, md) = amplitudes(t, true);
        let u = self.velocity(t, true, h);
        let p = self.pressure(t, h);
        let (c, _, _) = self.g.convection(&u, h);
        let lap = self.g.viscous(&u, h);
        let grad = self.g.gradient(&p, h);
        let mut f = h.zeros(self.g.m);
        for k in 0..f.len() {
            h.rows(1);
            f[k] = ad * self.b[k] + md * self.mean[k] + c[k] - lap[k] + grad[k];
        }
        f
    }
    pub fn shear_error(&self, u: &[f64], t: f64, nu: f64, h: &mut Harness) -> [f64; 2] {
        let (a, m, _, _) = amplitudes(t, false);
        let mut sum = [0.0; 2];
        let [nx, ny, nz] = self.g.shape;
        let cell_area = 1.0 / (self.g.inv[0] * self.g.inv[2]);
        for (side, wall) in [0.0, 1.0].into_iter().enumerate() {
            let y = if side == 0 { 0 } else { ny - 1 };
            let orientation = if side == 0 { 1.0 } else { -1.0 };
            let qpp = 2.0 * PI * PI;
            if self.asymmetric {
                panic!("continuum shear uses symmetric profile");
            }
            for z in 0..nz {
                for x in 0..nx {
                    for comp in [0, 2] {
                        h.rows(1);
                        let q = [x, y, z];
                        let (lo, hi) = limits(self.g, comp, q);
                        let sinx = if comp == 0 {
                            hi[0].sin()
                        } else {
                            (lo[0].cos() - hi[0].cos()) / (hi[0] - lo[0])
                        };
                        let sinz = if comp == 2 {
                            hi[2].sin()
                        } else {
                            (lo[2].cos() - hi[2].cos()) / (hi[2] - lo[2])
                        };
                        let exact = if comp == 0 {
                            orientation * nu * (a * qpp * sinx * sinz + m * (1.0 - 2.0 * wall))
                        } else {
                            0.0
                        };
                        let numerical = 2.0 * nu * self.g.inv[1] * u[self.g.face(comp, q)];
                        sum[side] += cell_area * (numerical - exact).powi(2);
                    }
                }
            }
        }
        sum.map(f64::sqrt)
    }
}
fn amplitudes(t: f64, temporal: bool) -> (f64, f64, f64, f64) {
    let scale = if temporal { 0.25 } else { 1.0 };
    let base = if temporal { 0.1 } else { 0.2 };
    let wiggle = if temporal { 0.05 } else { 0.1 };
    (
        scale * (-t).exp() * (1.0 + 0.25 * (4.0 * t).sin()),
        base + wiggle * (3.0 * t).sin(),
        scale * (-t).exp() * (-1.0 - 0.25 * (4.0 * t).sin() + (4.0 * t).cos()),
        3.0 * wiggle * (3.0 * t).cos(),
    )
}
fn pressure_amplitude(t: f64) -> f64 {
    (-2.0 * t).exp() * (1.0 + 0.3 * (5.0 * t).sin())
}
fn q_value(y: f64, asym: bool) -> f64 {
    if y == 0.0 || y == 1.0 {
        0.0
    } else {
        (PI * y).sin().powi(2)
            * if asym {
                1.0 + 0.5 * (PI * y).cos()
            } else {
                1.0
            }
    }
}
fn q_integral(y: f64, asym: bool) -> f64 {
    y / 2.0 - (2.0 * PI * y).sin() / (4.0 * PI)
        + if asym {
            (PI * y).sin() / (8.0 * PI) - (3.0 * PI * y).sin() / (24.0 * PI)
        } else {
            0.0
        }
}

/// Independently evaluated point equations, using the plan's expanded
/// convective formula rather than the Fourier-product constructor above.
fn point_force(x: [f64; 3], t: f64, nu: f64) -> [f64; 3] {
    let [x, y, z] = x;
    let (a, m, ad, md) = amplitudes(t, false);
    let (q, qp, qpp, qppp) = (
        (PI * y).sin().powi(2),
        PI * (2.0 * PI * y).sin(),
        2.0 * PI * PI * (2.0 * PI * y).cos(),
        -4.0 * PI.powi(3) * (2.0 * PI * y).sin(),
    );
    let (p, pp) = (y * (1.0 - y), 1.0 - 2.0 * y);
    let (s, c) = (z.sin(), z.cos());
    let aa = qp * x.sin() - q * (2.0 * x).cos();
    let ax = qp * x.cos() + 2.0 * q * (2.0 * x).sin();
    let ay = qpp * x.sin() - qp * (2.0 * x).cos();
    let b = [aa * s, -q * x.cos() * s, 2.0 * q * (2.0 * x).sin() * c];
    let conv = [
        a * a * ((aa * ax - q * x.cos() * ay) * s * s + 2.0 * q * (2.0 * x).sin() * aa * c * c)
            + a * m * (p * ax - q * x.cos() * pp) * s,
        a * a
            * (q * aa * x.sin() * s * s + q * qp * x.cos().powi(2) * s * s
                - 2.0 * q * q * (2.0 * x).sin() * x.cos() * c * c)
            + a * m * p * q * x.sin() * s,
        a * a
            * (4.0 * q * aa * (2.0 * x).cos()
                - 2.0 * q * qp * x.cos() * (2.0 * x).sin()
                - 4.0 * q * q * (2.0 * x).sin().powi(2))
            * s
            * c
            + 4.0 * a * m * p * q * (2.0 * x).cos() * c,
    ];
    let lap = [
        ((qppp - 2.0 * qp) * x.sin() - (qpp - 5.0 * q) * (2.0 * x).cos()) * s,
        -(qpp - 2.0 * q) * x.cos() * s,
        2.0 * (qpp - 5.0 * q) * (2.0 * x).sin() * c,
    ];
    let hp = pressure_amplitude(t);
    let grad = [
        -hp * (1.0 + y) * x.sin() * z.cos(),
        hp * x.cos() * z.cos(),
        -hp * (1.0 + y) * x.cos() * z.sin(),
    ];
    std::array::from_fn(|k| {
        ad * b[k] + if k == 0 { md * p } else { 0.0 } + conv[k]
            - nu * (a * lap[k] + if k == 0 { -2.0 * m } else { 0.0 })
            + grad[k]
    })
}
fn gauss16() -> Vec<(f64, f64)> {
    let n = 16;
    let mut v = Vec::new();
    for i in 0..n {
        let mut z = (PI * (i as f64 + 0.75) / (n as f64 + 0.5)).cos();
        let mut dp = 0.0;
        for _ in 0..12 {
            let (mut p0, mut p1) = (1.0, z);
            for k in 2..=n {
                let p = ((2 * k - 1) as f64 * z * p1 - (k - 1) as f64 * p0) / k as f64;
                p0 = p1;
                p1 = p;
            }
            dp = n as f64 * (z * p1 - p0) / (z * z - 1.0);
            let next = z - p1 / dp;
            if (next - z).abs() < 1e-16 {
                z = next;
                break;
            }
            z = next;
        }
        v.push((z, 2.0 / ((1.0 - z * z) * dp * dp)));
    }
    v
}
#[test]
fn closed_continuum_face_forces_match_independent_high_order_quadrature() {
    let mut h = Harness::small();
    let op = operator([3, 5, 4], [2.0 * PI, 1.0, 2.0 * PI], 0.15);
    let g = Grid::new(&op);
    let fields = Fields::new(g, false, &mut h);
    let quadrature = gauss16();
    let (b, m, p) = basis(false);
    let bb = convection(&b, &b);
    let bm1 = convection(&b, &m);
    let bm2 = convection(&m, &b);
    for t in [0.0, 1.0 / 768.0, 1.0 / 8.0] {
        let f = fields.continuum_force(t, 0.15, &mut h);
        let (a, mean, ad, md) = amplitudes(t, false);
        for x in [[0.3, 0.2, 0.7], [2.3, 0.85, 4.9]] {
            let reference = point_force(x, t, 0.15);
            for k in 0..3 {
                let symbolic = b[k]
                    .scale(ad)
                    .add(&m[k].scale(md))
                    .add(&bb[k].scale(a * a))
                    .add(&bm1[k].add(&bm2[k]).scale(a * mean))
                    .add(&b[k].laplacian().scale(-0.15 * a))
                    .add(&m[k].laplacian().scale(-0.15 * mean))
                    .add(&p.derivative(k).scale(pressure_amplitude(t)));
                close(symbolic.evaluate(x, &mut h), reference[k], 1e-12);
            }
        }
        for a in 0..3 {
            for q in [[0, 0, 0], [2, 2, 3], [1, 3, 1]] {
                let (lo, hi) = limits(g, a, q);
                let axes = (0..3).filter(|&b| b != a).collect::<Vec<_>>();
                let mut integral = 0.0;
                for &(s, ws) in &quadrature {
                    for &(r, wr) in &quadrature {
                        h.rows(1);
                        let mut x = hi;
                        for (b, v) in [(axes[0], s), (axes[1], r)] {
                            x[b] = 0.5 * ((1.0 - v) * lo[b] + (1.0 + v) * hi[b]);
                        }
                        integral += 0.25 * ws * wr * point_force(x, t, 0.15)[a];
                    }
                }
                close(f[g.face(a, q)], integral, 2e-11);
            }
        }
    }
    let asym = Fields::new(g, true, &mut h);
    let u = asym.autonomous(&mut h);
    assert!(maximum(&g.divergence(&u, &mut h)) < 1e-13);
    eprintln!(
        "HARNESS analytic units={} peak_slots={}",
        h.units, h.peak_slots
    );
}

#[test]
fn asymmetric_closed_initial_faces_preserve_divergence_cuts_and_wall_strain() {
    let mut h = Harness::small();
    let op = operator([16; 3], [2.0 * PI, 1.0, 2.0 * PI], 0.15);
    let g = Grid::new(&op);
    let fields = Fields::new(g, true, &mut h);
    let u = fields.autonomous(&mut h);
    assert!(maximum(&g.divergence(&u, &mut h)) < 1e-13);
    let (_, _, cut) = g.convection(&u, &mut h);
    assert!(cut[0][1] > 0.0 && cut[1][1] < 0.0);
    let ratio = cut[0][1] / (-cut[1][1]);
    close(ratio, 8.55322726275259, 2e-13);
    let source_cfl = g.cfl(&u, 1.0 / 64.0, &mut h);
    assert!(source_cfl <= 0.1863820461389199);
    let (b, m, _) = basis(true);
    for wall in [0.0, 1.0] {
        let x: [f64; 3] = [0.7, wall, 1.2];
        let exact =
            0.25 * if wall == 0.0 { 3.0 * PI * PI } else { PI * PI } * x[0].sin() * x[2].sin()
                + if wall == 0.0 { 0.1 } else { -0.1 };
        close(
            b[0].derivative(1)
                .scale(0.25)
                .add(&m[0].derivative(1).scale(0.1))
                .evaluate(x, &mut h),
            exact,
            1e-12,
        );
    }
    let point = |x: [f64; 3]| {
        let [x, y, z] = x;
        let (s, c) = ((PI * y).sin(), (PI * y).cos());
        let q = s * s * (1.0 + 0.5 * c);
        let qp = 2.0 * PI * s * c * (1.0 + 0.5 * c) - 0.5 * PI * s * s * s;
        [
            0.25 * (qp * x.sin() - q * (2.0 * x).cos()) * z.sin() + 0.1 * y * (1.0 - y),
            -0.25 * q * x.cos() * z.sin(),
            0.5 * q * (2.0 * x).sin() * z.cos(),
        ]
    };
    let gauss = gauss16();
    for a in 0..3 {
        for q in [[0, 0, 0], [15, if a == 1 { 14 } else { 15 }, 15]] {
            let (lo, hi) = limits(g, a, q);
            let axes = (0..3).filter(|&b| b != a).collect::<Vec<_>>();
            let mut integral = 0.0;
            for &(s, ws) in &gauss {
                for &(r, wr) in &gauss {
                    h.rows(1);
                    let mut x = hi;
                    for (b, v) in [(axes[0], s), (axes[1], r)] {
                        x[b] = 0.5 * ((1.0 - v) * lo[b] + (1.0 + v) * hi[b]);
                    }
                    integral += 0.25 * ws * wr * point(x)[a];
                }
            }
            close(u[g.face(a, q)], integral, 1e-12);
        }
    }
    eprintln!(
        "ASYMMETRIC_INITIAL lower_cut={:.17e} upper_cut={:.17e} ratio={ratio:.17e} coordinate_cfl={source_cfl:.17e}",
        cut[0][1], cut[1][1]
    );
}

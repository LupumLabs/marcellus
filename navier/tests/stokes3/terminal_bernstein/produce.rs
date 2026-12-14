//! Untrusted binary64 producer of a packed Bernstein reference on the
//! physical support `q <= N_v`.
//!
//! Galerkin on the support of `u_t + nu A u + Pi B(u, u) = g`,
//! `g = -nu Delta U`, from `u(0) = U`, in the translated sine frame of the
//! checker (row `l` stands for `2 b_l sin(kappa_l · x)`): integrating-factor
//! RK4 (the viscous factor exact, RK4 on the convection) with step `h/12`.
//! The convolution runs in coefficient space over ordered signed pairs of
//! representatives, the derivative on the second factor, a parallel pair
//! skipped, then the physical Leray projector at the output. On each cell a
//! degree-6 Bernstein fit of the 13 sampled states: the end controls are the
//! sampled boundary states, so adjacent cells share them, the five interior
//! controls are least squares. Every control is rounded onto the grid
//! `2^-56/25` along the integer transverse vectors of
//! [`transverse`](super::elevate::transverse), so it is exactly solenoidal;
//! control `0` is the exact packed `U`. The supplier bounds are the
//! checker's convexity sums in binary64, inflated by `10^-9`; `eps_c` is
//! `3/2` of the largest binary64 residual norm over the 13 samples of the
//! rounded curve, all outputs `q <= 2 N_v` included, with a floor of
//! `10^-6`. Deterministic: no randomness, and each output is summed by one
//! thread in a fixed order.
use super::elevate::transverse;
use navier::cartesian::{
    BERNSTEIN_SCHEMA, BernsteinBounds, BernsteinReferenceData, CertificateRational,
    CertificateRefusal, ControlScale, ExactRational3, PhysicalSupport, TerminalProblem3,
};
use std::collections::HashMap;
use std::f64::consts::PI;
use std::num::NonZeroU64;
use std::time::{Duration, Instant};

/// Integration steps per cell; the fit reads the `STEPS + 1` states.
pub const STEPS: usize = 12;
/// `h = 1/CELL_RATE` s.
pub const CELL_RATE: i64 = 100;
pub const EXPONENT: i32 = -56;
pub const DENOMINATOR: u64 = 25;
/// `eps_c = max(MARGIN max_j ||r(s_j)||_2, FLOOR)`.
pub const MARGIN: f64 = 1.5;
pub const FLOOR: f64 = 1e-6;
/// Relative inflation of the binary64 supplier bounds.
pub const INFLATION: f64 = 1e-9;

const BINOMIAL6: [f64; 7] = [1.0, 6.0, 15.0, 20.0, 15.0, 6.0, 1.0];
const BINOMIAL5: [f64; 6] = [1.0, 5.0, 10.0, 10.0, 5.0, 1.0];

/// What the producer measured.
#[derive(Debug, Clone)]
pub struct Report {
    pub threads: usize,
    pub representatives: usize,
    pub outputs: usize,
    pub galerkin_pairs: usize,
    pub pairs: usize,
    pub frame: Duration,
    pub integration: Duration,
    pub fit: Duration,
    pub residual: Duration,
    /// Largest `max_j ||r(s_j)||_2` per cell, binary64.
    pub sampled: Vec<f64>,
    /// Largest rounding move, in grid units.
    pub moved: f64,
}

fn float(x: ExactRational3) -> f64 {
    x.numerator() as f64 / x.denominator() as f64
}

fn dot(a: [f64; 3], b: [f64; 3]) -> f64 {
    a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
}

#[derive(Debug, Clone, Copy)]
struct Pair {
    p: u32,
    q: u32,
    /// `s_p`: `(kappa_q · b_p) b_q = s_p (kappa_rq · b_rp) b_rq` with `b` on
    /// the representatives.
    sign: f64,
}

/// Outputs, the support rows first, and their pairs.
struct Frame {
    rows: usize,
    kappa: Vec<[f64; 3]>,
    waves: Vec<[f64; 3]>,
    norms: Vec<f64>,
    offsets: Vec<usize>,
    pairs: Vec<Pair>,
    threads: usize,
}

fn positive(l: [i64; 3]) -> bool {
    l.iter().find(|x| **x != 0).is_some_and(|x| *x > 0)
}

impl Frame {
    fn new(support: &PhysicalSupport) -> Self {
        let (frequencies, waves) = (support.frequencies(), support.waves());
        let rows = frequencies.len();
        let scale = PI / support.wave_denominator() as f64;
        let mut index: HashMap<[i64; 3], usize> = HashMap::new();
        let mut output_waves: Vec<[i64; 3]> = Vec::new();
        for (l, n) in frequencies.iter().zip(waves) {
            index.insert(*l, output_waves.len());
            output_waves.push(*n);
        }
        let mut grouped: Vec<Vec<Pair>> = vec![Vec::new(); rows];
        let signed: Vec<(usize, i64)> = (0..rows).flat_map(|r| [(r, 1), (r, -1)]).collect();
        for &(rp, sp) in &signed {
            let (lp, np) = (frequencies[rp], waves[rp]);
            for &(rq, sq) in &signed {
                let (lq, nq) = (frequencies[rq], waves[rq]);
                let l: [i64; 3] = std::array::from_fn(|a| sp * lp[a] + sq * lq[a]);
                if !positive(l) {
                    continue;
                }
                let cross = [
                    lp[1] * lq[2] - lp[2] * lq[1],
                    lp[2] * lq[0] - lp[0] * lq[2],
                    lp[0] * lq[1] - lp[1] * lq[0],
                ];
                if cross == [0; 3] {
                    continue;
                }
                let o = *index.entry(l).or_insert_with(|| {
                    output_waves.push(std::array::from_fn(|a| sp * np[a] + sq * nq[a]));
                    grouped.push(Vec::new());
                    output_waves.len() - 1
                });
                grouped[o].push(Pair {
                    p: rp as u32,
                    q: rq as u32,
                    sign: sp as f64,
                });
            }
        }
        let mut offsets = vec![0];
        let mut pairs = Vec::new();
        for group in grouped {
            pairs.extend(group);
            offsets.push(pairs.len());
        }
        let waves_f: Vec<[f64; 3]> = output_waves.iter().map(|n| n.map(|x| x as f64)).collect();
        Self {
            rows,
            kappa: waves.iter().map(|n| n.map(|x| scale * x as f64)).collect(),
            norms: waves_f.iter().map(|n| dot(*n, *n)).collect(),
            waves: waves_f,
            offsets,
            pairs,
            threads: std::thread::available_parallelism().map_or(1, |n| n.get()),
        }
    }

    fn outputs(&self) -> usize {
        self.waves.len()
    }

    /// `out[o] = Pi_o sum_(p+q=o) (kappa_q · b_p) b_q` for `o < out.len()`.
    fn convolve(&self, b: &[[f64; 3]], out: &mut [[f64; 3]]) {
        let outputs = out.len();
        let total = self.offsets[outputs];
        let mut bounds = vec![0];
        for t in 1..self.threads {
            let target = total * t / self.threads;
            let o = self.offsets[..=outputs].partition_point(|x| *x < target);
            bounds.push(o.max(*bounds.last().unwrap()).min(outputs));
        }
        bounds.push(outputs);
        std::thread::scope(|scope| {
            let mut rest = out;
            for window in bounds.windows(2) {
                let (chunk, tail) = rest.split_at_mut(window[1] - window[0]);
                rest = tail;
                let start = window[0];
                scope.spawn(move || {
                    for (i, slot) in chunk.iter_mut().enumerate() {
                        let o = start + i;
                        let mut acc = [0.0_f64; 3];
                        for pair in &self.pairs[self.offsets[o]..self.offsets[o + 1]] {
                            let bp = b[pair.p as usize];
                            let (kq, bq) = (self.kappa[pair.q as usize], b[pair.q as usize]);
                            let weight = pair.sign * dot(kq, bp);
                            for a in 0..3 {
                                acc[a] += weight * bq[a];
                            }
                        }
                        let n = self.waves[o];
                        let along = dot(n, acc) / self.norms[o];
                        *slot = std::array::from_fn(|a| acc[a] - along * n[a]);
                    }
                });
            }
        });
    }
}

/// `(A^T A)^(-1) A^T` with `A_(j, i) = B_(i+1)(j/STEPS)`: the five interior
/// controls from the 13 samples less the end contributions.
fn interior_fit(basis: &[[f64; 7]]) -> [[f64; STEPS + 1]; 5] {
    let mut g = [[0.0_f64; 5]; 5];
    let mut rhs = [[0.0_f64; STEPS + 1]; 5];
    for (j, row) in basis.iter().enumerate() {
        for i in 0..5 {
            rhs[i][j] = row[i + 1];
            for k in 0..5 {
                g[i][k] += row[i + 1] * row[k + 1];
            }
        }
    }
    // Gaussian elimination with partial pivoting on `[G | A^T]`.
    for c in 0..5 {
        let pivot = (c..5)
            .max_by(|a, b| g[*a][c].abs().total_cmp(&g[*b][c].abs()))
            .unwrap();
        g.swap(c, pivot);
        rhs.swap(c, pivot);
        let pivot_g = g[c];
        let pivot_rhs = rhs[c];
        for r in 0..5 {
            if r != c {
                let f = g[r][c] / pivot_g[c];
                for (entry, pivot_entry) in g[r].iter_mut().zip(&pivot_g) {
                    *entry -= f * pivot_entry;
                }
                for (entry, pivot_entry) in rhs[r].iter_mut().zip(&pivot_rhs) {
                    *entry -= f * pivot_entry;
                }
            }
        }
    }
    for (row, pivot) in rhs.iter_mut().zip(g.iter().enumerate().map(|(i, g)| g[i])) {
        for x in row.iter_mut() {
            *x /= pivot;
        }
    }
    rhs
}

/// The nearest point `a1 b1 + a2 b2`, integer `a`, of `c/unit`.
fn round(c: [f64; 3], n: [i64; 3], unit: f64, moved: &mut f64) -> [i64; 3] {
    let t = c.map(|x| x / unit);
    let mut out = [0_i64; 3];
    for b in transverse(n) {
        let bf = b.map(|x| x as f64);
        let coordinate = (dot(t, bf) / dot(bf, bf)).round();
        assert!(coordinate.abs() < 9.0e18, "control {c:?} leaves the grid");
        let coordinate = coordinate as i64;
        for (slot, y) in out.iter_mut().zip(b) {
            *slot = coordinate
                .checked_mul(y)
                .and_then(|x| slot.checked_add(x))
                .expect("a packed control leaves i64");
        }
    }
    let divergence: i128 = (0..3).map(|a| i128::from(n[a]) * i128::from(out[a])).sum();
    assert_eq!(divergence, 0);
    for a in 0..3 {
        *moved = moved.max((out[a] as f64 - t[a]).abs());
    }
    out
}

/// The exact packed `U`: `s v_j/2` on the row of `k_j = s rep`.
fn datum(
    problem: &TerminalProblem3,
    support: &PhysicalSupport,
    scale: ControlScale,
) -> Vec<[i64; 3]> {
    let mut out = vec![[0_i64; 3]; support.frequencies().len()];
    for mode in problem.modes() {
        let sine = mode.sine();
        let k = sine.frequency().map(i64::from);
        let (rep, sign) = if positive(k) {
            (k, 1)
        } else {
            (k.map(|x| -x), -1)
        };
        let row = support
            .frequencies()
            .iter()
            .position(|f| *f == rep)
            .unwrap();
        for (slot, v) in out[row].iter_mut().zip(sine.velocity()) {
            let half = CertificateRational::new(
                i128::from(sign) * v.numerator(),
                2 * v.denominator() as u128,
            )
            .unwrap();
            *slot = scale.pack(&half).unwrap();
        }
    }
    out
}

fn bernstein(s: f64) -> ([f64; 7], [f64; 6]) {
    (
        std::array::from_fn(|k| BINOMIAL6[k] * s.powi(k as i32) * (1.0 - s).powi(6 - k as i32)),
        std::array::from_fn(|k| BINOMIAL5[k] * s.powi(k as i32) * (1.0 - s).powi(5 - k as i32)),
    )
}

/// The reference on `q <= radius`, `cells` cells of width `1/100` from
/// `t = 0`, sealed, and what the producer measured.
pub fn produce(
    problem: &TerminalProblem3,
    radius: u32,
    cells: usize,
) -> Result<(BernsteinReferenceData, Report), CertificateRefusal> {
    let start = Instant::now();
    let support = PhysicalSupport::new(problem, radius).unwrap();
    let frame = Frame::new(&support);
    let rows = frame.rows;
    let frame_time = start.elapsed();
    let scale = ControlScale::new(EXPONENT, NonZeroU64::new(DENOMINATOR).unwrap()).unwrap();
    let unit = 2.0_f64.powi(EXPONENT) / DENOMINATOR as f64;
    let nu = float(problem.viscosity());
    let volume: f64 = problem.lengths().into_iter().map(float).product();
    let width = 1.0 / CELL_RATE as f64;
    let dt = width / STEPS as f64;
    let packed_datum = datum(problem, &support, scale);
    let u: Vec<[f64; 3]> = packed_datum
        .iter()
        .map(|m| m.map(|x| x as f64 * unit))
        .collect();
    let decay: Vec<f64> = frame.kappa.iter().map(|k| nu * dot(*k, *k)).collect();
    let full: Vec<f64> = decay.iter().map(|d| (-d * dt).exp()).collect();
    let half: Vec<f64> = decay.iter().map(|d| (-d * dt / 2.0).exp()).collect();

    // `h N(y) = -h Pi B(y + U, y + U)` on the support rows.
    let mut scratch = vec![[0.0; 3]; rows];
    let mut work = vec![[0.0; 3]; rows];
    let rate = |y: &[[f64; 3]], out: &mut Vec<[f64; 3]>, scratch: &mut Vec<[f64; 3]>| {
        for ((s, y), u) in scratch.iter_mut().zip(y).zip(&u) {
            *s = std::array::from_fn(|a| y[a] + u[a]);
        }
        frame.convolve(scratch, out);
        for x in out.iter_mut() {
            *x = x.map(|x| -dt * x);
        }
    };
    let mut step = |y: &mut Vec<[f64; 3]>| {
        let (mut k1, mut k2, mut k3, mut k4) = (
            vec![[0.0; 3]; rows],
            vec![[0.0; 3]; rows],
            vec![[0.0; 3]; rows],
            vec![[0.0; 3]; rows],
        );
        rate(y, &mut k1, &mut scratch);
        for r in 0..rows {
            work[r] = std::array::from_fn(|a| half[r] * (y[r][a] + k1[r][a] / 2.0));
        }
        rate(&work, &mut k2, &mut scratch);
        for r in 0..rows {
            work[r] = std::array::from_fn(|a| half[r] * y[r][a] + k2[r][a] / 2.0);
        }
        rate(&work, &mut k3, &mut scratch);
        for r in 0..rows {
            work[r] = std::array::from_fn(|a| full[r] * y[r][a] + half[r] * k3[r][a]);
        }
        rate(&work, &mut k4, &mut scratch);
        for r in 0..rows {
            y[r] = std::array::from_fn(|a| {
                full[r] * y[r][a]
                    + (full[r] * k1[r][a] + 2.0 * half[r] * (k2[r][a] + k3[r][a]) + k4[r][a]) / 6.0
            });
        }
    };

    let samples: Vec<([f64; 7], [f64; 6])> = (0..=STEPS)
        .map(|j| bernstein(j as f64 / STEPS as f64))
        .collect();
    let basis: Vec<[f64; 7]> = samples.iter().map(|(b, _)| *b).collect();
    let fit = interior_fit(&basis);
    let mut controls = vec![[0_i64; 3]; (6 * cells + 1) * rows];
    controls[..rows].copy_from_slice(&packed_datum);
    let mut y = vec![[0.0_f64; 3]; rows];
    let mut states = vec![u.clone()];
    let (mut integration, mut fitting, mut residual) =
        (Duration::ZERO, Duration::ZERO, Duration::ZERO);
    let mut moved = 0.0_f64;
    let mut sampled = Vec::with_capacity(cells);
    let mut defects = Vec::with_capacity(cells);
    let outputs = frame.outputs();
    let mut convolution = vec![[0.0; 3]; outputs];
    for cell in 0..cells {
        let clock = Instant::now();
        states.truncate(1);
        for _ in 0..STEPS {
            step(&mut y);
            states.push(
                y.iter()
                    .zip(&u)
                    .map(|(y, u)| std::array::from_fn(|a| y[a] + u[a]))
                    .collect(),
            );
        }
        integration += clock.elapsed();
        let clock = Instant::now();
        for r in 0..rows {
            let n = support.waves()[r];
            for i in 0..5 {
                let c: [f64; 3] = std::array::from_fn(|a| {
                    let (first, last) = (states[0][r][a], states[STEPS][r][a]);
                    (0..=STEPS)
                        .map(|j| {
                            fit[i][j] * (states[j][r][a] - basis[j][0] * first - basis[j][6] * last)
                        })
                        .sum()
                });
                controls[(6 * cell + i + 1) * rows + r] = round(c, n, unit, &mut moved);
            }
            controls[(6 * cell + 6) * rows + r] = round(states[STEPS][r], n, unit, &mut moved);
        }
        fitting += clock.elapsed();
        let clock = Instant::now();
        let window = &controls[6 * cell * rows..(6 * cell + 7) * rows];
        let mut largest = 0.0_f64;
        for (b6, b5) in &samples {
            let mut v = vec![[0.0; 3]; rows];
            let mut dv = vec![[0.0; 3]; rows];
            for r in 0..rows {
                for a in 0..3 {
                    let m = |k: usize| window[k * rows + r][a];
                    v[r][a] = (0..7).map(|k| b6[k] * m(k) as f64).sum::<f64>() * unit;
                    dv[r][a] = (0..6)
                        .map(|k| b5[k] * (i128::from(m(k + 1)) - i128::from(m(k))) as f64)
                        .sum::<f64>()
                        * unit
                        * 6.0
                        / width;
                }
            }
            frame.convolve(&v, &mut convolution);
            let mut square = 0.0_f64;
            for (o, c) in convolution.iter().enumerate() {
                let r: [f64; 3] = if o < rows {
                    std::array::from_fn(|a| c[a] + dv[o][a] + decay[o] * (v[o][a] - u[o][a]))
                } else {
                    *c
                };
                square += dot(r, r);
            }
            largest = largest.max((2.0 * volume * square).sqrt());
        }
        sampled.push(largest);
        defects.push(
            CertificateRational::from_binary64((MARGIN * largest).max(FLOOR).to_bits()).unwrap(),
        );
        residual += clock.elapsed();
        states.swap(0, STEPS);
    }

    let weights: Vec<[f64; 3]> = support
        .waves()
        .iter()
        .map(|n| {
            let q = PI / support.wave_denominator() as f64
                * (dot(n.map(|x| x as f64), n.map(|x| x as f64))).sqrt();
            let e = (q / 50.0).exp();
            [e, q * e, q]
        })
        .collect();
    let sums: Vec<[f64; 3]> = controls
        .chunks_exact(rows)
        .map(|row| {
            let mut sums = [0.0_f64; 3];
            for (w, m) in weights.iter().zip(row) {
                let norm = m.iter().map(|x| (*x as f64).powi(2)).sum::<f64>().sqrt() * unit;
                for (sum, w) in sums.iter_mut().zip(w) {
                    *sum += w * norm;
                }
            }
            sums
        })
        .collect();
    let supply = |x: f64| {
        CertificateRational::from_binary64((2.0 * x * (1.0 + INFLATION)).to_bits()).unwrap()
    };
    let bounds = sums
        .windows(7)
        .step_by(6)
        .map(|window| {
            let largest = |i: usize| window.iter().map(|s| s[i]).fold(0.0, f64::max);
            BernsteinBounds {
                velocity: supply(largest(0)),
                derivative: supply(largest(1)),
                base: supply(largest(2)),
            }
        })
        .collect();
    let mut data = BernsteinReferenceData {
        schema: BERNSTEIN_SCHEMA.to_owned(),
        problem: problem.id().as_bytes().to_vec(),
        support: radius,
        cells: cells as u32,
        width: CertificateRational::new(1, CELL_RATE as u128).unwrap(),
        horizon: CertificateRational::new(cells as i128, CELL_RATE as u128).unwrap(),
        analytic_radius: CertificateRational::new(1, 50).unwrap(),
        scale,
        modes: support.frequencies().to_vec(),
        controls,
        bounds,
        defects,
        digest: [0; 32],
    };
    data.digest = data.record_digest()?;
    let report = Report {
        threads: frame.threads,
        representatives: rows,
        outputs,
        galerkin_pairs: frame.offsets[rows],
        pairs: frame.pairs.len(),
        frame: frame_time,
        integration,
        fit: fitting,
        residual,
        sampled,
        moved,
    };
    Ok((data, report))
}

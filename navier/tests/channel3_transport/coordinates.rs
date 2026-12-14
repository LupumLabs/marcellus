use super::*;
use exact::{D, Work};
use resources::Harness;

pub(super) struct ExactSpatial {
    pub convection: D,
    pub viscous: D,
    pub gradient: D,
    pub cuts: [D; 2],
    pub rounded_average_convection: Option<D>,
}

/// Coordinate MAC equations. No production indexing, topology or spatial
/// operator is called by this reference.
#[derive(Clone, Copy, Debug)]
pub(super) struct Grid {
    pub shape: [usize; 3],
    pub n: usize,
    pub m: usize,
    pub inv: [f64; 3],
    pub rates: [f64; 3],
    pub volume: f64,
}
impl Grid {
    pub(super) fn boundary_words(
        self,
        u: &[f64],
        a: usize,
        q: [usize; 3],
        b: usize,
        forward: bool,
    ) -> [[f64; 2]; 2] {
        let mut lo = q.map(|v| v as isize);
        if !forward {
            lo[b] -= 1;
        }
        let rows = self.shape[1] - usize::from(a == 1);
        if b == 1 && ((!forward && q[1] == 0) || (forward && q[1] + 1 == rows)) {
            return if a == 1 {
                [[u[self.face(a, q)], 0.0]; 2]
            } else {
                [[0.0; 2]; 2]
            };
        }
        let mut hi = lo;
        hi[b] += 1;
        let mut across = lo;
        across[a] += 1;
        [
            [self.word(u, b, lo), self.word(u, b, across)],
            [self.word(u, a, lo), self.word(u, a, hi)],
        ]
    }
    pub fn exact_spatial(
        self,
        u: &[f64],
        p: &[f64],
        a: usize,
        q: [usize; 3],
        w: &Work,
        rounded_averages: bool,
    ) -> ExactSpatial {
        let k = self.face(a, q);
        let mut convection = w.word(0.0);
        let mut viscous = w.word(0.0);
        let mut cuts = [w.word(0.0), w.word(0.0)];
        let mut rounded = rounded_averages.then(|| w.word(0.0));
        for b in 0..3 {
            for forward in [false, true] {
                let words = self.boundary_words(u, a, q, b, forward);
                let speed = w.word(words[0][0]).add(&w.word(words[0][1])).scale(-1);
                let carried = w.word(words[1][0]).add(&w.word(words[1][1])).scale(-1);
                let flux = speed.mul(&carried).mul(&w.word(self.inv[b]));
                let flux = if forward { flux } else { flux.neg() };
                convection = convection.add(&flux);
                if a == 1
                    && b == 1
                    && ((!forward && q[1] == 0) || (forward && q[1] + 2 == self.shape[1]))
                {
                    cuts[usize::from(forward)] = flux.mul(&w.word(self.volume)).neg();
                }
                if let Some(rounded) = &mut rounded {
                    // Diagnostic only. For the captured bounded normal words,
                    // rounding the half sum commutes with exact binary scaling.
                    let speed = 0.5 * (words[0][0] + words[0][1]);
                    let carried = 0.5 * (words[1][0] + words[1][1]);
                    assert!(speed.is_finite() && carried.is_finite());
                    let flux = w
                        .word(speed)
                        .mul(&w.word(carried))
                        .mul(&w.word(self.inv[b]));
                    *rounded = rounded.add(&if forward { flux } else { flux.neg() });
                }
            }
            let mut back = q.map(|v| v as isize);
            let mut ahead = back;
            back[b] -= 1;
            ahead[b] += 1;
            let rows = self.shape[1] - usize::from(a == 1);
            let low = if b == 1 && q[1] == 0 && a != 1 {
                -u[k]
            } else {
                self.word(u, a, back)
            };
            let high = if b == 1 && q[1] + 1 == rows && a != 1 {
                -u[k]
            } else {
                self.word(u, a, ahead)
            };
            let second = w
                .word(high)
                .add(&w.word(low))
                .add(&w.word(u[k]).integer(-2));
            viscous = viscous.add(&second.mul(&w.word(self.rates[b])));
        }
        let mut next = q;
        next[a] = (next[a] + 1) % self.shape[a];
        let gradient = w
            .word(p[self.cell(next)])
            .sub(&w.word(p[self.cell(q)]))
            .mul(&w.word(self.inv[a]));
        ExactSpatial {
            convection,
            viscous,
            gradient,
            cuts,
            rounded_average_convection: rounded,
        }
    }
    pub fn exact_divergence(self, u: &[f64], q: [usize; 3], w: &Work) -> D {
        let q = q.map(|v| v as isize);
        let mut result = w.word(0.0);
        for a in 0..3 {
            let mut back = q;
            back[a] -= 1;
            let jump = w
                .word(self.word(u, a, q))
                .sub(&w.word(self.word(u, a, back)));
            result = result.add(&jump.mul(&w.word(self.inv[a])));
        }
        result
    }
    pub fn new(op: &ChannelStokes3) -> Self {
        let [nx, ny, nz] = op.shape();
        Self {
            shape: [nx, ny, nz],
            n: nx * ny * nz,
            m: nx * nz * (3 * ny - 1),
            inv: op.inverse_spacing(),
            rates: op.rates(),
            volume: op.volume(),
        }
    }
    pub fn cell(self, q: [usize; 3]) -> usize {
        q[0] + self.shape[0] * (q[1] + self.shape[1] * q[2])
    }
    pub fn face(self, a: usize, q: [usize; 3]) -> usize {
        let [nx, ny, nz] = self.shape;
        match a {
            0 => self.cell(q),
            1 => self.n + q[0] + nx * (q[1] + (ny - 1) * q[2]),
            2 => self.n + nx * (ny - 1) * nz + self.cell(q),
            _ => panic!("component"),
        }
    }
    pub fn each(self, mut f: impl FnMut(usize, usize, [usize; 3])) {
        for a in 0..3 {
            for z in 0..self.shape[2] {
                for y in 0..self.shape[1] - usize::from(a == 1) {
                    for x in 0..self.shape[0] {
                        let q = [x, y, z];
                        f(self.face(a, q), a, q);
                    }
                }
            }
        }
    }
    fn word(self, u: &[f64], a: usize, q: [isize; 3]) -> f64 {
        let ny = self.shape[1] as isize;
        if q[1] < 0 || q[1] >= ny - isize::from(a == 1) {
            return 0.0;
        }
        let r = [
            q[0].rem_euclid(self.shape[0] as isize) as usize,
            q[1] as usize,
            q[2].rem_euclid(self.shape[2] as isize) as usize,
        ];
        u[self.face(a, r)]
    }
    /// (advector, transported) at a positive dual boundary.
    fn boundary(self, u: &[f64], a: usize, q: [usize; 3], b: usize, forward: bool) -> (f64, f64) {
        let mut lo = q.map(|v| v as isize);
        if !forward {
            lo[b] -= 1;
        }
        if b == 1 {
            let rows = self.shape[1] - usize::from(a == 1);
            if (!forward && q[1] == 0) || (forward && q[1] + 1 == rows) {
                return if a == 1 {
                    let half = 0.5 * u[self.face(a, q)];
                    (half, half)
                } else {
                    (0.0, 0.0)
                };
            }
        }
        let mut hi = lo;
        hi[b] += 1;
        let mut across = lo;
        across[a] += 1;
        (
            0.5 * (self.word(u, b, lo) + self.word(u, b, across)),
            0.5 * (self.word(u, a, lo) + self.word(u, a, hi)),
        )
    }
    pub fn convection(self, u: &[f64], h: &mut Harness) -> (Vec<f64>, Vec<f64>, [[f64; 3]; 2]) {
        let mut c = h.zeros(self.m);
        let mut d = h.zeros(self.m);
        let mut cut = [[0.0; 3]; 2];
        self.each(|k, a, q| {
            for b in 0..3 {
                for forward in [false, true] {
                    h.rows(1);
                    let (speed, carried) = self.boundary(u, a, q, b, forward);
                    let sign = if forward { 1.0 } else { -1.0 };
                    c[k] += sign * self.inv[b] * speed * carried;
                    d[k] += sign * self.inv[b] * speed;
                    if a == 1
                        && b == 1
                        && ((!forward && q[1] == 0) || (forward && q[1] + 2 == self.shape[1]))
                    {
                        let side = usize::from(forward);
                        cut[side][1] -= sign * self.volume * self.inv[1] * speed * carried;
                    }
                }
            }
        });
        (c, d, cut)
    }
    pub fn cfl(self, u: &[f64], dt: f64, h: &mut Harness) -> f64 {
        let mut max = 0.0_f64;
        self.each(|_, a, q| {
            let mut sum = 0.0;
            for b in 0..3 {
                h.rows(2);
                sum += self.inv[b]
                    * (self.boundary(u, a, q, b, true).0.max(0.0)
                        + (-self.boundary(u, a, q, b, false).0).max(0.0));
            }
            max = max.max(dt * sum);
        });
        max
    }
    pub fn divergence(self, u: &[f64], h: &mut Harness) -> Vec<f64> {
        let mut d = h.zeros(self.n);
        let [nx, ny, nz] = self.shape;
        for z in 0..nz {
            for y in 0..ny {
                for x in 0..nx {
                    h.rows(1);
                    let q = [x as isize, y as isize, z as isize];
                    let mut value = 0.0;
                    for a in 0..3 {
                        let mut back = q;
                        back[a] -= 1;
                        value += self.inv[a] * (self.word(u, a, q) - self.word(u, a, back));
                    }
                    d[self.cell([x, y, z])] = value;
                }
            }
        }
        d
    }
    pub fn gradient(self, p: &[f64], h: &mut Harness) -> Vec<f64> {
        let mut g = h.zeros(self.m);
        self.each(|k, a, q| {
            h.rows(1);
            let mut next = q;
            next[a] = (next[a] + 1) % self.shape[a];
            g[k] = self.inv[a] * (p[self.cell(next)] - p[self.cell(q)]);
        });
        g
    }
    pub fn viscous(self, u: &[f64], h: &mut Harness) -> Vec<f64> {
        let mut l = h.zeros(self.m);
        self.each(|k, a, q| {
            for b in 0..3 {
                h.rows(1);
                let mut back = q.map(|v| v as isize);
                let mut ahead = back;
                back[b] -= 1;
                ahead[b] += 1;
                let rows = self.shape[1] - usize::from(a == 1);
                let low = if b == 1 && q[1] == 0 && a != 1 {
                    -u[k]
                } else {
                    self.word(u, a, back)
                };
                let high = if b == 1 && q[1] + 1 == rows && a != 1 {
                    -u[k]
                } else {
                    self.word(u, a, ahead)
                };
                l[k] += self.rates[b] * (high - 2.0 * u[k] + low);
            }
        });
        l
    }
    /// Exact integer accumulation for the bounded multiples-of-1/8 stencil
    /// fixture, including independently rounded stored viscous rate words.
    pub fn dyadic_viscous(self, u: &[f64], h: &mut Harness) -> Vec<f64> {
        let decode = |v: f64| {
            assert!(v.is_normal() && v > 0.0);
            let bits = v.to_bits();
            (
                ((bits & ((1_u64 << 52) - 1)) | (1_u64 << 52)) as i128,
                ((bits >> 52) & 2047) as i32 - 1023 - 52,
            )
        };
        let rates = self.rates.map(decode);
        let common = rates.iter().map(|v| v.1).min().unwrap();
        let integer = |v: f64| {
            let scaled = 8.0 * v;
            assert_eq!(scaled, scaled.round());
            scaled as i128
        };
        let mut result = h.zeros(self.m);
        self.each(|k, a, q| {
            let mut numerator = 0_i128;
            for (b, &(mantissa, exponent)) in rates.iter().enumerate() {
                h.rows(1);
                let mut back = q.map(|v| v as isize);
                let mut ahead = back;
                back[b] -= 1;
                ahead[b] += 1;
                let rows = self.shape[1] - usize::from(a == 1);
                let low = if b == 1 && q[1] == 0 && a != 1 {
                    -u[k]
                } else {
                    self.word(u, a, back)
                };
                let high = if b == 1 && q[1] + 1 == rows && a != 1 {
                    -u[k]
                } else {
                    self.word(u, a, ahead)
                };
                let jump = integer(high) - 2 * integer(u[k]) + integer(low);
                numerator = numerator
                    .checked_add(
                        (mantissa * jump)
                            .checked_shl((exponent - common) as u32)
                            .unwrap(),
                    )
                    .unwrap();
            }
            result[k] = (numerator as f64) * 2.0_f64.powi(common - 3);
        });
        result
    }
    pub fn loss(self, u: &[f64], h: &mut Harness) -> (f64, f64, [[f64; 3]; 2], [[f64; 3]; 2]) {
        let (mut interior, mut wall) = (0.0, 0.0);
        let mut momentum = [[0.0; 3]; 2];
        let mut abs = [[0.0; 3]; 2];
        self.each(|k, a, q| {
            for b in 0..3 {
                h.rows(1);
                let mut next = q;
                if b == 1 && q[1] + 1 == self.shape[1] - usize::from(a == 1) {
                    continue;
                }
                next[b] = (next[b] + 1) % self.shape[b];
                interior += self.volume * self.rates[b] * (u[self.face(a, next)] - u[k]).powi(2);
            }
            let coeff = if a == 1 { 1.0 } else { 2.0 };
            for (side, touch) in [
                (0, q[1] == 0),
                (1, q[1] + 1 == self.shape[1] - usize::from(a == 1)),
            ] {
                h.rows(1);
                if touch {
                    let m = -self.volume * coeff * self.rates[1] * u[k];
                    momentum[side][a] += m;
                    abs[side][a] += m.abs();
                    wall -= m * u[k];
                }
            }
        });
        (interior, wall, momentum, abs)
    }
    pub fn inherited(self, d: &[f64], a: usize, q: [usize; 3]) -> f64 {
        let mut head = q;
        head[a] = (head[a] + 1) % self.shape[a];
        0.5 * (d[self.cell(q)] + d[self.cell(head)])
    }
}

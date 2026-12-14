//! Exact algebraic and numerical companions for `FourierClassicalSynthesisHypotheses.lean`.

use num_bigint::BigInt;
use num_rational::BigRational;

#[derive(Clone, Copy, Debug)]
struct Complex64 {
    re: f64,
    im: f64,
}

impl Complex64 {
    const ZERO: Self = Self { re: 0.0, im: 0.0 };
    fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }
    fn exp_i(theta: f64) -> Self {
        Self {
            re: theta.cos(),
            im: theta.sin(),
        }
    }
    fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }
    fn add(self, o: Self) -> Self {
        Self {
            re: self.re + o.re,
            im: self.im + o.im,
        }
    }
    fn sub(self, o: Self) -> Self {
        Self {
            re: self.re - o.re,
            im: self.im - o.im,
        }
    }
    fn mul(self, o: Self) -> Self {
        Self {
            re: self.re * o.re - self.im * o.im,
            im: self.re * o.im + self.im * o.re,
        }
    }
    fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }
}

type Wave = [i32; 3];

fn q_vec(k: Wave) -> [f64; 3] {
    let q = 2.0 * std::f64::consts::PI;
    [q * k[0] as f64, q * k[1] as f64, q * k[2] as f64]
}

/// Six-mode genuinely 3D, Hermitian, solenoidal, non-shear velocity field on `T_1^3`:
/// `u(x) = (1/8) * (cos(2*pi*y) + cos(2*pi*z), cos(2*pi*z) + cos(2*pi*x), cos(2*pi*x) + cos(2*pi*y))`.
fn six_mode_field() -> Vec<(Wave, [Complex64; 3])> {
    let c = Complex64::new(1.0 / 16.0, 0.0);
    let z = Complex64::ZERO;
    vec![
        ([1, 0, 0], [z, c, c]),
        ([-1, 0, 0], [z, c, c]),
        ([0, 1, 0], [c, z, c]),
        ([0, -1, 0], [c, z, c]),
        ([0, 0, 1], [c, c, z]),
        ([0, 0, -1], [c, c, z]),
    ]
}

fn convolve_modes(
    modes: &[(Wave, [Complex64; 3])],
) -> std::collections::BTreeMap<Wave, [Complex64; 3]> {
    let mut conv = std::collections::BTreeMap::<Wave, [Complex64; 3]>::new();
    for &(p, a_p) in modes {
        for &(l, a_l) in modes {
            let k = [p[0] + l[0], p[1] + l[1], p[2] + l[2]];
            let ql = q_vec(l);
            let mut coeff = Complex64::ZERO;
            for j in 0..3 {
                let iq = Complex64::new(0.0, ql[j]);
                coeff = coeff.add(a_p[j].mul(iq));
            }
            let entry = conv.entry(k).or_insert([Complex64::ZERO; 3]);
            for i in 0..3 {
                entry[i] = entry[i].add(coeff.mul(a_l[i]));
            }
        }
    }
    conv
}

#[test]
fn six_mode_hermitian_solenoidal_cauchy_product_and_pressure_leray_identity() {
    let modes = six_mode_field();
    for &(k, a_k) in &modes {
        let neg_k = [-k[0], -k[1], -k[2]];
        let a_neg = modes.iter().find(|&&(m, _)| m == neg_k).unwrap().1;
        for i in 0..3 {
            assert!((a_neg[i].re - a_k[i].conj().re).abs() < 1e-15);
            assert!((a_neg[i].im - a_k[i].conj().im).abs() < 1e-15);
        }
        let qk = q_vec(k);
        let mut dot = Complex64::ZERO;
        for j in 0..3 {
            dot = dot.add(a_k[j].scale(qk[j]));
        }
        assert!(dot.re.abs() < 1e-15 && dot.im.abs() < 1e-15);
    }

    let conv = convolve_modes(&modes);

    let zero_mode = conv
        .get(&[0, 0, 0])
        .copied()
        .unwrap_or([Complex64::ZERO; 3]);
    for z in zero_mode {
        assert!(z.re.abs() < 1e-14 && z.im.abs() < 1e-14);
    }

    let x = [0.17_f64, 0.31_f64, 0.63_f64];
    let eval_vec = |table: &[(Wave, [Complex64; 3])], pt: [f64; 3]| -> [Complex64; 3] {
        let mut out = [Complex64::ZERO; 3];
        for &(k, v) in table {
            let qk = q_vec(k);
            let phase = qk[0] * pt[0] + qk[1] * pt[1] + qk[2] * pt[2];
            let e = Complex64::exp_i(phase);
            for i in 0..3 {
                out[i] = out[i].add(v[i].mul(e));
            }
        }
        out
    };

    let u_x = eval_vec(&modes, x);
    let u_shift = eval_vec(&modes, [x[0] + 3.0, x[1] - 2.0, x[2] + 5.0]);
    for i in 0..3 {
        assert!(u_x[i].im.abs() < 1e-14, "Hermitian field must be real");
        assert!((u_x[i].re - u_shift[i].re).abs() < 1e-13, "1-periodicity");
    }

    let mut du = [[Complex64::ZERO; 3]; 3];
    for (j, du_j) in du.iter_mut().enumerate() {
        let deriv_modes: Vec<(Wave, [Complex64; 3])> = modes
            .iter()
            .map(|&(k, v)| {
                let iq = Complex64::new(0.0, q_vec(k)[j]);
                (k, [v[0].mul(iq), v[1].mul(iq), v[2].mul(iq)])
            })
            .collect();
        *du_j = eval_vec(&deriv_modes, x);
    }
    let div_u = du[0][0].add(du[1][1]).add(du[2][2]);
    assert!(div_u.re.abs() < 1e-14 && div_u.im.abs() < 1e-14);

    let conv_vec: Vec<(Wave, [Complex64; 3])> = conv.iter().map(|(&k, &v)| (k, v)).collect();
    let synth_conv = eval_vec(&conv_vec, x);
    for i in 0..3 {
        let mut prod = Complex64::ZERO;
        for j in 0..3 {
            prod = prod.add(u_x[j].mul(du[j][i]));
        }
        assert!((prod.re - synth_conv[i].re).abs() < 1e-13);
        assert!((prod.im - synth_conv[i].im).abs() < 1e-13);
    }

    // Verify `(u.grad)u + grad p == leray(conv)` using the exact Navier-Stokes sign
    // `p_k = (+I / |q_k|^2) * (q_k . h_k)`.
    let mut grad_p = [Complex64::ZERO; 3];
    let mut leray_x = [Complex64::ZERO; 3];
    for (&k, &h_k) in &conv {
        if k == [0, 0, 0] {
            continue;
        }
        let qk = q_vec(k);
        let q2 = qk[0] * qk[0] + qk[1] * qk[1] + qk[2] * qk[2];
        let mut dot = Complex64::ZERO;
        for j in 0..3 {
            dot = dot.add(h_k[j].scale(qk[j]));
        }
        let p_k = Complex64::new(0.0, 1.0 / q2).mul(dot);
        let e = Complex64::exp_i(qk[0] * x[0] + qk[1] * x[1] + qk[2] * x[2]);
        for i in 0..3 {
            let dp_k = Complex64::new(0.0, qk[i]).mul(p_k);
            let l_k = h_k[i].sub(dot.scale(qk[i] / q2));
            grad_p[i] = grad_p[i].add(dp_k.mul(e));
            leray_x[i] = leray_x[i].add(l_k.mul(e));
        }
    }
    for i in 0..3 {
        let sum = synth_conv[i].add(grad_p[i]);
        assert!((sum.re - leray_x[i].re).abs() < 1e-13);
        assert!((sum.im - leray_x[i].im).abs() < 1e-13);
        assert!(grad_p[i].im.abs() < 1e-13);
        assert!(leray_x[i].im.abs() < 1e-13);
    }
}

#[test]
fn sobolev_h2_vs_wiener_a2_and_non_solenoidal_zero_mode_refutations() {
    for m in 0..=6u32 {
        let n_max = 1u64 << m;
        let mut h2 = BigRational::from_integer(BigInt::from(0));
        let mut a2 = BigRational::from_integer(BigInt::from(0));
        for n in 1..=n_max {
            h2 += BigRational::new(BigInt::from(1), BigInt::from(n * n));
            a2 += BigRational::new(BigInt::from(1), BigInt::from(n));
        }
        assert!(h2 <= BigRational::from_integer(BigInt::from(2)));
        assert!(a2 >= BigRational::new(BigInt::from(2 + m as i64), BigInt::from(2)));
    }

    // Two-mode non-solenoidal witness matching `non_solenoidal_nonzero_zero_mode_convection_refutation`:
    // `a(1, 0, 0) = (1, 0, 0)`, `a(-1, 0, 0) = (1, 1, 0)` cancels in component 0 and produces
    // `conv(0) = (0, -2*pi*i, 0)`.
    let z = Complex64::ZERO;
    let one = Complex64::new(1.0, 0.0);
    let non_solenoidal = vec![([1, 0, 0], [one, z, z]), ([-1, 0, 0], [one, one, z])];
    let conv_ns = convolve_modes(&non_solenoidal);
    let zero_mode = conv_ns
        .get(&[0, 0, 0])
        .copied()
        .expect("convolution must include the zero mode");
    assert!(zero_mode[0].re.abs() < 1e-15 && zero_mode[0].im.abs() < 1e-15);
    assert!(zero_mode[1].re.abs() < 1e-15);
    assert!((zero_mode[1].im + 2.0 * std::f64::consts::PI).abs() < 1e-14);
    assert!(zero_mode[2].re.abs() < 1e-15 && zero_mode[2].im.abs() < 1e-15);

    // Real-valued (Hermitian) non-solenoidal witness `u(x) = (cos(2*pi*x), sin(2*pi*x), 0)`:
    // `(u . nabla) u_2 = 2*pi * cos^2(2*pi*x)` has strictly nonzero real zero-mode `pi`.
    let half = Complex64::new(0.5, 0.0);
    let neg_half_i = Complex64::new(0.0, -0.5);
    let pos_half_i = Complex64::new(0.0, 0.5);
    let hermitian_ns = vec![
        ([1, 0, 0], [half, neg_half_i, z]),
        ([-1, 0, 0], [half, pos_half_i, z]),
    ];
    let conv_hns = convolve_modes(&hermitian_ns);
    let zero_hns = conv_hns
        .get(&[0, 0, 0])
        .copied()
        .expect("Hermitian non-solenoidal convolution must include the zero mode");
    assert!(zero_hns[0].re.abs() < 1e-15 && zero_hns[0].im.abs() < 1e-15);
    assert!((zero_hns[1].re - std::f64::consts::PI).abs() < 1e-14);
    assert!(zero_hns[1].im.abs() < 1e-15);
    assert!(zero_hns[2].re.abs() < 1e-15 && zero_hns[2].im.abs() < 1e-15);
}

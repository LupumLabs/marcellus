//! Exact arithmetic and kernel-integration witnesses for
//! `proofs/Navier/MildToClassicalBridgeHypotheses.lean` (H1-H5).

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128,
}

impl Rat {
    fn new(num: i128, den: i128) -> Self {
        assert!(den > 0, "denominator must be positive");
        let g = gcd(num.unsigned_abs(), den.unsigned_abs()) as i128;
        Self {
            num: num / g,
            den: den / g,
        }
    }

    fn from_int(n: i128) -> Self {
        Self { num: n, den: 1 }
    }

    fn add(self, rhs: Self) -> Self {
        Self::new(
            self.num
                .checked_mul(rhs.den)
                .unwrap()
                .checked_add(rhs.num.checked_mul(self.den).unwrap())
                .unwrap(),
            self.den.checked_mul(rhs.den).unwrap(),
        )
    }

    fn sub(self, rhs: Self) -> Self {
        Self::new(
            self.num
                .checked_mul(rhs.den)
                .unwrap()
                .checked_sub(rhs.num.checked_mul(self.den).unwrap())
                .unwrap(),
            self.den.checked_mul(rhs.den).unwrap(),
        )
    }

    fn mul(self, rhs: Self) -> Self {
        Self::new(
            self.num.checked_mul(rhs.num).unwrap(),
            self.den.checked_mul(rhs.den).unwrap(),
        )
    }

    fn div(self, rhs: Self) -> Self {
        assert!(rhs.num != 0, "division by zero");
        let (n, d) = if rhs.num < 0 {
            (
                -self.num.checked_mul(rhs.den).unwrap(),
                -self.den.checked_mul(rhs.num).unwrap(),
            )
        } else {
            (
                self.num.checked_mul(rhs.den).unwrap(),
                self.den.checked_mul(rhs.num).unwrap(),
            )
        };
        Self::new(n, d)
    }

    fn pow(self, mut e: u32) -> Self {
        let mut base = self;
        let mut acc = Self::from_int(1);
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul(base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(base);
            }
        }
        acc
    }

    fn le(self, rhs: Self) -> bool {
        self.num.checked_mul(rhs.den).unwrap() <= rhs.num.checked_mul(self.den).unwrap()
    }

    fn lt(self, rhs: Self) -> bool {
        self.num.checked_mul(rhs.den).unwrap() < rhs.num.checked_mul(self.den).unwrap()
    }
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[test]
fn h1_radii_polynomial_kernel_rejects_self_map_only_and_accepts_contraction() {
    // Exercise both compact (G = 16) and wide multi-limb U512 (G = 96, where one_g2 = 2^192 and
    // z2 * r^2 ~ 2^285 spans U512 limbs 0..4) grid scales across all four cases.
    for g in [16u32, 96u32] {
        let one: u128 = 1u128 << g;
        // Invariance holds (`0 + 0 + 1 <= 1`), but `Z1 + 2 * Z2 * R = 2 >= 1` must fail!
        assert_eq!(
            check_radii_polynomial_contraction(0, 0, one, one, g),
            HomStatus::BracketFailed,
            "self-map-only witness T(x)=x^2 must fail contraction check at G={g}"
        );

        // At the critical boundary R = 1/2 (Z1 = 0): `Z1 + 2 * Z2 * R = 1` (not strictly < 1) must fail!
        assert_eq!(
            check_radii_polynomial_contraction(0, 0, one, one / 2, g),
            HomStatus::BracketFailed,
            "critical non-strict contraction theta = 1 (Z1 = 0) must fail at G={g}"
        );

        // Mixed-term critical contraction boundary (Z1 != 0) at BOTH compact and wide grids:
        // Y = 0, Z1 = 1/2, Z2 = 1/2, R = 1/2 -> invariance 0 + 1/4 + 1/8 = 3/8 < 1/2 = R,
        // full contraction Z1 + 2 * Z2 * R = 1/2 + 1/2 = 1 (must fail!), while dropping Z1 by
        // 1 ULP yields theta < 1 (must pass!), exercising the shifted Z1 term at G = 96.
        assert_eq!(
            check_radii_polynomial_contraction(0, one / 2, one / 2, one / 2, g),
            HomStatus::BracketFailed,
            "mixed-term critical contraction theta = 1 (Z1 = Z2 = R = 1/2) must fail at G={g}"
        );
        assert_eq!(
            check_radii_polynomial_contraction(0, one / 2 - 1, one / 2, one / 2, g),
            HomStatus::Ok,
            "1-ULP below mixed-term critical contraction must pass at G={g}"
        );

        // Invariance failure while strict contraction holds: Y = 1/2, Z1 = 1/4, Z2 = 1/2, R = 1/4:
        // Z1 + 2*Z2*R = 1/2 < 1, but Y + Z1*R + Z2*R^2 = 19/32 > 8/32 = R.
        assert_eq!(
            check_radii_polynomial_contraction(one / 2, one / 4, one / 2, one / 4, g),
            HomStatus::BracketFailed,
            "invariance failure with strict contraction must fail at G={g}"
        );

        // Genuine contraction with strict invariance slack: Y = 1/16, Z1 = 1/4, Z2 = 1/2, R = 1/4:
        // Y + Z1*R + Z2*R^2 = 1/16 + 1/16 + 1/32 = 5/32 <= 8/32 = R,
        // Z1 + 2*Z2*R = 1/4 + 1/4 = 1/2 < 1.
        let y = one / 16;
        let z1 = one / 4;
        let z2 = one / 2;
        let r = one / 4;
        assert_eq!(
            check_radii_polynomial_contraction(y, z1, z2, r, g),
            HomStatus::Ok,
            "strict radii-polynomial witness must pass at G={g}"
        );

        // Exact invariance equality with strict contraction: Y = 5/32, Z1 = 1/4, Z2 = 1/2, R = 1/4:
        // Y + Z1*R + Z2*R^2 = 5/32 + 2/32 + 1/32 = 8/32 = R (equality!), Z1 + 2*Z2*R = 1/2 < 1.
        let y_eq = (5 * one) / 32;
        assert_eq!(
            check_radii_polynomial_contraction(y_eq, z1, z2, r, g),
            HomStatus::Ok,
            "invariance-equality radii-polynomial witness must pass at G={g}"
        );
        // 1-ULP above invariance equality must be rejected.
        assert_eq!(
            check_radii_polynomial_contraction(y_eq + 1, z1, z2, r, g),
            HomStatus::BracketFailed,
            "1-ULP above invariance equality must fail at G={g}"
        );
    }

    // InvalidScale boundary checks: r == 0 or grid_shift > 128.
    assert_eq!(
        check_radii_polynomial_contraction(0, 0, 1u128 << 96, 0, 96),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_radii_polynomial_contraction(0, 0, 0, 1, 129),
        HomStatus::InvalidScale
    );
}

#[test]
fn h2_duhamel_phi_dyadic_brackets_and_ct_a0_counterexample() {
    // Exact dyadic repeated-squaring bracket for exp(-x) at x = 1/2, m = 3 (2^3 = 8):
    // (1 - 1/16)^8 <= exp(-1/2) <= (1 + 1/16)^(-8).
    let x = Rat::new(1, 2);
    let step = x.div(Rat::from_int(8)); // 1/16
    let lo = Rat::from_int(1).sub(step).pow(8); // (15/16)^8
    let hi = Rat::from_int(1).div(Rat::from_int(1).add(step).pow(8)); // (16/17)^8
    assert!(
        lo.lt(hi),
        "lower dyadic bracket must be strictly below upper bracket"
    );
    // Cross-check against 6065/10000 < exp(-1/2) < 6066/10000:
    // lo = (15/16)^8 approx 0.5967 < 0.6065, hi = (16/17)^8 approx 0.6157 > 0.6066.
    assert!(lo.lt(Rat::new(6065, 10000)));
    assert!(Rat::new(6066, 10000).lt(hi));

    // Exact squared smoothing witness from H2: nu = 1/50, h = 1/4000 => h / (2 * nu) = 1/160.
    // Check `h / (2 * nu) <= (81 / 1024)^2` <=> 1/160 <= 6561 / 1048576 <=> 1048576 <= 1049760.
    let nu = Rat::new(1, 50);
    let h = Rat::new(1, 4000);
    let bound = Rat::new(81, 1024);
    assert!(h.div(Rat::from_int(2).mul(nu)).le(bound.mul(bound)));

    // Exact continuous 2-frequency C_t A_0 Duhamel lower bound at nu = 1, q1 = 1, q2 = 2,
    // t1 = 4, ramp width delta = 1/100, t0 = t1 + delta, tau = log(2)/3:
    // Certify `79/100 < c = 2^(-1/3) < 8/10`, `exp(-1/100) >= 99/100`, and
    // `exp(-4) <= 2^(-4) = 1/16` (from `exp(1) >= 2`), then lower-bound
    // the exact continuous-ramp Duhamel sum:
    // `exp(-delta) * c * (1 - exp(-4)) + (1 - c/2)/2 >= (99/100) * c_lo * (15/16) + (1 - c_hi/2)/2 > 1`.
    let c_lo = Rat::new(79, 100);
    assert!(
        c_lo.pow(3).lt(Rat::new(1, 2)),
        "79/100 is a certified lower bound for 2^(-1/3)"
    );
    let c_hi = Rat::new(8, 10);
    assert!(
        Rat::new(1, 2).lt(c_hi.pow(3)),
        "8/10 is a certified upper bound for 2^(-1/3)"
    );
    let exp_neg_delta_lo = Rat::new(99, 100);
    let exp_neg4_hi = Rat::from_int(1).div(Rat::from_int(1).add(Rat::new(4, 4)).pow(4));
    assert_eq!(exp_neg4_hi, Rat::new(1, 16));
    let phi1_lo = exp_neg_delta_lo
        .mul(c_lo)
        .mul(Rat::from_int(1).sub(exp_neg4_hi));
    let phi2_certified_lo = Rat::from_int(1)
        .sub(c_hi.div(Rat::from_int(2)))
        .div(Rat::from_int(2));
    assert!(
        Rat::from_int(1).lt(phi1_lo.add(phi2_certified_lo)),
        "exact continuous-ramp 2-mode Duhamel sum strictly exceeds 1"
    );
    // Also cross-check the algebraic simplification `1/2 + (217/320)*c_lo > 1`.
    assert!(Rat::from_int(1).lt(Rat::new(1, 2).add(Rat::new(217, 320).mul(c_lo))));
}

#[test]
fn h3_a2_persistence_interpolation_and_unit_torus_poincare() {
    // Check `A_0 * A_3 <= A_{-1} * A_4` on non-trivial mode spectra with `q_k > 0, u_k >= 0`.
    let q = [
        Rat::from_int(2),
        Rat::from_int(3),
        Rat::from_int(5),
        Rat::from_int(7),
    ];
    let u = [
        Rat::new(3, 4),
        Rat::new(1, 2),
        Rat::new(5, 6),
        Rat::new(1, 5),
    ];
    let mut a_neg1 = Rat::from_int(0);
    let mut a0 = Rat::from_int(0);
    let mut a3 = Rat::from_int(0);
    let mut a4 = Rat::from_int(0);
    for i in 0..4 {
        a_neg1 = a_neg1.add(u[i].div(q[i]));
        a0 = a0.add(u[i]);
        a3 = a3.add(q[i].pow(3).mul(u[i]));
        a4 = a4.add(q[i].pow(4).mul(u[i]));
    }
    let lhs = a0.mul(a3);
    let rhs = a_neg1.mul(a4);
    assert!(
        lhs.lt(rhs),
        "strictly distinct frequencies must yield A_0*A_3 < A_{{-1}}*A_4"
    );

    // Verify exact symmetric double-sum identity:
    // 2 * (A_{-1}*A_4 - A_0*A_3) == sum_{i,j} (u_i * u_j / (q_i * q_j)) * (q_i - q_j) * (q_i^4 - q_j^4).
    let mut sym_sum = Rat::from_int(0);
    for i in 0..4 {
        for j in 0..4 {
            let term = u[i]
                .mul(u[j])
                .div(q[i].mul(q[j]))
                .mul(q[i].sub(q[j]))
                .mul(q[i].pow(4).sub(q[j].pow(4)));
            assert!(Rat::from_int(0).le(term));
            sym_sum = sym_sum.add(term);
        }
    }
    assert_eq!(Rat::from_int(2).mul(rhs.sub(lhs)), sym_sum);

    // Unit-torus Poincare factor `4 * pi^2` (lower-bounded via `pi > 314159/100000`),
    // conditional arithmetic comparison of basin decay rate `4 * pi^2 * (nu - gamma * b)` and
    // integrated `A_1` budget `b / (nu - gamma * b)` for `gamma = 1` vs. a sharper externally
    // proved constant `gamma = 1/2` (consistent with the Lean theorem's nonlinear premise).
    let pi_lo = Rat::new(314_159, 100_000);
    let poincare_lo = Rat::from_int(4).mul(pi_lo.mul(pi_lo));
    assert!(Rat::new(3947, 100).lt(poincare_lo));
    let nu = Rat::new(1, 10);
    let b = Rat::new(3, 50); // b = 0.06 < nu = 0.10
    let margin_std = nu.sub(Rat::from_int(1).mul(b)); // 0.04
    let margin_sym = nu.sub(Rat::new(1, 2).mul(b)); // 0.07
    assert!(Rat::from_int(0).lt(margin_std));
    assert!(margin_std.lt(margin_sym));
    let rate_std = poincare_lo.mul(margin_std);
    let rate_sym = poincare_lo.mul(margin_sym);
    assert!(Rat::new(15, 10).lt(rate_std));
    assert!(rate_std.lt(rate_sym));
    let budget_std = b.div(margin_std); // 3/2
    let budget_sym = b.div(margin_sym); // 6/7
    assert_eq!(budget_std, Rat::new(3, 2));
    assert_eq!(budget_sym, Rat::new(6, 7));
    assert!(budget_sym.lt(budget_std));
}

#[test]
fn h4_two_mode_pressure_exact_sign_witness() {
    // A = 3/2, B = 5/3; e1 = (1, 0, 0), e2 = (0, 1, 0), k = (1, 1, 0), |k|^2 = 2.
    // u1 = (0, A, 0), u2 = (B, 0, 0) => k . u1 = A, k . u2 = B.
    // g = 2*pi*i * ((e2.u1)*u2 + (e1.u2)*u1) = 2*pi*i * (A*B, A*B, 0).
    // p_k = i * (k . g) / (2*pi*|k|^2) = -(2 * A * B) / 2 = -A * B = -5/2.
    let a = Rat::new(3, 2);
    let b = Rat::new(5, 3);
    let k = [1i128, 1, 0];
    let k_norm_sq = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
    assert_eq!(k_norm_sq, 2);
    // Solenoidality of u1 on e1 and u2 on e2:
    let e1 = [1i128, 0, 0];
    let e2 = [0i128, 1, 0];
    let u1 = [Rat::from_int(0), a, Rat::from_int(0)];
    let u2 = [b, Rat::from_int(0), Rat::from_int(0)];
    let dot_e1_u1 = Rat::from_int(e1[0])
        .mul(u1[0])
        .add(Rat::from_int(e1[1]).mul(u1[1]));
    let dot_e2_u2 = Rat::from_int(e2[0])
        .mul(u2[0])
        .add(Rat::from_int(e2[1]).mul(u2[1]));
    assert_eq!(dot_e1_u1, Rat::from_int(0));
    assert_eq!(dot_e2_u2, Rat::from_int(0));
    // Pressure formula -(1/|k|^2) * 2 * (k . u1) * (k . u2):
    let dot_k_u1 = Rat::from_int(k[0])
        .mul(u1[0])
        .add(Rat::from_int(k[1]).mul(u1[1]));
    let dot_k_u2 = Rat::from_int(k[0])
        .mul(u2[0])
        .add(Rat::from_int(k[1]).mul(u2[1]));
    let p_k = Rat::from_int(-2)
        .mul(dot_k_u1)
        .mul(dot_k_u2)
        .div(Rat::from_int(k_norm_sq));
    assert_eq!(p_k, Rat::new(-5, 2));
}

#[test]
fn h5_high_high_to_low_triad_and_weighted_block_contraction() {
    // High-high-to-low triad: h = (17, 0, 0), m = (-17, 1, 0), k = h + m = (0, 1, 0).
    let h = [17i128, 0, 0];
    let m = [-17i128, 1, 0];
    let k = [h[0] + m[0], h[1] + m[1], h[2] + m[2]];
    assert_eq!(k, [0, 1, 0]);
    let vh = [0i128, 1, 0];
    let vm = [1i128, 17, 0];
    // Solenoidality: h . vh == 0, m . vm == 0.
    assert_eq!(h[0] * vh[0] + h[1] * vh[1] + h[2] * vh[2], 0);
    assert_eq!(m[0] * vm[0] + m[1] * vm[1] + m[2] * vm[2], 0);
    // Convective interaction: (k . vh) * vm + (k . vm) * vh = 1 * (1, 17, 0) + 17 * (0, 1, 0) = (1, 34, 0).
    let k_dot_vh = k[0] * vh[0] + k[1] * vh[1] + k[2] * vh[2];
    let k_dot_vm = k[0] * vm[0] + k[1] * vm[1] + k[2] * vm[2];
    let conv = [
        k_dot_vh * vm[0] + k_dot_vm * vh[0],
        k_dot_vh * vm[1] + k_dot_vm * vh[1],
        k_dot_vh * vm[2] + k_dot_vm * vh[2],
    ];
    assert_eq!(conv, [1, 34, 0]);
    // Leray projection onto k = (0, 1, 0) removes y-component, leaving (1, 0, 0) != 0!
    let k_norm_sq = k[0] * k[0] + k[1] * k[1] + k[2] * k[2];
    let k_dot_conv = k[0] * conv[0] + k[1] * conv[1] + k[2] * conv[2];
    let proj = [
        conv[0] * k_norm_sq - k_dot_conv * k[0],
        conv[1] * k_norm_sq - k_dot_conv * k[1],
        conv[2] * k_norm_sq - k_dot_conv * k[2],
    ];
    assert_eq!(proj, [1, 0, 0]);

    // Weighted 2-block contraction witness: K = [[1/2, 1/8], [1/4, 3/4]], d = (1, 2).
    // (K d)_1 = 1/2 + 1/4 = 3/4 < 1 = d_1, (K d)_2 = 1/4 + 3/2 = 7/4 < 2 = d_2.
    let k11 = Rat::new(1, 2);
    let k12 = Rat::new(1, 8);
    let k21 = Rat::new(1, 4);
    let k22 = Rat::new(3, 4);
    let d1 = Rat::from_int(1);
    let d2 = Rat::from_int(2);
    let r1 = k11.mul(d1).add(k12.mul(d2));
    let r2 = k21.mul(d1).add(k22.mul(d2));
    assert!(r1.lt(d1));
    assert!(r2.lt(d2));
    assert_eq!(r1.div(d1), Rat::new(3, 4));
    assert_eq!(r2.div(d2), Rat::new(7, 8));
}

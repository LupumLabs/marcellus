use proptest::prelude::*;

use super::kernel::{LOWER_C0, LOWER_C1, UPPER_C0, UPPER_C1};
use super::{
    BernsteinRayVerdict, CELL_COUNT_5X5X5, CirculationDualParams, CompactnessParams,
    CondensedEnrichmentParams, CubicRepairParams, FACE_COUNT_5X5X5, FiniteSampleObstructionParams,
    FiveNodeStokesParams, ShockBarrierStokesSplineError, ShockFastSpectrumParams,
    SubcriticalShockRayParams, TransonicEscapeParams, UniversalLinearExactParams,
    verify_condensed_enrichment_obstruction, verify_conducting_box_circulation_duality,
    verify_cubic_perturbation_and_repair, verify_finite_sample_obstruction,
    verify_five_node_coupled_stokes_escape, verify_shock_fast_normal_spectrum,
    verify_subcritical_shock_bernstein_ray, verify_transonic_halfspace_escape,
    verify_universal_linear_exact_collapse, verify_w4inf_compactness_bounds,
};

/// Minimal exact reduced rational helper for test-only cross-checks against physical ODE and 3D
/// tensor formulas (never used inside the `core`-only verification kernels).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TestRat {
    n: i128,
    d: i128,
}

impl TestRat {
    fn gcd(mut a: u128, mut b: u128) -> u128 {
        while b != 0 {
            let r = a % b;
            a = b;
            b = r;
        }
        a
    }

    fn new(n: i128, d: i128) -> Self {
        assert!(d != 0);
        let (n, d) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = Self::gcd(n.unsigned_abs(), d.unsigned_abs()) as i128;
        Self { n: n / g, d: d / g }
    }

    fn from_int(v: i128) -> Self {
        Self { n: v, d: 1 }
    }

    fn add(self, o: Self) -> Self {
        let g = Self::gcd(self.d.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let d1 = self.d / g;
        let d2 = o.d / g;
        Self::new(self.n * d2 + o.n * d1, d1 * o.d)
    }

    fn sub(self, o: Self) -> Self {
        let g = Self::gcd(self.d.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let d1 = self.d / g;
        let d2 = o.d / g;
        Self::new(self.n * d2 - o.n * d1, d1 * o.d)
    }

    fn mul(self, o: Self) -> Self {
        let g1 = Self::gcd(self.n.unsigned_abs(), o.d.unsigned_abs()) as i128;
        let g2 = Self::gcd(o.n.unsigned_abs(), self.d.unsigned_abs()) as i128;
        Self::new((self.n / g1) * (o.n / g2), (self.d / g2) * (o.d / g1))
    }

    fn div(self, o: Self) -> Self {
        self.mul(Self::new(o.d, o.n))
    }

    fn neg(self) -> Self {
        Self {
            n: -self.n,
            d: self.d,
        }
    }

    fn pow(self, exp: u32) -> Self {
        let mut out = Self::from_int(1);
        for _ in 0..exp {
            out = out.mul(self);
        }
        out
    }
}

fn eval_upper_bernstein(t: TestRat, v: TestRat, a: TestRat) -> TestRat {
    const C3: [i128; 4] = [1, 3, 3, 1];
    const C6: [i128; 7] = [1, 6, 15, 20, 15, 6, 1];
    let omt = TestRat::from_int(1).sub(t);
    let omv = TestRat::from_int(1).sub(v);
    let mut sum = TestRat::from_int(0);
    for (i, &ci) in C3.iter().enumerate() {
        let bt = TestRat::from_int(ci)
            .mul(t.pow(i as u32))
            .mul(omt.pow((3 - i) as u32));
        for (j, &cj) in C6.iter().enumerate() {
            let bv = TestRat::from_int(cj)
                .mul(v.pow(j as u32))
                .mul(omv.pow((6 - j) as u32));
            let coeff = TestRat::from_int(UPPER_C0[i][j] as i128)
                .add(TestRat::from_int(UPPER_C1[i][j] as i128).mul(a));
            sum = sum.add(coeff.mul(bt).mul(bv));
        }
    }
    sum
}

fn eval_lower_bernstein(t: TestRat, v: TestRat, a: TestRat) -> TestRat {
    const C4: [i128; 5] = [1, 4, 6, 4, 1];
    let omt = TestRat::from_int(1).sub(t);
    let omv = TestRat::from_int(1).sub(v);
    let mut sum = TestRat::from_int(0);
    for (i, &ci) in C4.iter().enumerate() {
        let bt = TestRat::from_int(ci)
            .mul(t.pow(i as u32))
            .mul(omt.pow((4 - i) as u32));
        for (j, &cj) in C4.iter().enumerate() {
            let bv = TestRat::from_int(cj)
                .mul(v.pow(j as u32))
                .mul(omv.pow((4 - j) as u32));
            let coeff = TestRat::from_int(LOWER_C0[i][j] as i128)
                .add(TestRat::from_int(LOWER_C1[i][j] as i128).mul(a));
            sum = sum.add(coeff.mul(bt).mul(bv));
        }
    }
    sum
}

fn eval_physical_graph_normals(t: TestRat, v: TestRat, a: TestRat) -> (TestRat, TestRat) {
    let one = TestRat::from_int(1);
    let s = one.add(TestRat::new(4, 15).mul(v));
    let j_val = TestRat::from_int(5)
        .mul(s)
        .add(TestRat::from_int(3))
        .div(TestRat::from_int(5).mul(s));
    let u_plus = s.add(TestRat::from_int(3)).div(TestRat::from_int(4).mul(s));
    let t_plus = u_plus.mul(j_val.sub(u_plus)).div(TestRat::from_int(2));
    let u = u_plus.add(one.sub(u_plus).mul(t));
    let q_val = TestRat::from_int(2).mul(u.sub(one)).mul(u.sub(u_plus));

    let eval_d = |temp: TestRat| {
        TestRat::from_int(8)
            .mul(u)
            .mul(u)
            .sub(TestRat::from_int(5).mul(j_val).mul(u))
            .add(TestRat::from_int(2).mul(temp))
            .div(TestRat::from_int(3))
    };
    let eval_n = |temp: TestRat| {
        q_val.add(
            TestRat::new(2, 3)
                .mul(a)
                .mul(temp)
                .div(u.mul(u))
                .mul(u.mul(j_val.sub(u)).sub(TestRat::from_int(2).mul(temp))),
        )
    };

    let b_upper = t_plus
        .sub(j_val.mul(u.sub(u_plus)).div(TestRat::from_int(8)))
        .add(
            v.mul(j_val)
                .mul(u.sub(u_plus))
                .mul(one.sub(u))
                .div(TestRat::from_int(8).mul(one.sub(u_plus))),
        );
    let b_upper_prime = j_val
        .neg()
        .mul(one.sub(v).add(TestRat::from_int(2).mul(v).mul(t)))
        .div(TestRat::from_int(8));
    let z_upper = eval_d(b_upper)
        .neg()
        .mul(q_val)
        .sub(b_upper_prime.mul(u).mul(eval_n(b_upper)));
    let upper_factored = z_upper.neg().div(u.sub(u_plus).mul(one.sub(u)));

    let b_lower = t_plus.sub(j_val.mul(u.sub(u_plus)));
    let z_lower = eval_d(b_lower)
        .neg()
        .mul(q_val)
        .add(j_val.mul(u).mul(eval_n(b_lower)));
    let lower_factored = z_lower.div(u.sub(u_plus));
    (upper_factored, lower_factored)
}

#[test]
fn semi_infinite_ray_and_transonic_escape() {
    // endpoints A = 1 and A = 5/2 at s = 6/5 < 19/15.
    for (a_num, a_den) in [(1, 1), (5, 2), (1, 2), (3081, 6314), (10_000, 1)] {
        let audit = verify_subcritical_shock_bernstein_ray(SubcriticalShockRayParams {
            s_num: 6,
            s_den: 5,
            a_num,
            a_den,
        })
        .expect("A >= 3081/6314 must certify on semi-infinite ray");
        assert_eq!(
            audit.verdict,
            BernsteinRayVerdict::CertifiedOnSemiInfiniteRay
        );
        assert!(audit.all_a_slopes_nonnegative);
        assert!(audit.physical_margins_and_saddle_sink_certified);
        assert!(audit.min_upper_noncorner_scaled > 0);
        assert!(audit.min_lower_scaled >= 0);
    }

    // Just below Bernstein threshold (3080/6314 > 1135/2424): BelowBernsteinThreshold.
    let mid = verify_subcritical_shock_bernstein_ray(SubcriticalShockRayParams {
        s_num: 6,
        s_den: 5,
        a_num: 3080,
        a_den: 6314,
    })
    .expect("below Bernstein threshold must classify cleanly");
    assert_eq!(mid.verdict, BernsteinRayVerdict::BelowBernsteinThreshold);
    assert!(mid.min_lower_scaled < 0);
    assert!(mid.lower_midpoint_scaled > 0);

    // Exact boundary A = 1135/2424: midpoint normal vanishes (>= 0), so BelowBernsteinThreshold.
    let at_mid = verify_subcritical_shock_bernstein_ray(SubcriticalShockRayParams {
        s_num: 6,
        s_den: 5,
        a_num: 1135,
        a_den: 2424,
    })
    .expect("exact midpoint threshold must classify cleanly");
    assert_eq!(at_mid.verdict, BernsteinRayVerdict::BelowBernsteinThreshold);
    assert_eq!(at_mid.lower_midpoint_scaled, 0);

    // exact low-A violation counterexample at (t, v) = (1/2, 1): A = 1134/2424 < 1135/2424.
    let violated = verify_subcritical_shock_bernstein_ray(SubcriticalShockRayParams {
        s_num: 6,
        s_den: 5,
        a_num: 1134,
        a_den: 2424,
    })
    .expect("low-A counterexample must classify as violated");
    assert_eq!(
        violated.verdict,
        BernsteinRayVerdict::ViolatedAtMidpointWitness
    );
    assert!(violated.lower_midpoint_scaled < 0);

    // Cross-check the embedded Bernstein tables (UPPER_C0/C1 and LOWER_C0/C1) directly against
    // the reduced physical ODE graph-normal expressions across full unisolvent grids (4 x 7 for
    // degree-(3, 6) upper and 5 x 5 for degree-(4, 4) lower, at both A = 0 and A = 1) plus the
    // sonic-limit midpoint witness (t, v) = (1/2, 1). Any single swapped table entry fails here.
    for a_int in [0_i128, 1_i128] {
        let a_rat = TestRat::from_int(a_int);
        for ti in 1_i128..=4 {
            let t = TestRat::new(ti, 5);
            for vj in 1_i128..=7 {
                let v = TestRat::new(vj, 8);
                let (upper_phys, _) = eval_physical_graph_normals(t, v, a_rat);
                let four_v_15 = TestRat::from_int(4).mul(v).add(TestRat::from_int(15));
                let three_tv_v_15 = TestRat::from_int(3)
                    .mul(t)
                    .mul(v)
                    .add(v)
                    .add(TestRat::from_int(15));
                let upper_bern = TestRat::new(768, 5)
                    .mul(eval_upper_bernstein(t, v, a_rat))
                    .div(
                        TestRat::from_int(165_888)
                            .mul(four_v_15.pow(2))
                            .mul(three_tv_v_15),
                    );
                assert_eq!(upper_phys, upper_bern);
            }
        }
        for ti in 1_i128..=5 {
            let t = TestRat::new(ti, 6);
            for vj in 1_i128..=5 {
                let v = TestRat::new(vj, 6);
                let (_, lower_phys) = eval_physical_graph_normals(t, v, a_rat);
                let four_v_15 = TestRat::from_int(4).mul(v).add(TestRat::from_int(15));
                let three_tv_v_15 = TestRat::from_int(3)
                    .mul(t)
                    .mul(v)
                    .add(v)
                    .add(TestRat::from_int(15));
                let lower_bern = TestRat::from_int(24)
                    .mul(eval_lower_bernstein(t, v, a_rat))
                    .div(
                        TestRat::from_int(192)
                            .mul(four_v_15.pow(3))
                            .mul(three_tv_v_15),
                    );
                assert_eq!(lower_phys, lower_bern);
            }
        }
    }
    // Also cross-check the exact sonic-limit midpoint (t, v) = (1/2, 1) at A = 1134/2424.
    let a_viol = TestRat::new(1_134, 2_424);
    let (_, lower_phys_mid) =
        eval_physical_graph_normals(TestRat::new(1, 2), TestRat::from_int(1), a_viol);
    let lower_bern_mid = TestRat::from_int(24)
        .mul(eval_lower_bernstein(
            TestRat::new(1, 2),
            TestRat::from_int(1),
            a_viol,
        ))
        .div(
            TestRat::from_int(192)
                .mul(TestRat::from_int(19).pow(3))
                .mul(TestRat::new(35, 2)),
        );
    assert_eq!(lower_phys_mid, lower_bern_mid);
    assert_eq!(
        eval_lower_bernstein(TestRat::new(1, 2), TestRat::from_int(1), a_viol),
        TestRat::new(violated.lower_midpoint_scaled, 16 * 2_424)
    );

    // Transonic s >= 19/15 rejected by subcritical verifier.
    assert_eq!(
        verify_subcritical_shock_bernstein_ray(SubcriticalShockRayParams {
            s_num: 19,
            s_den: 15,
            a_num: 1,
            a_den: 1,
        }),
        Err(ShockBarrierStokesSplineError::Domain)
    );

    // pointwise transonic escape witness: s = 3/2, a = 1/100, Q = -1/100 -> kappa u' = -297/35.
    let esc = verify_transonic_halfspace_escape(TransonicEscapeParams {
        s_num: 3,
        s_den: 2,
        a_num: 1,
        a_den: 100,
        q_num: -1,
        q_den: 100,
    })
    .expect("s = 3/2 transonic escape must verify");
    // Exact check: kappa_u_prime_num / kappa_u_prime_den == -297 / 35.
    assert_eq!(
        esc.kappa_u_prime_num * 35,
        -297 * (esc.kappa_u_prime_den as i128)
    );
    // D_+ = -7/80 at s = 3/2 => -D_+ * 80 s^2 = 7 * 9/4 * 1 => in integer s_n=3, s_d=2 units:
    // (3 + 6) * (45 - 38) = 9 * 7 = 63, and 63 / (80 * 9) = 7 / 80!
    assert_eq!(esc.neg_d_plus_times_80_s_sq, 63);

    // Fast normal eigenvalue square rho^2 = 1 / a: at a = 1/4, rho^2 = 4 passes, rho^2 = 3 fails.
    let fast = verify_shock_fast_normal_spectrum(ShockFastSpectrumParams {
        a_num: 1,
        a_den: 4,
        rho_sq_num: 4,
        rho_sq_den: 1,
    })
    .expect("fast spectrum check must succeed");
    assert!(fast.matches_fast_normal_eigenvalue_sq);
    let fast_miss = verify_shock_fast_normal_spectrum(ShockFastSpectrumParams {
        a_num: 1,
        a_den: 4,
        rho_sq_num: 3,
        rho_sq_den: 1,
    })
    .expect("mismatched fast spectrum must audit cleanly");
    assert!(!fast_miss.matches_fast_normal_eigenvalue_sq);
}

#[test]
fn stokes_escape_and_universal_impossibility() {
    // Section T2.1 cross-term drop counterexample: A_00 = A_zz = 1, C = 9/10 -> A_eff = 19/100 < 1/2.
    let drop = verify_condensed_enrichment_obstruction(CondensedEnrichmentParams {
        a00_num: 1,
        a00_den: 1,
        azz_num: 1,
        azz_den: 1,
        c_num: 9,
        c_den: 10,
        theta_num: 1,
        theta_den: 2,
        ad_num: 1,
        ad_den: 1,
        added_rank: 1,
        weak_pressure_dim: 4,
    })
    .expect("condensed enrichment audit must succeed");
    assert!(drop.enriched_energy_spd);
    assert!(!drop.corner_ceiling_preserved);
    assert!(drop.rank_insufficient_for_weak_subspace);

    // Preserved ceiling (C = 0 -> A_eff = 1 >= 1/2) and non-SPD coupling (C = 1 -> A_eff = 0):
    let kept = verify_condensed_enrichment_obstruction(CondensedEnrichmentParams {
        a00_num: 1,
        a00_den: 1,
        azz_num: 1,
        azz_den: 1,
        c_num: 0,
        c_den: 1,
        theta_num: 1,
        theta_den: 2,
        ad_num: 1,
        ad_den: 1,
        added_rank: 4,
        weak_pressure_dim: 4,
    })
    .expect("uncoupled enrichment must audit");
    assert!(kept.enriched_energy_spd);
    assert!(kept.corner_ceiling_preserved);
    assert!(!kept.rank_insufficient_for_weak_subspace);

    let indefinite = verify_condensed_enrichment_obstruction(CondensedEnrichmentParams {
        a00_num: 1,
        a00_den: 1,
        azz_num: 1,
        azz_den: 1,
        c_num: 1,
        c_den: 1,
        theta_num: 1,
        theta_den: 2,
        ad_num: 1,
        ad_den: 1,
        added_rank: 1,
        weak_pressure_dim: 4,
    })
    .expect("boundary non-SPD enrichment must audit");
    assert!(!indefinite.enriched_energy_spd);
    assert!(!indefinite.corner_ceiling_preserved);

    // T2.3 exact e = h^3 cases: (h, e) = (1/2, 1/8) and (1/4, 1/64).
    let case_h2 = verify_five_node_coupled_stokes_escape(FiveNodeStokesParams {
        h_num: 4,
        e_num: 1,
        grid_den: 8,
        kappa_num: 1,
        kappa_den: 1,
    })
    .expect("h=1/2, e=1/8 five-node escape must verify");
    assert!(case_h2.factorization_and_cubic_null_certified);
    assert!(case_h2.quadratic_and_cubic_bounds_certified);
    assert!(!case_h2.unit_cube_rayleigh_checked);

    // T2.5 stretched unit cube h = 1 - 3 e across (0, 1/4), including equivalent unreduced
    // fractions (2, 1, 5) vs. (42, 21, 105) and up to grid_den = 1000:
    for (h_num, e_num, grid_den) in [
        (47_u64, 1_u64, 50_u64),
        (2, 1, 5),
        (42, 21, 105),
        (28, 24, 100),
        (997, 1, 1_000),
    ] {
        let unit_cube = verify_five_node_coupled_stokes_escape(FiveNodeStokesParams {
            h_num,
            e_num,
            grid_den,
            kappa_num: 1,
            kappa_den: 1,
        })
        .expect(
            "unit-cube stretched near-null Rayleigh collapse must verify across all 0 < e < 1/4",
        );
        assert!(unit_cube.unit_cube_rayleigh_checked);
        assert!(unit_cube.unit_cube_rayleigh_quadratic_bound_verified);
    }

    // Direct 125-node (5 x 5 x 5) tensor-grid cross-check of the documented 3D Rayleigh quotient
    // q_p^T K_3 q_p / (q_p^T W_3 q_p) == 2 E_p N / (N^2 - m^4) <= 16 (e / h)^2 on h = 2/5, e = 1/5, kappa = 1:
    {
        let h = TestRat::new(2, 5);
        let e = TestRat::new(1, 5);
        let xs = [
            TestRat::from_int(0),
            h,
            h.add(e),
            h.add(TestRat::from_int(2).mul(e)),
            h.add(TestRat::from_int(3).mul(e)),
        ];
        let w1 = [
            h.div(TestRat::from_int(2)),
            h.add(e).div(TestRat::from_int(2)),
            e,
            e,
            e.div(TestRat::from_int(2)),
        ];
        let sum_w = w1.iter().copied().fold(TestRat::from_int(0), TestRat::add);
        assert_eq!(sum_w, TestRat::from_int(1));
        let mut p = [TestRat::from_int(0); 5];
        for i in 0..5 {
            p[i] = xs[i].sub(xs[1]).mul(xs[i].sub(xs[2])).mul(xs[i].sub(xs[3]));
        }
        let mut m = TestRat::from_int(0);
        let mut norm_p = TestRat::from_int(0);
        for i in 0..5 {
            m = m.add(w1[i].mul(p[i]));
            norm_p = norm_p.add(w1[i].mul(p[i]).mul(p[i]));
        }
        // Build exact 3 x 5 slope-jump matrix J and 4th-difference vector z on (0, h, h+e, h+2e, h+3e):
        let inv_h = TestRat::from_int(1).div(h);
        let inv_e = TestRat::from_int(1).div(e);
        let zero = TestRat::from_int(0);
        let j_mat = [
            [inv_h, inv_h.add(inv_e).neg(), inv_e, zero, zero],
            [zero, inv_e, TestRat::from_int(-2).mul(inv_e), inv_e, zero],
            [zero, zero, inv_e, TestRat::from_int(-2).mul(inv_e), inv_e],
        ];
        let z_vec = [
            TestRat::from_int(1),
            h.add(TestRat::from_int(3).mul(e))
                .mul(h.add(TestRat::from_int(2).mul(e)))
                .mul(h.add(e))
                .neg()
                .div(TestRat::from_int(6).mul(e.pow(3))),
            h.add(TestRat::from_int(3).mul(e))
                .mul(h.add(TestRat::from_int(2).mul(e)))
                .mul(h)
                .div(TestRat::from_int(2).mul(e.pow(3))),
            h.add(TestRat::from_int(3).mul(e))
                .mul(h.add(e))
                .mul(h)
                .neg()
                .div(TestRat::from_int(2).mul(e.pow(3))),
            h.add(TestRat::from_int(2).mul(e))
                .mul(h.add(e))
                .mul(h)
                .div(TestRat::from_int(6).mul(e.pow(3))),
        ];
        let mut k1 = [[zero; 5]; 5];
        let h_half = h.div(TestRat::from_int(2));
        let h_e2 = h.mul(e).mul(e);
        for i in 0..5 {
            for j in 0..5 {
                let mut jt_j = zero;
                for row in &j_mat {
                    jt_j = jt_j.add(row[i].mul(row[j]));
                }
                k1[i][j] = h_half.mul(z_vec[i]).mul(z_vec[j]).add(h_e2.mul(jt_j));
            }
        }
        // Build mean-zero 3D pressure witness q_p[i][j][k] = p[i] p[j] - m^2 across all 125 nodes:
        let m2 = m.mul(m);
        let mut q3 = [[[zero; 5]; 5]; 5];
        let mut mean_q3 = zero;
        let mut den_3d = zero;
        for i in 0..5 {
            for j in 0..5 {
                let qp_ij = p[i].mul(p[j]).sub(m2);
                for k in 0..5 {
                    q3[i][j][k] = qp_ij;
                    let w_ijk = w1[i].mul(w1[j]).mul(w1[k]);
                    mean_q3 = mean_q3.add(w_ijk.mul(qp_ij));
                    den_3d = den_3d.add(w_ijk.mul(qp_ij).mul(qp_ij));
                }
            }
        }
        assert_eq!(mean_q3, zero);
        // Evaluate q_p^T K_3 q_p = q_p^T (K x W x W + W x K x W + W x W x K) q_p directly:
        let mut num_3d = zero;
        for i in 0..5 {
            for j in 0..5 {
                for k in 0..5 {
                    let q_val = q3[i][j][k];
                    for i2 in 0..5 {
                        num_3d = num_3d
                            .add(q_val.mul(k1[i][i2]).mul(w1[j]).mul(w1[k]).mul(q3[i2][j][k]));
                    }
                    for j2 in 0..5 {
                        num_3d = num_3d
                            .add(q_val.mul(w1[i]).mul(k1[j][j2]).mul(w1[k]).mul(q3[i][j2][k]));
                    }
                    for k2 in 0..5 {
                        num_3d = num_3d
                            .add(q_val.mul(w1[i]).mul(w1[j]).mul(k1[k][k2]).mul(q3[i][j][k2]));
                    }
                }
            }
        }
        let mut e_p = zero;
        for i in 0..5 {
            for j in 0..5 {
                e_p = e_p.add(p[i].mul(k1[i][j]).mul(p[j]));
            }
        }
        let expected_num = TestRat::from_int(2).mul(e_p).mul(norm_p);
        let expected_den = norm_p.mul(norm_p).sub(m2.mul(m2));
        assert_eq!(num_3d, expected_num);
        assert_eq!(den_3d, expected_den);
        // Confirm exact quotient <= 16 (e / h)^2:
        let quotient = num_3d.div(den_3d);
        let bound = TestRat::from_int(16).mul(e.div(h).pow(2));
        assert!(quotient.n * bound.d <= bound.n * quotient.d);
    }

    // universal linear-exact impossibility on an arbitrary non-diagonal 3 x 3 symmetric M!
    // Take h = 7/10, e = 1/10 (grid_den = 10), M = [[1, -2, 3], [-2, 5, -1], [3, -1, 4]] / 1000.
    let univ = verify_universal_linear_exact_collapse(UniversalLinearExactParams {
        h_num: 7,
        e_num: 1,
        grid_den: 10,
        m_den: 1_000,
        m11: 1,
        m12: -2,
        m13: 3,
        m22: 5,
        m23: -1,
        m33: 4,
        c2_num: 50,
        c2_den: 1,
        c3_num: 50,
        c3_den: 1,
    })
    .expect("universal linear-exact identity must verify for arbitrary symmetric M");
    assert!(univ.universal_residual_identity_verified);
    assert!(univ.universal_energy_identity_verified);
    assert!(univ.fine_layer_consistency_holds);
    assert!(univ.universal_quadratic_energy_bound_verified);

    // Tight consistency bounds (C_2 = C_3 = 1/1000) fail both fine_layer_consistency_holds and
    // universal_quadratic_energy_bound_verified while the universal identities hold unconditionally:
    // here J p = [-72, 0, 6] / 100 gives exact cubic-mode energy p^T K p = 2736 / 10^7 = 0.0002736,
    // whereas the ceiling is (1/100) * (1519 / 10^6) * (327 / 100) = 496_713 / 10^10 = 0.0000496713.
    let univ_tight = verify_universal_linear_exact_collapse(UniversalLinearExactParams {
        h_num: 7,
        e_num: 1,
        grid_den: 10,
        m_den: 1_000,
        m11: 1,
        m12: -2,
        m13: 3,
        m22: 5,
        m23: -1,
        m33: 4,
        c2_num: 1,
        c2_den: 1_000,
        c3_num: 1,
        c3_den: 1_000,
    })
    .expect("universal identities must hold even when tight C2/C3 fails");
    assert!(univ_tight.universal_residual_identity_verified);
    assert!(univ_tight.universal_energy_identity_verified);
    assert!(!univ_tight.fine_layer_consistency_holds);
    assert!(!univ_tight.universal_quadratic_energy_bound_verified);
    let exact_energy_1e10: u128 = 2_736 * 1_000;
    let exact_ceiling_1e10: u128 = 1_519 * 327;
    assert_eq!(exact_energy_1e10, 2_736_000);
    assert_eq!(exact_ceiling_1e10, 496_713);
    assert!(exact_energy_1e10 > exact_ceiling_1e10);

    // Sharp transition around the exact energy ceiling: scaling C_2 = C_3 to 5/1000 gives ceiling
    // 2_483_565 / 10^10 < 2_736_000 / 10^10 (false), while 6/1000 gives 2_980_278 / 10^10 (true).
    let univ_below_thresh = verify_universal_linear_exact_collapse(UniversalLinearExactParams {
        h_num: 7,
        e_num: 1,
        grid_den: 10,
        m_den: 1_000,
        m11: 1,
        m12: -2,
        m13: 3,
        m22: 5,
        m23: -1,
        m33: 4,
        c2_num: 5,
        c2_den: 1_000,
        c3_num: 5,
        c3_den: 1_000,
    })
    .expect("below-ceiling scale 5/1000 must audit cleanly");
    assert!(!univ_below_thresh.universal_quadratic_energy_bound_verified);
    let univ_above_thresh = verify_universal_linear_exact_collapse(UniversalLinearExactParams {
        h_num: 7,
        e_num: 1,
        grid_den: 10,
        m_den: 1_000,
        m11: 1,
        m12: -2,
        m13: 3,
        m22: 5,
        m23: -1,
        m33: 4,
        c2_num: 6,
        c2_den: 1_000,
        c3_num: 6,
        c3_den: 1_000,
    })
    .expect("above-ceiling scale 6/1000 must audit cleanly");
    assert!(univ_above_thresh.universal_quadratic_energy_bound_verified);
}

#[test]
fn spline_obstructions_repair_compactness_and_300_face_duality() {
    // Theorem S1 finite-sample obstruction and 693/128 budget sharpness ratio.
    let obs = verify_finite_sample_obstruction(FiniteSampleObstructionParams {
        t_num: 1,
        t_den: 4,
        ell_num: 1,
        ell_den: 4,
    })
    .expect("finite-sample obstruction must verify");
    assert_eq!(obs.phi_l1_num, 19); // 1 + (1/4)(3/4) = 19/16 <= 20/16 = 5/4
    assert_eq!(obs.phi_l1_den, 16);
    assert!(obs.literal_sample_cap_7_halves_certified);
    assert!(obs.glued_jet_cap_6_certified);
    assert_eq!(obs.b5_to_taylor_ratio_num, 693);
    assert_eq!(obs.b5_to_taylor_ratio_den, 128);

    // Componentwise (S1) basis regression check at interior sample knot t = 1/4:
    // phi_{-1} = (F - 2 t + t^2) / 4, phi_0 = (4 - t^2 - 3 F) / 4,
    // phi_1 = (2 t - t^2 + 3 F) / 4, phi_2 = (t^2 - F) / 4.
    // Check both F = t = 1/4 (common den 64) and non-diagonal F = 5/32 in [t^2, 2t - t^2] = [1/16, 7/16] (common den 128).
    let s1_at_f_eq_t: [i64; 4] = [
        4 - 8 + 1,   // -3 / 64 <= 0
        64 - 1 - 12, // 51 / 64 >= 0
        8 - 1 + 12,  // 19 / 64 >= 0
        1 - 4,       // -3 / 64 <= 0
    ];
    assert!(
        s1_at_f_eq_t[0] <= 0
            && s1_at_f_eq_t[1] >= 0
            && s1_at_f_eq_t[2] >= 0
            && s1_at_f_eq_t[3] <= 0
    );
    assert_eq!(s1_at_f_eq_t.iter().sum::<i64>(), 64); // partition of unity
    assert_eq!(-s1_at_f_eq_t[0] + s1_at_f_eq_t[2] + 2 * s1_at_f_eq_t[3], 16); // reproduces t = 1/4
    assert_eq!(s1_at_f_eq_t[0] + s1_at_f_eq_t[2] + 4 * s1_at_f_eq_t[3], 4); // reproduces t^2 = 1/16
    let l1_f_eq_t: u128 = s1_at_f_eq_t.iter().map(|c| c.unsigned_abs() as u128).sum();
    assert_eq!(l1_f_eq_t * obs.phi_l1_den, obs.phi_l1_num * 64);

    let s1_at_f_5_32: [i64; 4] = [
        5 - 16 + 2,   // -9 / 128 <= 0
        128 - 2 - 15, // 111 / 128 >= 0
        16 - 2 + 15,  // 29 / 128 >= 0
        2 - 5,        // -3 / 128 <= 0
    ];
    assert!(
        s1_at_f_5_32[0] <= 0
            && s1_at_f_5_32[1] >= 0
            && s1_at_f_5_32[2] >= 0
            && s1_at_f_5_32[3] <= 0
    );
    assert_eq!(s1_at_f_5_32.iter().sum::<i64>(), 128);
    let l1_f_5_32: u128 = s1_at_f_5_32.iter().map(|c| c.unsigned_abs() as u128).sum();
    assert_eq!(l1_f_5_32 * obs.phi_l1_den, obs.phi_l1_num * 128);

    // cubic perturbation 243/134217728 & j = 2 recovery checkpoints (w_0 = 2 z + 20 z^2:
    // |b| = 36, M_0 = 480, delta = 1/2 -> 53400, delta = 1/4 -> 74055, delta = 1/8 -> 2220135/8).
    let r_half = verify_cubic_perturbation_and_repair(CubicRepairParams {
        b_num: 36,
        b_den: 1,
        delta_num: 1,
        delta_den: 2,
        m0_num: 480,
        m0_den: 1,
    })
    .expect("delta = 1/2 repair checkpoint must verify");
    assert_eq!(r_half.cubic_coeff_num, 243);
    assert_eq!(r_half.cubic_coeff_den, 134_217_728);
    assert!(r_half.repair_fourth_deriv_120_certified);
    assert_eq!(r_half.m4_bound_num, 53_400 * r_half.m4_bound_den);

    let r_eighth = verify_cubic_perturbation_and_repair(CubicRepairParams {
        b_num: 36,
        b_den: 1,
        delta_num: 1,
        delta_den: 8,
        m0_num: 480,
        m0_den: 1,
    })
    .expect("delta = 1/8 repair checkpoint must verify");
    assert_eq!(r_eighth.m4_bound_num * 8, 2_220_135 * r_eighth.m4_bound_den);

    // Overflowing delta_num = 1 << 63 must be rejected cleanly with Domain (no u64 doubling wrap).
    assert_eq!(
        verify_cubic_perturbation_and_repair(CubicRepairParams {
            b_num: 1,
            b_den: 1,
            delta_num: 1_u64 << 63,
            delta_den: 2,
            m0_num: 0,
            m0_den: 1,
        }),
        Err(ShockBarrierStokesSplineError::Domain)
    );

    // W^{4,inf} compactness bounds (S22)-(S24) at M = 480, delta = 1/100:
    // B_1 = 6 + 19 = 25, E_2 = 12 + 78 = 90.
    let comp = verify_w4inf_compactness_bounds(CompactnessParams {
        m_num: 480,
        m_den: 1,
        delta_num: 1,
        delta_den: 100,
    })
    .expect("compactness bounds must verify");
    assert_eq!(comp.b1_num, 25 * comp.b1_den);
    assert_eq!(comp.e2_num, 90 * comp.e2_den);
    // L_M = (9 + 350)*26^2 + 2*(3/2 + 50)*90*26 = 359*676 + 103*2340 = 242684 + 241020 = 483704.
    assert_eq!(comp.rem_num * 100, 483_704 * comp.rem_den);

    // exact 300-face / 125-cell primal-dual verification for Record 7
    // (row = 0, signs = [1, 1, 1], exact objective 1431896709 / 134217728, 246 nonzero faces):
    const CANONICAL_REC7_FLOW: [i8; FACE_COUNT_5X5X5] = [
        1, 0, 1, -1, -1, -1, 1, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, -1, -1, 1, -1, 0, 0, 1, 0, -1, 1,
        0, 0, -1, 1, -1, 1, -1, -1, 0, 1, -1, 1, 0, -1, -1, 1, 1, 1, 1, -1, 1, 0, -1, -1, 1, 1, 0,
        0, 0, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 0, 1, -1, 0, -1, -1, -1, 1, 1, -1, 0, 0,
        -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 0, -1, 0, -1, -1, 1, 1, 0, -1,
        -1, 1, 1, -1, 1, -1, 0, 1, -1, 1, 0, -1, 1, 1, 1, -1, 1, -1, 0, 1, -1, 1, 1, -1, -1, 1, 1,
        1, 1, -1, 1, -1, 0, 1, -1, -1, -1, 0, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 0, 1, -1, -1,
        -1, -1, 1, 1, 1, -1, 0, 1, -1, -1, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, 1, -1, 0, 1, 1, -1, 0,
        -1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, -1, -1, 1, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 1, 0, -1,
        -1, 1, 0, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1,
        -1, 0, 0, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 0, 1, 1, 1, 1, 0, -1, -1, -1, 1, 1,
        1, 1, -1, -1, 1, -1, -1, 1, 1, 0, -1, -1, -1, 0, 1, 1, -1, -1, -1, 0, 1, 0, -1, -1, -1, 0,
        1, 1, 1, 1, 1, 1, 0,
    ];
    let mut cost_num = [0_i64; FACE_COUNT_5X5X5];
    let nz_costs: [(usize, i64); 36] = [
        (6, 6_139_485),
        (7, -33_263_802),
        (8, 15_060_573),
        (11, -33_263_802),
        (12, 166_889_844),
        (13, -109_498_554),
        (16, 15_060_573),
        (17, -109_498_554),
        (18, -21_434_787),
        (31, -127_620_119),
        (32, 770_491_438),
        (33, -147_665_943),
        (36, 770_491_438),
        (37, -4_558_602_332),
        (38, 1_086_424_110),
        (41, -147_665_943),
        (42, 1_086_424_110),
        (43, 236_973_033),
        (56, 4_512_023),
        (57, -58_543_662),
        (58, -60_278_505),
        (61, -58_543_662),
        (62, 592_630_876),
        (63, 432_730_578),
        (66, -60_278_505),
        (67, 432_730_578),
        (68, 74_225_943),
        (81, -1_356_637),
        (82, 11_999_930),
        (83, 6_401_187),
        (86, 11_999_930),
        (87, -100_965_748),
        (88, -45_786_438),
        (91, 6_401_187),
        (92, -45_786_438),
        (93, -7_533_405),
    ];
    for (idx, val) in nz_costs {
        cost_num[idx] = val;
    }
    let pi_zero = [0_i64; CELL_COUNT_5X5X5];
    let dual = verify_conducting_box_circulation_duality(CirculationDualParams {
        flow: &CANONICAL_REC7_FLOW,
        cost_num: &cost_num,
        cost_den: 1_073_741_824,
        potential_num: &pi_zero,
    })
    .expect("Record 7 primal-dual 300-face circulation must certify");
    assert_eq!(dual.nonzero_face_count, 246);
    assert_eq!(dual.exact_objective_num, 8 * 1_431_896_709);

    // Directly derive the 9/8 (= 72/64) cubic perturbation stencil prefactor from CANONICAL_REC7_FLOW
    // using the linear-in-lambda basis weights:
    //   phi'_{-1..2} lambda-weights = [+1, -3, +3, -1] / 4,
    //   psi_{0..2}   lambda-weights = [-1, +2, -1] / 4.
    // Contraction over the 36 central x-faces around cell (2, 2, 2) reproduces 72 / 64 = 9 / 8,
    // hence (72/64) * v(1/4) * v(3/4)^2 = 243 / 134_217_728 (while the zero circulation gives 0).
    let wx: [i64; 4] = [1, -3, 3, -1];
    let wyz: [i64; 3] = [-1, 2, -1];
    let mut rec7_stencil_num: i64 = 0;
    let mut zero_stencil_num: i64 = 0;
    let zero_flow = [0_i8; FACE_COUNT_5X5X5];
    for (ix, &wx_val) in wx.iter().enumerate() {
        for (jy, &wy_val) in wyz.iter().enumerate() {
            for (kz, &wz_val) in wyz.iter().enumerate() {
                let idx = 25 * ix + 5 * (jy + 1) + (kz + 1);
                let weight = wx_val * wy_val * wz_val;
                rec7_stencil_num += (CANONICAL_REC7_FLOW[idx] as i64) * weight;
                zero_stencil_num += (zero_flow[idx] as i64) * weight;
            }
        }
    }
    assert_eq!(rec7_stencil_num, 72); // 72 / 64 = 9 / 8
    assert_eq!(zero_stencil_num, 0);
    // v(1/4) = v(3/4) = (3/16) * (1 - 15/16) = 3 / 256 -> v^3 = 27 / 16_777_216.
    // (72 / 64) * (27 / 16_777_216) = (9 * 27) / (8 * 16_777_216) = 243 / 134_217_728.
    assert_eq!(
        (rec7_stencil_num as u64) * 27 * r_half.cubic_coeff_den,
        r_half.cubic_coeff_num * 64 * 16_777_216
    );

    // Nonzero-potential primal-dual test: single 4-face loop around cells (0,0,0)-(1,0,0)-(1,1,0)-(0,1,0)
    // with nonzero gradient-added cost vector a = D^T pi + e_loop (pi nonzero at cell 0):
    // x-face (1,0,0) = idx 0 (tail 0 -> head 25): flow +1
    // y-face (1,1,0) = idx 120 (tail 25 -> head 30): flow +1
    // x-face (1,1,0) = idx 5 (tail 5 -> head 30): flow -1
    // y-face (0,1,0) = idx 100 (tail 0 -> head 5): flow -1
    let mut loop_flow = [0_i8; FACE_COUNT_5X5X5];
    loop_flow[0] = 1;
    loop_flow[120] = 1;
    loop_flow[5] = -1;
    loop_flow[100] = -1;
    let mut loop_pi = [0_i64; CELL_COUNT_5X5X5];
    loop_pi[0] = 7;
    // Set cost_num = D^T pi (so reduced cost = 0 except +3 on face 0 -> primal = 3, dual = 3!):
    // Faces incident to cell 0: x-face idx 0 (tail=0 -> +7), y-face idx 100 (tail=0 -> +7), z-face idx 200 (tail=0 -> +7).
    let mut loop_cost = [0_i64; FACE_COUNT_5X5X5];
    loop_cost[0] = 10; // reduced = 10 - 7 = +3
    loop_cost[100] = 7; // reduced = 7 - 7 = 0
    loop_cost[200] = 7; // reduced = 7 - 7 = 0
    let loop_audit = verify_conducting_box_circulation_duality(CirculationDualParams {
        flow: &loop_flow,
        cost_num: &loop_cost,
        cost_den: 1,
        potential_num: &loop_pi,
    })
    .expect("nonzero-potential circulation duality must certify");
    assert_eq!(loop_audit.exact_objective_num, 3);
    assert_eq!(loop_audit.nonzero_face_count, 4);

    // Broken divergence must be rejected with MarginFailed.
    let mut bad_flow = loop_flow;
    bad_flow[0] = 0;
    assert_eq!(
        verify_conducting_box_circulation_duality(CirculationDualParams {
            flow: &bad_flow,
            cost_num: &loop_cost,
            cost_den: 1,
            potential_num: &loop_pi,
        }),
        Err(ShockBarrierStokesSplineError::MarginFailed)
    );

    // Non-optimal dual potential (strict duality gap primal != dual) must fail with MarginFailed.
    let mut bad_pi = loop_pi;
    bad_pi[0] = 6;
    assert_eq!(
        verify_conducting_box_circulation_duality(CirculationDualParams {
            flow: &loop_flow,
            cost_num: &loop_cost,
            cost_den: 1,
            potential_num: &bad_pi,
        }),
        Err(ShockBarrierStokesSplineError::MarginFailed)
    );

    // Out-of-range flow entry |f_e| > 1 must fail with Domain.
    let mut oob_flow = loop_flow;
    oob_flow[0] = 2;
    assert_eq!(
        verify_conducting_box_circulation_duality(CirculationDualParams {
            flow: &oob_flow,
            cost_num: &loop_cost,
            cost_den: 1,
            potential_num: &loop_pi,
        }),
        Err(ShockBarrierStokesSplineError::Domain)
    );
}

proptest! {
    #[test]
    fn proptest_transonic_escape_holds_for_all_s_gt_19_over_15(
        s_den in 1_u64..=100,
        extra in 1_u64..=200,
        a_den in 2_u64..=100,
        a_num in 1_u64..=99,
        q_abs in 1_u64..=100,
        q_den in 1_u64..=100,
    ) {
        prop_assume!(a_num < a_den);
        // s = 19/15 + extra/(15 * s_den) > 19/15:
        let s_num = 19 * s_den + extra;
        let den = 15 * s_den;
        if s_num <= 100_000 && den <= 100_000 {
            let esc = verify_transonic_halfspace_escape(TransonicEscapeParams {
                s_num,
                s_den: den,
                a_num,
                a_den,
                q_num: -(q_abs as i64),
                q_den,
            }).expect("every transonic s > 19/15 with Q < 0 must escape u >= u_+");
            prop_assert!(esc.neg_d_plus_times_80_s_sq > 0);
            prop_assert!(esc.kappa_u_prime_num < 0);
            prop_assert!(esc.kappa_u_prime_den > 0);
        }
    }

    #[test]
    fn proptest_universal_linear_exact_identity_holds_for_all_symmetric_m(
        e_num in 1_u64..=15,
        h_extra in 0_u64..=30,
        m11 in -20_i64..=20,
        m12 in -20_i64..=20,
        m13 in -20_i64..=20,
        m22 in -20_i64..=20,
        m23 in -20_i64..=20,
        m33 in -20_i64..=20,
    ) {
        let h_num = e_num + h_extra;
        let audit = verify_universal_linear_exact_collapse(UniversalLinearExactParams {
            h_num,
            e_num,
            grid_den: 50,
            m_den: 100,
            m11,
            m12,
            m13,
            m22,
            m23,
            m33,
            c2_num: 1_000,
            c2_den: 1,
            c3_num: 1_000,
            c3_den: 1,
        }).expect("universal residual & energy identities must hold for EVERY symmetric 3x3 M");
        prop_assert!(audit.universal_residual_identity_verified);
        prop_assert!(audit.universal_energy_identity_verified);
        if audit.fine_layer_consistency_holds {
            prop_assert!(audit.universal_quadratic_energy_bound_verified);
        }
    }
}

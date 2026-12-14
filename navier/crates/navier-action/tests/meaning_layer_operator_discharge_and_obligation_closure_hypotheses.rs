//! Exact rational and fixed-width kernel companions for
//! `RadiiSteady.lean` and `FiniteOperatorDischargeAndObligationClosureHypotheses.lean`.

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeSet;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

fn pow2(g: u32) -> BigInt {
    BigInt::one() << (g as usize)
}

fn ceil_rat(x: &BigRational) -> BigInt {
    let q = x.numer() / x.denom();
    let r = x.numer() % x.denom();
    if r.is_zero() || x.is_negative() {
        q
    } else {
        q + BigInt::one()
    }
}

fn outward_dyadic(x: &BigRational, g: u32) -> BigRational {
    let scale = pow2(g);
    let scaled = x * BigRational::from_integer(scale.clone());
    BigRational::new(ceil_rat(&scaled), scale)
}

fn radii_rat_predicate(
    y: &BigRational,
    z1: &BigRational,
    z2: &BigRational,
    r: &BigRational,
) -> bool {
    let zero = BigRational::zero();
    let one = BigRational::one();
    let two = rat(2, 1);
    y >= &zero
        && z1 >= &zero
        && z2 >= &zero
        && r > &zero
        && y + z1 * r + z2 * r * r <= *r
        && z1 + two * z2 * r < one
}

fn radii_mirror_unbounded(y: &BigInt, z1: &BigInt, z2: &BigInt, r: &BigInt, g: u32) -> bool {
    let zero = BigInt::zero();
    if y < &zero || z1 < &zero || z2 < &zero || r <= &zero {
        return false;
    }
    let s = pow2(g);
    let s2 = &s * &s;
    let lhs = y * &s2 + z1 * r * &s + z2 * r * r;
    let rhs = r * &s2;
    let deriv = z1 * &s + BigInt::from(2) * z2 * r;
    lhs <= rhs && deriv < s2
}

#[derive(Clone)]
struct ObligationRule {
    concl: &'static str,
    reqs: Vec<&'static str>,
}

fn least_fixed_point_discharged(
    rules: &[ObligationRule],
    base: &[&'static str],
) -> BTreeSet<&'static str> {
    let mut closed: BTreeSet<&'static str> = base.iter().copied().collect();
    loop {
        let mut changed = false;
        for rule in rules {
            if !closed.contains(rule.concl) && rule.reqs.iter().all(|req| closed.contains(req)) {
                closed.insert(rule.concl);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    closed
}

#[test]
fn h1_dual_route_nonzero_steady_ns_certificate_and_abi_divergence() {
    // Concrete 2-mode non-shear steady 3D NS certificate:
    // ||uBar|| = 1/8, Y0 = 1/64, Z1 = 1/4, Z2 = 1, r = 1/16 < 1/8 at grid_shift = 6.
    assert_eq!(
        check_radii_polynomial_contraction(1, 16, 64, 4, 6),
        HomStatus::Ok
    );
    assert!(radii_mirror_unbounded(
        &BigInt::from(1),
        &BigInt::from(16),
        &BigInt::from(64),
        &BigInt::from(4),
        6
    ));
    let (y, z1, z2, r) = (rat(1, 64), rat(1, 4), rat(1, 1), rat(1, 16));
    assert!(radii_rat_predicate(&y, &z1, &z2, &r));
    // Nontriviality guard: r = 1/16 < 1/8 = ||uBar|| excludes uStar = 0.
    let ubar_norm = rat(1, 8);
    assert!(r < ubar_norm);
    assert_eq!(&ubar_norm - &r, rat(1, 16));

    // Route divergence at grid_shift = 129:
    // unbounded Nat mirror accepts (0, 0, 1, 1, 129), while Rust ABI returns InvalidScale.
    assert!(radii_mirror_unbounded(
        &BigInt::zero(),
        &BigInt::zero(),
        &BigInt::one(),
        &BigInt::one(),
        129
    ));
    assert_eq!(
        check_radii_polynomial_contraction(0, 0, 1, 1, 129),
        HomStatus::InvalidScale
    );
    // At boundary grid_shift = 128, both routes accept.
    assert_eq!(
        check_radii_polynomial_contraction(0, 0, 1, 1, 128),
        HomStatus::Ok
    );
}

#[test]
fn h2_robust_dyadic_completeness_and_fixed_grid_obstructions() {
    // Positive robust dyadic completeness check matching outward rounding margin law.
    let (y, z1, z2, r) = (rat(1, 100), rat(1, 5), rat(1, 3), rat(1, 4));
    let eta0 = &r - &y - &z1 * &r - &z2 * &r * &r;
    let eta1 = BigRational::one() - &z1 - rat(2, 1) * &z2 * &r;
    assert!(eta0 > BigRational::zero() && eta1 > BigRational::zero());
    for g in 2u32..=16 {
        let h = BigRational::new(BigInt::one(), pow2(g));
        let margin_ok = &h * (BigRational::one() + &r + &r * &r) <= &eta0 / rat(2, 1)
            && &h * (BigRational::one() + rat(2, 1) * &r) <= &eta1 / rat(2, 1);
        let y_hat = outward_dyadic(&y, g);
        let z1_hat = outward_dyadic(&z1, g);
        let z2_hat = outward_dyadic(&z2, g);
        if margin_ok {
            assert!(radii_rat_predicate(&y_hat, &z1_hat, &z2_hat, &r));
            let s = pow2(g);
            let y_u = u128::try_from((&y_hat * BigRational::from_integer(s.clone())).to_integer())
                .unwrap();
            let z1_u =
                u128::try_from((&z1_hat * BigRational::from_integer(s.clone())).to_integer())
                    .unwrap();
            let z2_u =
                u128::try_from((&z2_hat * BigRational::from_integer(s.clone())).to_integer())
                    .unwrap();
            let r_u = u128::try_from((&r * BigRational::from_integer(s)).to_integer()).unwrap();
            assert_eq!(
                check_radii_polynomial_contraction(y_u, z1_u, z2_u, r_u, g),
                HomStatus::Ok
            );
        }
    }

    // Universal fixed-grid obstruction instantiated at both G_max = 64 and Rust ABI G_max = 128.
    for g_max in [64u32, 128u32] {
        let tiny_z1 = BigRational::one() - BigRational::new(BigInt::one(), pow2(g_max + 1));
        assert!(radii_rat_predicate(
            &BigRational::zero(),
            &tiny_z1,
            &BigRational::zero(),
            &BigRational::one()
        ));
        for g in 0u32..=g_max {
            let rounded = outward_dyadic(&tiny_z1, g);
            assert!(rounded >= BigRational::one());
            assert!(!radii_rat_predicate(
                &BigRational::zero(),
                &rounded,
                &BigRational::zero(),
                &BigRational::one()
            ));
        }

        // Subgrid feasible radius collapse: y = 1/4 - 2^(-(2*g_max + 2)).
        let y_sub = rat(1, 4) - BigRational::new(BigInt::one(), pow2(2 * g_max + 2));
        let r_sub = rat(1, 2) - BigRational::new(BigInt::one(), pow2(g_max + 2));
        assert!(radii_rat_predicate(
            &y_sub,
            &BigRational::zero(),
            &BigRational::one(),
            &r_sub
        ));
        for g in 0u32..=g_max {
            let y_hat = outward_dyadic(&y_sub, g);
            assert!(y_hat >= rat(1, 4));
            assert!(!radii_rat_predicate(
                &y_hat,
                &BigRational::zero(),
                &BigRational::one(),
                &r_sub
            ));
        }
    }
}

#[test]
fn h3_block_defect_fiber_subspace_and_dealiasing_counterexamples() {
    // 2x2 off-diagonal defect [[0, 2], [2, 0]] has diagonal norm 0 and l1 column norm 2.
    let cross = [[rat(0, 1), rat(2, 1)], [rat(2, 1), rat(0, 1)]];
    let diag_est = cross[0][0].abs().max(cross[1][1].abs());
    let l1_norm =
        (cross[0][0].abs() + cross[1][0].abs()).max(cross[0][1].abs() + cross[1][1].abs());
    assert_eq!(diag_est, rat(0, 1));
    assert_eq!(l1_norm, rat(2, 1));

    // Euclidean R^2 fiber -> l1 sum norm has exact squared norm 2 vs row-sum squared norm 4.
    let (x, y) = (rat(1, 1), rat(1, 1));
    assert_eq!(
        (x.abs() + y.abs()) * (x.abs() + y.abs()),
        rat(2, 1) * (&x * &x + &y * &y)
    );
    assert!(rat(2, 1) < rat(4, 1));

    // Ambient [[1, -1], [1, -1]] has ambient l1 norm 2 but vanishes on {(a, a)}.
    let amb = [[rat(1, 1), rat(-1, 1)], [rat(1, 1), rat(-1, 1)]];
    let amb_l1 = (amb[0][0].abs() + amb[1][0].abs()).max(amb[0][1].abs() + amb[1][1].abs());
    assert_eq!(amb_l1, rat(2, 1));
    for a in [-3i64, -1, 0, 2, 7] {
        let ar = rat(a, 1);
        assert_eq!(&amb[0][0] * &ar + &amb[0][1] * &ar, BigRational::zero());
        assert_eq!(&amb[1][0] * &ar + &amb[1][1] * &ar, BigRational::zero());
    }

    // Sharp de-aliasing thresholds for degree-2 convolution of [-N, N]:
    // M = 3N wraps 2N -> -N in [-N, N]; M = 4N wraps 2N -> -2N in [-2N, 2N];
    // M = 3N + 1 protects [-N, N]; M = 4N + 1 protects [-2N, 2N].
    for n in 1i64..=12 {
        assert_eq!((-n) + 3 * n, 2 * n);
        assert_eq!((-2 * n) + 4 * n, 2 * n);
        let m_gal = 3 * n + 1;
        for k in -n..=n {
            assert!(k + m_gal > 2 * n);
            assert!(k - m_gal < -2 * n);
        }
        let m_full = 4 * n + 1;
        for k in (-2 * n)..=(2 * n) {
            assert!(k + m_full > 2 * n);
            assert!(k - m_full < -2 * n);
        }
    }

    // Linearized convection high-frequency mode scaling: exact ratio (m / m^2) = 1/m,
    // refuting O(1/m^2) decay for every m >= 1.
    for m in 1i64..=20 {
        let ratio = rat(m, m * m);
        assert_eq!(ratio, rat(1, m));
        if m >= 2 {
            assert!(ratio > rat(1, m * m));
        }
    }
}

#[test]
fn h4_obligation_graph_least_fixed_point_anti_evasion_invariants() {
    let base_rules = vec![ObligationRule {
        concl: "steady_headline",
        reqs: vec!["injective", "residual", "linear_defect", "quadratic"],
    }];
    let closed_before = least_fixed_point_discharged(&base_rules, &[]);
    assert!(!closed_before.contains("steady_headline"));

    // Rewriting the target rule to depend on a fresh wrapper node leaves target undischarged
    // whenever any underlying premise is missing, and discharges it iff all four hold.
    let bundled = vec![
        ObligationRule {
            concl: "steady_headline",
            reqs: vec!["bundle_all"],
        },
        ObligationRule {
            concl: "bundle_all",
            reqs: vec!["injective", "residual", "linear_defect", "quadratic"],
        },
    ];
    assert!(!least_fixed_point_discharged(&bundled, &[]).contains("steady_headline"));
    assert!(
        !least_fixed_point_discharged(&bundled, &["injective", "residual", "quadratic"])
            .contains("steady_headline")
    );
    assert!(
        least_fixed_point_discharged(
            &bundled,
            &["injective", "residual", "linear_defect", "quadratic"]
        )
        .contains("steady_headline")
    );

    // Attaching a closed island leaves target undischarged.
    let mut with_island = base_rules.clone();
    with_island.push(ObligationRule {
        concl: "island_lemma",
        reqs: vec![],
    });
    let closed_island = least_fixed_point_discharged(&with_island, &[]);
    assert!(closed_island.contains("island_lemma"));
    assert!(!closed_island.contains("steady_headline"));

    // Supplying all four premises closes steady_headline.
    let closed_all = least_fixed_point_discharged(
        &base_rules,
        &["injective", "residual", "linear_defect", "quadratic"],
    );
    assert!(closed_all.contains("steady_headline"));

    // Cyclic mutual implication A <- [B], B <- [A] never discharges either node.
    let cyclic = vec![
        ObligationRule {
            concl: "A",
            reqs: vec!["B"],
        },
        ObligationRule {
            concl: "B",
            reqs: vec!["A"],
        },
    ];
    let closed_cyclic = least_fixed_point_discharged(&cyclic, &[]);
    assert!(!closed_cyclic.contains("A"));
    assert!(!closed_cyclic.contains("B"));
}

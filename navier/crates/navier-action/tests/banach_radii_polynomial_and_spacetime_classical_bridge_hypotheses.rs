//! Exact kernel-replay and finite-truncation companions for
//! `BanachRadiiPolynomialAndSpaceTimeClassicalBridgeHypotheses.lean`.

use navier_arith::hom_poly::{HomStatus, check_radii_polynomial_contraction};
use num_bigint::BigInt;
use num_rational::BigRational;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[test]
fn aeneas_inward_rounding_saddle_node_falsification_and_outward_repair() {
    // True scalar fixed-point problem `x = 9/32 + (31/32) * x^2`:
    // Discriminant `1 - 4 * (9/32) * (31/32) = 1 - 279/256 = -23/256 < 0` => NO real fixed point!
    let y_true = rat(9, 32);
    let z2_true = rat(31, 32);
    let disc = rat(1, 1) - rat(4, 1) * &y_true * &z2_true;
    assert_eq!(disc, rat(-23, 256));
    assert!(disc < rat(0, 1));

    // Flooring `(9/32, 31/32)` onto the `1/16` grid (`grid_shift = 4`) produces `(4, 0, 15, r=8)`,
    // which falsely passes the exact Rust radii-polynomial kernel!
    assert_eq!(
        check_radii_polynomial_contraction(4, 0, 15, 8, 4),
        HomStatus::Ok
    );

    // Outward (ceiling) rounding onto the `1/16` grid produces `(5, 0, 16, r=8)`,
    // which the exact Rust kernel properly rejects with `BracketFailed`!
    assert_eq!(
        check_radii_polynomial_contraction(5, 0, 16, 8, 4),
        HomStatus::BracketFailed
    );

    // Genuine contractive positive witness: `x = 1/8 + (1/2) * x^2` on `grid_shift = 4`:
    // outward-rounded `(y=2, z1=0, z2=8, r=4)` satisfies `2/16 + (8/16)*(1/16) = 5/32 <= 4/16`
    // and `2 * (8/16) * (4/16) = 1/4 < 1`, passing cleanly with `HomStatus::Ok`.
    assert_eq!(
        check_radii_polynomial_contraction(2, 0, 8, 4, 4),
        HomStatus::Ok
    );
}

#[test]
fn asymmetric_preconditioner_symmetry_leak_and_singular_schur_witnesses() {
    // `Z/2`-equivariant system `F(x, y) = (x - 2, y)`, symmetric seed `uBar = (1, 0)`.
    let f = |u: [BigRational; 2]| -> [BigRational; 2] { [&u[0] - rat(2, 1), u[1].clone()] };
    let u_bar = [rat(1, 1), rat(0, 1)];
    let fu = f(u_bar.clone());
    // Non-equivariant preconditioner `A_asym(a, b) = (a, a + b)` leaks out of `y = 0`:
    let t_asym = [&u_bar[0] - &fu[0], &u_bar[1] - (&fu[0] + &fu[1])];
    assert_eq!(t_asym, [rat(2, 1), rat(1, 1)]);
    assert_ne!(t_asym[1], rat(0, 1));

    // Rank-1 non-injective `A_rank1(a, b) = (a, 0)` has spurious fixed point `(2, 1)`:
    let u_spur = [rat(2, 1), rat(1, 1)];
    let f_spur = f(u_spur.clone());
    assert_eq!(f_spur[0], rat(0, 1));
    assert_ne!(f_spur[1], rat(0, 1));

    // Block-diagonal invertible `J_FF = 1, D = 1` with `J_FT = J_TF = 1` has kernel `(1, -1)`.
    let j_apply = |x: [BigRational; 2]| -> [BigRational; 2] { [&x[0] + &x[1], &x[0] + &x[1]] };
    assert_eq!(j_apply([rat(1, 1), rat(-1, 1)]), [rat(0, 1), rat(0, 1)]);
}

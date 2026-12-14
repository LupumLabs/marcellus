//! Exact arithmetic and streaming matrix companions for
//! `HilbertTailSmoothingAndTameMetricHypotheses.lean`.

use navier_arith::hom_poly::{
    HomStatus, I256_ZERO, U512, WeightedMatrix2x2Input, check_sym_matrix_factor_dd_deg0,
    check_temporal_block_majorant, check_u512_product_lt_shifted,
    check_weighted_matrix_contraction_2x2, i256_from_i64, mul_mag4_full,
    sym_dd_factor_index_checked, sym_dd_upper_slot_checked, u512_add,
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Signed;

fn rat(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

struct SymFactorDdMeta {
    dim: usize,
    rank: usize,
    require_strict: bool,
}

/// Row-streaming degree-0 symmetric factor-DD checker (`O(1)` matrix stack memory):
/// checks `s * M - V^T diag(w) V` is diagonally dominant with margin vector `margins`
/// (`margins[i] > 0` for SPD, `>= 0` for PSD), where `target_upper` stores the upper triangle
/// of symmetric `M` in row-major packed order `i <= j`.
fn check_sym_factor_dd_streaming(
    meta: &SymFactorDdMeta,
    scale: &BigInt,
    target_upper: &[BigInt],
    factor_rows: &[BigInt],
    weights: &[BigInt],
    margins: &[BigInt],
) -> Result<(), &'static str> {
    let dim = meta.dim;
    let rank = meta.rank;
    let require_strict = meta.require_strict;
    if dim == 0 || dim > 200 || rank > 200 {
        return Err("dim_or_rank_cap");
    }
    if scale <= &BigInt::from(0) {
        return Err("nonpositive_scale");
    }
    if target_upper.len() != dim * (dim + 1) / 2
        || factor_rows.len() != rank * dim
        || weights.len() != rank
        || margins.len() != dim
    {
        return Err("length_mismatch");
    }
    for w in weights {
        if w < &BigInt::from(0) {
            return Err("negative_weight");
        }
    }
    let upper_idx = |r: usize, c: usize| -> usize {
        let (a, b) = if r <= c { (r, c) } else { (c, r) };
        a * dim - a * (a.saturating_sub(1)) / 2 + (b - a)
    };
    for (i, margin_i) in margins.iter().enumerate() {
        if require_strict && margin_i <= &BigInt::from(0) {
            return Err("nonpositive_margin");
        }
        if !require_strict && margin_i < &BigInt::from(0) {
            return Err("negative_margin");
        }
        let mut diag = BigInt::from(0);
        let mut off_sum = BigInt::from(0);
        for j in 0..dim {
            let mut r_ij = scale * &target_upper[upper_idx(i, j)];
            for (k, wk) in weights.iter().enumerate() {
                r_ij -= wk * &factor_rows[k * dim + i] * &factor_rows[k * dim + j];
            }
            if i == j {
                diag = r_ij;
            } else {
                off_sum += r_ij.abs();
            }
        }
        if diag < margin_i + &off_sum {
            return Err("dd_failed");
        }
    }
    Ok(())
}

#[test]
fn h2_tensor_sos_k7_threshold_and_k5_h1_margins() {
    // Traceless diagonal `S = diag(l0, l1, -(l0 + l1))` spectral-gap SOS identity for all 3 pairs
    // plus traceless diagonal slice identity `c0^2 - c0*c1 + c1^2 = D^2` and `(2/3) D^2 ||S||_F^2` bound.
    for (l0, l1, y, z) in [
        (rat(1, 1), rat(0, 1), rat(2, 1), rat(-1, 3)),
        (rat(3, 2), rat(-5, 7), rat(-4, 5), rat(7, 3)),
    ] {
        let l2 = -(&l0 + &l1);
        let s_frob_sq = &l0 * &l0 + &l1 * &l1 + &l2 * &l2;
        assert_eq!(
            rat(2, 1) * &s_frob_sq - (&l0 - &l1) * (&l0 - &l1),
            rat(3, 1) * (&l0 + &l1) * (&l0 + &l1)
        );
        assert_eq!(
            rat(2, 1) * &s_frob_sq - (&l0 - &l2) * (&l0 - &l2),
            rat(3, 1) * (&l0 + &l2) * (&l0 + &l2)
        );
        assert_eq!(
            rat(2, 1) * &s_frob_sq - (&l1 - &l2) * (&l1 - &l2),
            rat(3, 1) * (&l1 + &l2) * (&l1 + &l2)
        );
        let d = &y * &y + &y * &z + &z * &z;
        let c0 = &y * &y - (&y + &z) * (&y + &z);
        let c1 = &z * &z - (&y + &z) * (&y + &z);
        assert_eq!(&c0 * &c0 - &c0 * &c1 + &c1 * &c1, &d * &d);
        let contraction = &y * &y * &l0 + &z * &z * &l1 + (&y + &z) * (&y + &z) * &l2;
        assert!(rat(2, 3) * &d * &d * &s_frob_sq >= &contraction * &contraction);
    }

    // Equal-ABC `sqrt(6) < 49/20`, `H^2` cutoff `K = 6` negative vs `K = 7` positive,
    // and `H^1` cutoff `K = 5` strictly positive through `R = 13.5`, evaluated from their formulas.
    let eta2 = |r: BigRational, j: i64, kappa: i64| -> BigRational {
        let j_r = rat(j, 1);
        let k_r = rat(kappa, 1);
        rat(1, 1) - (r / &j_r) * (rat(49, 20) + (rat(2, 1) + rat(99, 70)) / k_r + rat(1, 1) / &j_r)
    };
    let eta1 = |r: BigRational| -> BigRational {
        rat(1, 1) - (r / rat(26, 1)) * (rat(99, 70) + rat(1, 5))
    };
    assert!(rat(6, 1) < rat(49, 20) * rat(49, 20));
    let e2_k6 = eta2(rat(3_261, 250), 37, 6);
    let e2_k7 = eta2(rat(3_261, 250), 50, 7);
    assert_eq!(e2_k6, rat(-442_404, 5_989_375));
    assert!(e2_k6 < rat(0, 1));
    assert_eq!(e2_k7, rat(13_988_327, 61_250_000));
    assert!(e2_k7 > rat(0, 1));
    for (r, expected) in [
        (rat(12, 1), rat(116, 455)),
        (rat(13, 1), rat(27, 140)),
        (rat(3_261, 250), rat(86_507, 455_000)),
        (rat(27, 2), rat(589, 3_640)),
    ] {
        let val = eta1(r);
        assert_eq!(val, expected);
        assert!(val > rat(0, 1));
    }

    // Corrected `K = 5` `O_24` irrep multiplicities sum to `1028` (rejecting stale `1018`)
    // and match `sum m_i^2 = 44076`, `sum m_i^3 = 5033132`.
    let mults = [(1_usize, 39_usize), (1, 45), (2, 88), (3, 131), (3, 125)];
    let dim_sum: usize = mults.iter().map(|(d, m)| d * m).sum();
    let sq_sum: usize = mults.iter().map(|(_, m)| m * m).sum();
    let cube_sum: usize = mults.iter().map(|(_, m)| m * m * m).sum();
    assert_eq!(dim_sum, 1028);
    assert_eq!(sq_sum, 44_076);
    assert_eq!(cube_sum, 5_033_132);
    assert_ne!(36 + 46 + 2 * 84 + 3 * 131 + 3 * 125, 1028);
}

fn u256_from_biguint(x: &BigUint) -> [u64; 4] {
    let mut limbs = [0u64; 4];
    let digits = x.to_u64_digits();
    assert!(digits.len() <= 4, "operand exceeds U256");
    for (dst, src) in limbs.iter_mut().zip(digits.iter()) {
        *dst = *src;
    }
    limbs
}

fn u512_to_biguint(limbs: [u64; 8]) -> BigUint {
    let mut bytes = [0u8; 64];
    for (i, limb) in limbs.iter().enumerate() {
        bytes[i * 8..(i + 1) * 8].copy_from_slice(&limb.to_le_bytes());
    }
    BigUint::from_bytes_le(&bytes)
}

#[test]
fn gevrey_fourth_power_gates_tame_metric_schur_and_streaming_dd_dim_131_200() {
    // Cubic shell identity `(2n + 1)^3 - (2n - 1)^3 = 24 n^2 + 2 <= 26 n^2`.
    for n in 1_u64..=64 {
        let shell = (2 * n + 1).pow(3) - (2 * n - 1).pow(3);
        assert_eq!(shell, 24 * n * n + 2);
        assert!(shell <= 26 * n * n);
    }

    // Gevrey fourth-power Picard gate: `L <= 1/4` and `Q * rho <= 1/8` => self-map & contraction.
    let (l, q_rho) = (rat(1, 4), rat(1, 8));
    let rho = rat(3, 2);
    assert!(&rho + rat(2, 1) * &l * &rho + rat(4, 1) * &q_rho * &rho <= rat(2, 1) * &rho);
    assert!(&l + rat(4, 1) * &q_rho < rat(1, 1));

    // Metric-aware Schur block guard requires `e_p >= 0`: `e_p = -1` falsely satisfies `b^2 <= e_p^2 h`.
    let check_metric_schur =
        |ep: &BigRational, h: &BigRational, b: &BigRational| -> Result<(), &'static str> {
            if ep < &rat(0, 1) {
                return Err("negative_ep");
            }
            if h <= &rat(0, 1) {
                return Err("nonpositive_h");
            }
            if b * b > ep * ep * h {
                return Err("schur_failed");
            }
            Ok(())
        };
    let (ep_bad, h, b) = (rat(-1, 1), rat(1, 1), rat(1, 1));
    assert!(&b * &b <= &ep_bad * &ep_bad * &h);
    assert_eq!(check_metric_schur(&ep_bad, &h, &b), Err("negative_ep"));
    assert_eq!(check_metric_schur(&rat(1, 1), &h, &b), Ok(()));

    // Diagonal-metric refutation on Hurwitz `J = [[1, 2], [-2, -3]]`: `-(p*1 + 1*p)/2 = -p < 0`.
    for p in [rat(1, 100), rat(1, 1), rat(1000, 1)] {
        assert!(-(&p + &p) / rat(2, 1) < rat(0, 1));
    }

    // Exact 451-bit Schur product from bounded operands (`35 + 206 = 241` bits and `150 + 60 = 210`
    // bits, each fitting inside `U256`), computed through production `navier_arith::hom_poly`
    // kernels `mul_mag4_full` and `u512_add` and verified against exact `BigUint`.
    let scale_max = (BigUint::from(1u8) << 35u32) - BigUint::from(1u8);
    let det_max = (BigUint::from(1u8) << 206u32) - BigUint::from(1u8);
    let target_max = (BigUint::from(1u8) << 150u32) - BigUint::from(1u8);
    let margin_max = (BigUint::from(1u8) << 60u32) - BigUint::from(1u8);
    let lhs_big = &scale_max * &det_max;
    let rhs_big = &target_max * &margin_max;
    assert_eq!(lhs_big.bits(), 241);
    assert_eq!(rhs_big.bits(), 210);
    let expected_prod = &lhs_big * &rhs_big;
    assert_eq!(expected_prod.bits(), 451);
    let prod_u512 = mul_mag4_full(u256_from_biguint(&lhs_big), u256_from_biguint(&rhs_big));
    assert_eq!(u512_to_biguint(prod_u512), expected_prod);
    assert_eq!(
        prod_u512[7] >> 3,
        0,
        "451-bit product must have all bits >= 451 clear"
    );
    // Exercise production `mul_mag4_full` carry propagation across all 8 `u64` limbs and
    // production `u512_add` limb carry plus overflow rejection at `2^512`.
    let max_u256 = [u64::MAX; 4];
    let max_u256_big = (BigUint::from(1u8) << 256u32) - BigUint::from(1u8);
    let sq_u512 = mul_mag4_full(max_u256, max_u256);
    assert_eq!(u512_to_biguint(sq_u512), &max_u256_big * &max_u256_big);
    let carry_sum = u512_add(
        U512 {
            limbs: [u64::MAX, u64::MAX, 0, 0, 0, 0, 0, 0],
        },
        U512 {
            limbs: [1, 0, 0, 0, 0, 0, 0, 0],
        },
    )
    .expect("carry across limb boundaries must succeed");
    assert_eq!(carry_sum.limbs, [0, 0, 1, 0, 0, 0, 0, 0]);
    assert_eq!(
        u512_add(
            U512 {
                limbs: [u64::MAX; 8],
            },
            U512 {
                limbs: [1, 0, 0, 0, 0, 0, 0, 0],
            },
        ),
        None
    );

    // Row-streaming symmetric factor-DD check at `dim = 131` (corrected `K = 5` `T_1`) and `dim = 200`.
    for dim in [131_usize, 200] {
        let mut upper = vec![BigInt::from(0); dim * (dim + 1) / 2];
        let mut idx = 0;
        for i in 0..dim {
            for j in i..dim {
                if i == j {
                    upper[idx] = BigInt::from(5);
                } else if j == i + 1 {
                    upper[idx] = BigInt::from(1);
                }
                idx += 1;
            }
        }
        // Rank-1 factor `V = [1, -1, 0, ..., 0]`, weight `1`, scale `2`:
        // row 0 has `diag = 2*5 - 1*1*1 = 9`, `r_01 = 2*1 - 1*(1)*(-1) = 3`, `off_sum = 3`
        // (exact zero slack at `margin[0] = 6`); row 1 has `diag = 9`, `r_10 = 3`, `r_12 = 2`,
        // `off_sum = 5` (exact zero slack at `margin[1] = 4`); rows `i >= 2` have `diag = 10`,
        // `off_sum <= 4`, `margin[i] = 5`.
        let mut factor_rows = vec![BigInt::from(0); dim];
        factor_rows[0] = BigInt::from(1);
        factor_rows[1] = BigInt::from(-1);
        let weights = vec![BigInt::from(1)];
        let mut margins = vec![BigInt::from(5); dim];
        margins[0] = BigInt::from(6);
        margins[1] = BigInt::from(4);
        let meta = SymFactorDdMeta {
            dim,
            rank: 1,
            require_strict: true,
        };
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &weights,
                &margins,
            ),
            Ok(())
        );
        // Raising `margin[0]` by 1 (`6 -> 7`) fails solely because of the off-diagonal factor
        // contribution (`r_01 = 3`, so `9 < 7 + 3`, whereas skipping factor off-diagonals would give `r_01 = 2` and `9 >= 7 + 2`).
        let mut off_factor_margins = margins.clone();
        off_factor_margins[0] = BigInt::from(7);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &weights,
                &off_factor_margins,
            ),
            Err("dd_failed")
        );
        // One-unit increase to off-diagonal `(0, 1)` breaks exact row-0 DD (`9 < 6 + 5`).
        let mut bumped_off = upper.clone();
        bumped_off[1] += BigInt::from(1);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &bumped_off,
                &factor_rows,
                &weights,
                &margins,
            ),
            Err("dd_failed")
        );
        // One-unit increase to factor weight `weights[0]` breaks exact row-0 DD (`8 < 6 + 4`).
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &[BigInt::from(2)],
                &margins,
            ),
            Err("dd_failed")
        );
        // Raising only the final row's margin from 5 to 8 passes with exact zero slack (`10 == 8 + 2`),
        // and raising it to 9 fails (`10 < 9 + 2`), exercising both the final row and lower-triangular lookup.
        let mut last_row_exact = margins.clone();
        last_row_exact[dim - 1] = BigInt::from(8);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &weights,
                &last_row_exact,
            ),
            Ok(())
        );
        last_row_exact[dim - 1] = BigInt::from(9);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &weights,
                &last_row_exact,
            ),
            Err("dd_failed")
        );
        // Negative off-diagonal residual (`upper[1] = -6` -> `r_01 = 2*(-6) - 1*(1)*(-1) = -11`)
        // must fail via `r_ij.abs()` (`9 < 6 + 11`), catching any signed-sum bug.
        let mut neg_off = upper.clone();
        neg_off[1] = BigInt::from(-6);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &neg_off,
                &factor_rows,
                &weights,
                &margins,
            ),
            Err("dd_failed")
        );
        // Rank-2 fixture exercising packed offset `k * dim` (`k = 1` supported on coordinate 2):
        // row 2 has `diag = 2*5 - 1*1*1 = 9`, `off_sum = 2 + 2 = 4`, exact zero-slack `margin[2] = 5`.
        // Raising `margin[2]` to `6` fails (`9 < 6 + 4`), whereas ignoring `k * dim` would leave
        // row 2 at `diag = 10` (`10 >= 6 + 4`) and wrongly pass.
        let mut rank2_factors = vec![BigInt::from(0); 2 * dim];
        rank2_factors[0] = BigInt::from(1);
        rank2_factors[1] = BigInt::from(-1);
        rank2_factors[dim + 2] = BigInt::from(1);
        let rank2_weights = vec![BigInt::from(1), BigInt::from(1)];
        let rank2_meta = SymFactorDdMeta {
            dim,
            rank: 2,
            require_strict: true,
        };
        assert_eq!(
            check_sym_factor_dd_streaming(
                &rank2_meta,
                &BigInt::from(2),
                &upper,
                &rank2_factors,
                &rank2_weights,
                &margins,
            ),
            Ok(())
        );
        let mut rank2_fail_margins = margins.clone();
        rank2_fail_margins[2] = BigInt::from(6);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &rank2_meta,
                &BigInt::from(2),
                &upper,
                &rank2_factors,
                &rank2_weights,
                &rank2_fail_margins,
            ),
            Err("dd_failed")
        );
        // Reject negative weight and nonpositive strict margin.
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &[BigInt::from(-1)],
                &margins,
            ),
            Err("negative_weight")
        );
        let mut zero_margins = margins;
        zero_margins[0] = BigInt::from(0);
        assert_eq!(
            check_sym_factor_dd_streaming(
                &meta,
                &BigInt::from(2),
                &upper,
                &factor_rows,
                &weights,
                &zero_margins,
            ),
            Err("nonpositive_margin")
        );

        // Exercise the production `no_std` row-streaming kernel `check_sym_matrix_factor_dd_deg0`
        // at `dim = 131` and `dim = 200` on the exact same rank-1 fixture (column-major upper triangle).
        let mut prod_upper = vec![I256_ZERO; dim * (dim + 1) / 2];
        for i in 0..dim {
            prod_upper[sym_dd_upper_slot_checked(dim, i, i).unwrap()] = i256_from_i64(5);
            if i + 1 < dim {
                prod_upper[sym_dd_upper_slot_checked(dim, i, i + 1).unwrap()] = i256_from_i64(1);
            }
        }
        let mut prod_factors = vec![I256_ZERO; dim];
        prod_factors[sym_dd_factor_index_checked(dim, 1, 0, 0).unwrap()] = i256_from_i64(1);
        prod_factors[sym_dd_factor_index_checked(dim, 1, 0, 1).unwrap()] = i256_from_i64(-1);
        let prod_weights = [i256_from_i64(1)];
        let mut prod_margins = vec![i256_from_i64(5); dim];
        prod_margins[0] = i256_from_i64(6);
        prod_margins[1] = i256_from_i64(4);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &prod_upper,
                &prod_factors,
                &prod_weights,
                &prod_margins,
            ),
            HomStatus::Ok
        );
        let mut prod_tight_fail = prod_margins.clone();
        prod_tight_fail[0] = i256_from_i64(7);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &prod_upper,
                &prod_factors,
                &prod_weights,
                &prod_tight_fail,
            ),
            HomStatus::SignFailed
        );
        // Weight `2` reduces row-0 diagonal from `9` to `8` and raises `|R_{0,1}|` from `3` to `4`
        // (`8 < 4 + 6`), distinguishing positive weight `2` from weight `1`.
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &prod_upper,
                &prod_factors,
                &[i256_from_i64(2)],
                &prod_margins,
            ),
            HomStatus::SignFailed
        );
        // Final row `dim - 1` has diagonal `10` and a single lower-triangular residual `R_{dim-1, dim-2} = 2`:
        // margin `8` passes exactly, while margin `9` fails (catching any omission of `j < i` entries).
        let mut prod_last_ok = prod_margins.clone();
        prod_last_ok[dim - 1] = i256_from_i64(8);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &prod_upper,
                &prod_factors,
                &prod_weights,
                &prod_last_ok,
            ),
            HomStatus::Ok
        );
        let mut prod_last_fail = prod_margins;
        prod_last_fail[dim - 1] = i256_from_i64(9);
        assert_eq!(
            check_sym_matrix_factor_dd_deg0(
                dim,
                1,
                true,
                i256_from_i64(2),
                &prod_upper,
                &prod_factors,
                &prod_weights,
                &prod_last_fail,
            ),
            HomStatus::SignFailed
        );
    }

    // Exercise production `check_u512_product_lt_shifted`, K3 `check_temporal_block_majorant`,
    // and F1 `check_weighted_matrix_contraction_2x2`.
    let r0_u256 = u256_from_biguint(&lhs_big);
    let c0_u256 = u256_from_biguint(&rhs_big);
    // `lhs_big * rhs_big < 2^451`, so comparing against `1 * 1 * 2^451` passes strictly, while `2^450` fails.
    assert_eq!(
        check_u512_product_lt_shifted(r0_u256, c0_u256, 0, [1, 0, 0, 0], [1, 0, 0, 0], 451, true),
        HomStatus::Ok
    );
    assert_eq!(
        check_u512_product_lt_shifted(r0_u256, c0_u256, 0, [1, 0, 0, 0], [1, 0, 0, 0], 450, true),
        HomStatus::BracketFailed
    );
    let k3_blocks = [[2, 0, 0, 0], [3, 0, 0, 0], [4, 0, 0, 0], [1, 0, 0, 0]];
    assert_eq!(
        check_temporal_block_majorant(2, 2, &k3_blocks, [6, 0, 0, 0], false),
        HomStatus::Ok
    );
    assert_eq!(
        check_temporal_block_majorant(2, 2, &k3_blocks, [6, 0, 0, 0], true),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_weighted_matrix_contraction_2x2(&WeightedMatrix2x2Input {
            k00: [3, 0, 0, 0],
            k01: [2, 0, 0, 0],
            k10: [4, 0, 0, 0],
            k11: [5, 0, 0, 0],
            v0: [2, 0, 0, 0],
            v1: [3, 0, 0, 0],
            denom: [10, 0, 0, 0],
        }),
        HomStatus::Ok
    );
}

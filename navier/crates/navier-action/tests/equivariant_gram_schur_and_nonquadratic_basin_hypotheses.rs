//! Executable exact-arithmetic and numerical companion tests for
//! `proofs/Navier/EquivariantGramSchurAndNonQuadraticBasinHypotheses.lean`:
//! - Direct verification of from-scratch rational Schur reconstruction plus recorded `dim = 1, 3`
//!   symmetric integer SPD fixtures through `navier_arith::hom_poly::check_hom_matrix_factor_dd`
//!   and proof that `dim = 9` exceeds `HOM_MAT_MAX_DIM = 8`;
//! - Prototype slice-based bounded-width symmetric Gram-DD verifier (`dim <= 200`) replaying the
//!   recorded `dim = 1, 3, 9` fixtures with exact minimum diagonal-dominance margins and explicit
//!   signed bit-width accounting;
//! - Exact rational checks for the sharpened `sqrt(2)` traceless-strain equal-ABC `H^1` tail
//!   thresholds through `R = 13` at `K = 5`, unsymmetric `-99` Schur / `-198` Kronecker
//!   refutations, the 3D solenoidal triad `h_n`, and the 2D nonnormal equilibrium ceiling.

use navier_arith::hom_poly::{
    HOM_MAT_MAX_DIM, HOM_MAT_TOTAL, HOM_MAT_ZERO_ROW, HomMatrixFactorRow, HomStatus, I256,
    I256_ZERO, check_hom_matrix_factor_dd, hom_mat_entry_index_checked, hom_mat_row_index_checked,
    i256_from_i64, i256_from_i128,
};
use num_bigint::BigInt;
use num_rational::Ratio;
use num_traits::{Signed, Zero};

fn rat(n: i64, d: i64) -> Ratio<BigInt> {
    Ratio::new(BigInt::from(n), BigInt::from(d))
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SymDdError {
    InvalidDimensions,
    NonPositiveScale,
    NegativeWeight,
    NotSymmetric,
    Overflow { observed_bits: u64, max_bits: u64 },
    NotDiagonallyDominant { row: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SymDdReport {
    min_dd_margin: BigInt,
    max_observed_bits: u64,
}

fn twos_complement_bits(v: &BigInt) -> u64 {
    // Exact minimal two's-complement bit width (so 0 -> 1, 1 -> 2, -1 -> 1, 127 -> 8, -128 -> 8, -129 -> 9).
    if v.is_zero() {
        1
    } else if v.is_negative() {
        (-v - BigInt::from(1)).bits() + 1
    } else {
        v.bits() + 1
    }
}

fn check_width(v: &BigInt, max_bits: u64, max_obs: &mut u64) -> Result<(), SymDdError> {
    let b = twos_complement_bits(v);
    if b > *max_obs {
        *max_obs = b;
    }
    if b > max_bits {
        return Err(SymDdError::Overflow {
            observed_bits: b,
            max_bits,
        });
    }
    Ok(())
}

/// Exact slice-based bounded-width symmetric Gram-DD verifier for
/// `E = scale * M - sum_k weights[k] * v_k * v_k^T` where `factors[i][k]` is entry `(i, k)`.
/// Checks `scale > 0`, `weights[k] >= 0`, `M == M^T`, every intermediate product/partial sum
/// within `max_signed_bits`, and weak diagonal dominance `E[i][i] >= sum_{j != i} |E[i][j]|`.
fn check_sym_matrix_factor_dd(
    matrix: &[Vec<i128>],
    factors: &[Vec<i128>],
    weights: &[i128],
    scale: i128,
    max_signed_bits: u64,
) -> Result<SymDdReport, SymDdError> {
    let dim = matrix.len();
    let rank = weights.len();
    if dim == 0 || dim > 200 || factors.len() != dim {
        return Err(SymDdError::InvalidDimensions);
    }
    for row in matrix {
        if row.len() != dim {
            return Err(SymDdError::InvalidDimensions);
        }
    }
    for row in factors {
        if row.len() != rank {
            return Err(SymDdError::InvalidDimensions);
        }
    }
    if scale <= 0 {
        return Err(SymDdError::NonPositiveScale);
    }
    for &w in weights {
        if w < 0 {
            return Err(SymDdError::NegativeWeight);
        }
    }
    for (i, row_i) in matrix.iter().enumerate() {
        for (j, row_j) in matrix.iter().enumerate().skip(i + 1) {
            if row_i[j] != row_j[i] {
                return Err(SymDdError::NotSymmetric);
            }
        }
    }

    let mut max_obs = 1u64;
    let scale_bi = BigInt::from(scale);
    check_width(&scale_bi, max_signed_bits, &mut max_obs)?;
    let weights_bi: Vec<BigInt> = weights.iter().map(|&w| BigInt::from(w)).collect();
    for w in &weights_bi {
        check_width(w, max_signed_bits, &mut max_obs)?;
    }

    let mut min_margin: Option<BigInt> = None;
    for i in 0..dim {
        let mut diag = BigInt::zero();
        let mut off_sum = BigInt::zero();
        for j in 0..dim {
            let m_ij = BigInt::from(matrix[i][j]);
            check_width(&m_ij, max_signed_bits, &mut max_obs)?;
            let mut acc = &scale_bi * &m_ij;
            check_width(&acc, max_signed_bits, &mut max_obs)?;
            for k in 0..rank {
                let f_ik = BigInt::from(factors[i][k]);
                let f_jk = BigInt::from(factors[j][k]);
                check_width(&f_ik, max_signed_bits, &mut max_obs)?;
                check_width(&f_jk, max_signed_bits, &mut max_obs)?;
                let prod_f = &f_ik * &f_jk;
                check_width(&prod_f, max_signed_bits, &mut max_obs)?;
                let term = &weights_bi[k] * &prod_f;
                check_width(&term, max_signed_bits, &mut max_obs)?;
                acc -= &term;
                check_width(&acc, max_signed_bits, &mut max_obs)?;
            }
            if i == j {
                diag = acc;
            } else {
                off_sum += acc.abs();
                check_width(&off_sum, max_signed_bits, &mut max_obs)?;
            }
        }
        if diag < off_sum {
            return Err(SymDdError::NotDiagonallyDominant { row: i });
        }
        let margin = diag - off_sum;
        min_margin = Some(match min_margin {
            None => margin,
            Some(prev) => prev.min(margin),
        });
    }

    Ok(SymDdReport {
        min_dd_margin: min_margin.unwrap_or_else(BigInt::zero),
        max_observed_bits: max_obs,
    })
}

fn call_existing_hom_mat_dd_deg0(
    matrix: &[Vec<i128>],
    factors: &[Vec<i128>],
    weights: &[i128],
    scale: i128,
) -> HomStatus {
    let dim = matrix.len();
    assert!(dim <= HOM_MAT_MAX_DIM, "dim must fit HOM_MAT_MAX_DIM");
    for (i, row_i) in matrix.iter().enumerate() {
        assert_eq!(row_i.len(), dim);
        for (j, row_j) in matrix.iter().enumerate().skip(i + 1) {
            assert_eq!(row_i[j], row_j[i], "matrix must be symmetric");
        }
    }
    let mut target = [I256_ZERO; HOM_MAT_TOTAL];
    for col in 0..dim {
        for (row, mat_row) in matrix.iter().enumerate().take(col + 1) {
            let idx = hom_mat_entry_index_checked(dim, 0, 0, row, col)
                .expect("validated dim <= HOM_MAT_MAX_DIM");
            target[idx] = i256_from_i128(mat_row[col]);
        }
    }
    let mut rows = Vec::with_capacity(weights.len());
    for (k, &w) in weights.iter().enumerate() {
        let mut row = HOM_MAT_ZERO_ROW;
        row.degree = 0;
        row.weight = i256_from_i128(w);
        for (a, fac_row) in factors.iter().enumerate().take(dim) {
            let idx =
                hom_mat_row_index_checked(dim, 0, 0, a).expect("validated dim <= HOM_MAT_MAX_DIM");
            row.coeffs[idx] = i256_from_i128(fac_row[k]);
        }
        rows.push(row);
    }
    check_hom_matrix_factor_dd(dim, 0, i256_from_i128(scale), &target, &rows)
}

#[test]
fn gram_dd_recorded_fixtures_schur_reconstruction_and_hom_mat_max_dim_boundary() {
    let scale: i128 = 1_152_921_504_606_846_976; // 2^60

    // 0. From-scratch rational Schur complement reconstruction with explicit tail Gram and
    //    nonsymmetric coupling (`B^T != B`):
    //    `Q_low = [[6, 2], [2, 8]]`, `B = [[1, 2], [0, 1]]`, `G_tail = [[2, 1], [1, 3]]`.
    //    Compute `det(G_tail)` and `adj(G_tail)` directly, verify `G_tail * adj = det * I`,
    //    confirm reversing coupling orientation (`B * adj * B^T`) yields a different matrix,
    //    and verify the exact cleared Schur target `det * Q_low - B^T * adj * B = [[27, 5], [5, 30]]`.
    let q_low = [[rat(6, 1), rat(2, 1)], [rat(2, 1), rat(8, 1)]];
    let b_cpl = [[rat(1, 1), rat(2, 1)], [rat(0, 1), rat(1, 1)]];
    let g_tail = [[rat(2, 1), rat(1, 1)], [rat(1, 1), rat(3, 1)]];
    let det_g = &g_tail[0][0] * &g_tail[1][1] - &g_tail[0][1] * &g_tail[1][0];
    assert_eq!(det_g, rat(5, 1));
    let adj_g = [
        [g_tail[1][1].clone(), -&g_tail[0][1]],
        [-&g_tail[1][0], g_tail[0][0].clone()],
    ];
    let g_times_adj = [
        [
            &g_tail[0][0] * &adj_g[0][0] + &g_tail[0][1] * &adj_g[1][0],
            &g_tail[0][0] * &adj_g[0][1] + &g_tail[0][1] * &adj_g[1][1],
        ],
        [
            &g_tail[1][0] * &adj_g[0][0] + &g_tail[1][1] * &adj_g[1][0],
            &g_tail[1][0] * &adj_g[0][1] + &g_tail[1][1] * &adj_g[1][1],
        ],
    ];
    assert_eq!(
        g_times_adj,
        [[det_g.clone(), rat(0, 1)], [rat(0, 1), det_g.clone()]]
    );
    let mut schur_cleared = vec![vec![0i128; 2]; 2];
    let mut wrong_orient_quad = [[rat(0, 1), rat(0, 1)], [rat(0, 1), rat(0, 1)]];
    let mut right_orient_quad = [[rat(0, 1), rat(0, 1)], [rat(0, 1), rat(0, 1)]];
    for i in 0..2 {
        for j in 0..2 {
            let mut quad = rat(0, 1);
            let mut wrong = rat(0, 1);
            for a in 0..2 {
                for b in 0..2 {
                    quad += &b_cpl[a][i] * &adj_g[a][b] * &b_cpl[b][j];
                    wrong += &b_cpl[i][a] * &adj_g[a][b] * &b_cpl[j][b];
                }
            }
            right_orient_quad[i][j] = quad.clone();
            wrong_orient_quad[i][j] = wrong;
            let cleared = &det_g * &q_low[i][j] - quad;
            assert_eq!(cleared.denom(), &BigInt::from(1));
            schur_cleared[i][j] = cleared.numer().try_into().expect("fits i128");
        }
    }
    assert_ne!(right_orient_quad, wrong_orient_quad);
    assert_eq!(schur_cleared, vec![vec![27, 5], vec![5, 30]]);
    // Factor witness: `1 * [[27, 5], [5, 30]] - [2, 2]^T [2, 2] = [[23, 1], [1, 26]]` (strictly DD).
    assert_eq!(
        call_existing_hom_mat_dd_deg0(&schur_cleared, &[vec![2], vec![2]], &[1], 1),
        HomStatus::Ok
    );
    let schur_rep = check_sym_matrix_factor_dd(&schur_cleared, &[vec![2], vec![2]], &[1], 1, 64)
        .expect("reconstructed Schur target passes factor-DD");
    assert_eq!(schur_rep.min_dd_margin, BigInt::from(22));

    // Recorded `dim = 1, 3, 9` symmetric integer SPD fixtures exercising the `HOM_MAT_MAX_DIM = 8`
    // stack-kernel cap and exact 71/80/87-bit margin bounds (these recorded fixtures test the
    // verifiers directly and do not recompute equal-ABC Fourier operator blocks from scratch).
    // 1. dim = 1 fixture: accepted by both existing stack kernel and dynamic slice checker.
    let a1_mat = vec![vec![761i128]];
    let a1_fac = vec![vec![270_999_709i128]];
    let a1_w = vec![8960i128];
    assert_eq!(
        call_existing_hom_mat_dd_deg0(&a1_mat, &a1_fac, &a1_w, scale),
        HomStatus::Ok
    );
    let a1_rep = check_sym_matrix_factor_dd(&a1_mat, &a1_fac, &a1_w, scale, 256).unwrap();
    assert_eq!(
        a1_rep.min_dd_margin,
        BigInt::from(219_343_318_194_171_806_976i128)
    );
    assert_eq!(a1_rep.max_observed_bits, 71);

    // 2. dim = 3 fixture: accepted by both existing stack kernel and dynamic slice checker.
    let a2_mat = vec![
        vec![57_075, 60_880, 91_320],
        vec![60_880, 426_584, 18_144],
        vec![91_320, 18_144, 217_324],
    ];
    let a2_fac = vec![
        vec![305_928_578, 0, 0],
        vec![341_416_938, 781_650_480, 0],
        vec![512_125_407, -183_866_589, 269_156_569],
    ];
    let a2_w = vec![672_000; 3];
    assert_eq!(
        call_existing_hom_mat_dd_deg0(&a2_mat, &a2_fac, &a2_w, scale),
        HomStatus::Ok
    );
    let a2_rep = check_sym_matrix_factor_dd(&a2_mat, &a2_fac, &a2_w, scale, 256).unwrap();
    assert_eq!(
        a2_rep.min_dd_margin,
        BigInt::from(2_908_971_976_159_788_753_408i128)
    );
    assert_eq!(a2_rep.max_observed_bits, 80);

    // 3. dim = 9 fixture: exceeds `HOM_MAT_MAX_DIM = 8`, so existing stack kernel rejects it
    //    with `HomStatus::InvalidScale`, while the dynamic slice checker accepts it within 87 bits.
    assert_eq!(HOM_MAT_MAX_DIM, 8);
    let t1_mat: Vec<Vec<i128>> = vec![
        vec![684_900, 0, 0, 0, 0, 182_640, 0, 0, 0],
        vec![
            0, 41_575_680, 1_247_232, 397_824, -247_296, 206_976, 344_064, 0, 0,
        ],
        vec![
            0, 1_247_232, 41_575_680, -688_128, 413_952, -123_648, -198_912, 0, 0,
        ],
        vec![
            0, 397_824, -688_128, 5_119_008, 217_728, 0, 0, 182_640, 547_920,
        ],
        vec![
            0, -247_296, 413_952, 217_728, 2_607_888, 0, 0, 182_640, -365_280,
        ],
        vec![
            182_640, 206_976, -123_648, 0, 0, 1_303_944, -108_864, 365_280, 456_600,
        ],
        vec![
            0, 344_064, -198_912, 0, 0, -108_864, 2_559_504, 91_320, 456_600,
        ],
        vec![
            0, 0, 0, 182_640, 182_640, 365_280, 91_320, 2_784_550, 1_460_525,
        ],
        vec![
            0, 0, 0, 547_920, -365_280, 456_600, 456_600, 1_460_525, 3_057_550,
        ],
    ];
    let t1_fac: Vec<Vec<i128>> = vec![
        vec![476_128_199, 0, 0, 0, 0, 0, 0, 0, 0],
        vec![0, 4_214_894_578, 0, 0, 0, 0, 0, 0, 0],
        vec![0, 126_920_275, 4_212_983_213, 0, 0, 0, 0, 0, 0],
        vec![0, 40_483_191, -71_276_345, 1_456_650_598, 0, 0, 0, 0, 0],
        vec![
            0,
            -25_165_227,
            42_901_640,
            66_909_170,
            1_022_029_521,
            0,
            0,
            0,
            0,
        ],
        vec![
            164_529_005,
            21_062_201,
            -13_222_842,
            -1_232_376,
            1_154_344,
            681_559_792,
            0,
            0,
            0,
        ],
        vec![
            0,
            35_012_490,
            -21_305_565,
            -2_015_583,
            1_888_401,
            -70_011_678,
            1_012_004_627,
            0,
            0,
        ],
        vec![
            0,
            0,
            0,
            53_778_785,
            73_127_638,
            229_848_739,
            54_575_686,
            1_031_125_167,
            0,
        ],
        vec![
            0,
            0,
            0,
            161_336_354,
            -163_858_945,
            287_913_439,
            214_064_405,
            535_227_822,
            881_076_470,
        ],
    ];
    let t1_w = vec![2_688_000; 9];
    assert_eq!(
        check_hom_matrix_factor_dd(
            9,
            0,
            i256_from_i128(scale),
            &[I256_ZERO; HOM_MAT_TOTAL],
            &[HomMatrixFactorRow {
                weight: i256_from_i64(1),
                ..HOM_MAT_ZERO_ROW
            }]
        ),
        HomStatus::InvalidScale
    );
    let t1_rep = check_sym_matrix_factor_dd(&t1_mat, &t1_fac, &t1_w, scale, 256).unwrap();
    assert_eq!(
        t1_rep.min_dd_margin,
        BigInt::from(180_271_524_596_242_385_384_448i128)
    );
    assert_eq!(t1_rep.max_observed_bits, 87);

    // 4. Negative and boundary checks: two's-complement bit-width boundary values, unsymmetric
    //    target, non-positive scale (0 and -1), negative weight, invalid dimensions (dim=0,
    //    dim=201, mismatched/ragged factors), rank=0, exact weak DD boundary (margin=0),
    //    width overflow on factor products and off-diagonal sums, and row-0/row-1 DD failure.
    assert_eq!(twos_complement_bits(&BigInt::from(0)), 1);
    assert_eq!(twos_complement_bits(&BigInt::from(1)), 2);
    assert_eq!(twos_complement_bits(&BigInt::from(-1)), 1);
    assert_eq!(twos_complement_bits(&BigInt::from(127)), 8);
    assert_eq!(twos_complement_bits(&BigInt::from(-128)), 8);
    assert_eq!(twos_complement_bits(&BigInt::from(-129)), 9);

    let mut a2_unsym = a2_mat.clone();
    a2_unsym[0][1] += 1;
    assert_eq!(
        check_sym_matrix_factor_dd(&a2_unsym, &a2_fac, &a2_w, scale, 256),
        Err(SymDdError::NotSymmetric)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&a2_mat, &a2_fac, &a2_w, 0, 256),
        Err(SymDdError::NonPositiveScale)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&a2_mat, &a2_fac, &a2_w, -1, 256),
        Err(SymDdError::NonPositiveScale)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&a2_mat, &a2_fac, &[-1, 1, 1], scale, 256),
        Err(SymDdError::NegativeWeight)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&[], &[], &[], 1, 256),
        Err(SymDdError::InvalidDimensions)
    );
    let too_big = vec![vec![0i128; 201]; 201];
    assert_eq!(
        check_sym_matrix_factor_dd(&too_big, &vec![vec![]; 201], &[], 1, 256),
        Err(SymDdError::InvalidDimensions)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&[vec![1, 0], vec![0, 1]], &[vec![1]], &[1], 1, 256),
        Err(SymDdError::InvalidDimensions)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&[vec![1, 0], vec![0]], &[vec![1], vec![1]], &[1], 1, 256),
        Err(SymDdError::InvalidDimensions)
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&[vec![1, 0], vec![0, 1]], &[vec![1], vec![]], &[1], 1, 256),
        Err(SymDdError::InvalidDimensions)
    );
    // Empty factor list (`rank == 0`) checks direct weak diagonal dominance, including exact tie margin == 0:
    let exact_tie =
        check_sym_matrix_factor_dd(&[vec![2, -2], vec![-2, 2]], &[vec![], vec![]], &[], 1, 256)
            .unwrap();
    assert_eq!(exact_tie.min_dd_margin, BigInt::zero());
    // Overflow on scaled target entry (`684900 * 2^60` requires 81 signed bits > 80):
    assert_eq!(
        check_sym_matrix_factor_dd(&t1_mat, &t1_fac, &t1_w, scale, 80),
        Err(SymDdError::Overflow {
            observed_bits: 81,
            max_bits: 80
        })
    );
    // Isolated factor-product overflow: inputs (`scale = 1`, `target = [[1]]`, `factor = [[3]]`,
    // `weight = [0]`) all fit in 4 signed bits `[-8, 7]`, while `3 * 3 = 9` requires 5 signed bits:
    assert_eq!(
        check_sym_matrix_factor_dd(&[vec![1]], &[vec![3]], &[0], 1, 4),
        Err(SymDdError::Overflow {
            observed_bits: 5,
            max_bits: 4
        })
    );
    // Overflow on `off_sum` accumulation (each entry fits 4 bits, sum `7 + 7 = 14` needs 5 signed bits > 4):
    assert_eq!(
        check_sym_matrix_factor_dd(
            &[vec![7, 7, 7], vec![7, 7, 0], vec![7, 0, 7]],
            &[vec![], vec![], vec![]],
            &[],
            1,
            4
        ),
        Err(SymDdError::Overflow {
            observed_bits: 5,
            max_bits: 4
        })
    );
    let mut a2_bad_dd = a2_mat.clone();
    a2_bad_dd[0][1] += 200_000;
    a2_bad_dd[1][0] += 200_000;
    assert_eq!(
        check_sym_matrix_factor_dd(&a2_bad_dd, &a2_fac, &a2_w, scale, 256),
        Err(SymDdError::NotDiagonallyDominant { row: 0 })
    );
    assert_eq!(
        check_sym_matrix_factor_dd(&[vec![5, 4], vec![4, 3]], &[vec![], vec![]], &[], 1, 256),
        Err(SymDdError::NotDiagonallyDominant { row: 1 })
    );

    // 5. Conservative signed row-sum budget: `max(b_s + b_M, b_w + 2*b_v + ceil_log2(r)) + 2 + ceil_log2(d)`.
    let ceil_log2 = |n: u64| -> u64 {
        assert!(n >= 1);
        64 - (n - 1).leading_zeros() as u64
    };
    let (d, r, b_m, b_s, b_w, b_v) = (200u64, 200u64, 180u64, 20u64, 24u64, 60u64);
    let term_bits = (b_s + b_m).max(b_w + 2 * b_v + ceil_log2(r));
    let signed_row_budget = term_bits + 2 + ceil_log2(d);
    assert_eq!(signed_row_budget, 210);
    assert!(signed_row_budget < 256);
    // Verify canonical I256 zero rejection consistency with existing kernel:
    let neg_zero = I256 {
        negative: true,
        limbs: [0; 4],
    };
    assert_eq!(
        check_hom_matrix_factor_dd(1, 0, neg_zero, &[I256_ZERO; HOM_MAT_TOTAL], &[]),
        HomStatus::InvalidWord
    );
}

#[test]
fn sharpened_abc_h1_tail_unsymmetric_refutations_3d_triad_and_nonnormal_ceiling() {
    // 1. Exact rational equal-ABC H^1 tail reserves comparing old `2*sqrt(2) < 99/35` vs
    //    sharpened traceless-strain `sqrt(2) < 99/70`:
    let r_old = |r: i64, j: i64, isqrt_j: i64| -> Ratio<i64> {
        let two_sq2 = Ratio::new(99, 35);
        Ratio::from_integer(1)
            - Ratio::from_integer(r) * (two_sq2 + Ratio::new(1, isqrt_j)) / Ratio::from_integer(j)
    };
    let r_sharp = |r: i64, j: i64, isqrt_j: i64| -> Ratio<i64> {
        let sq2 = Ratio::new(99, 70);
        Ratio::from_integer(1)
            - Ratio::from_integer(r) * (sq2 + Ratio::new(1, isqrt_j)) / Ratio::from_integer(j)
    };

    // R = 1, K = 2 (j = 5, floor(sqrt(5)) = 2), delta = 1/16 and delta = 1/6:
    assert_eq!(r_old(1, 5, 2) - Ratio::new(1, 16), Ratio::new(761, 2800));
    assert_eq!(r_sharp(1, 5, 2) - Ratio::new(1, 16), Ratio::new(1553, 2800));
    assert_eq!(r_sharp(1, 5, 2) - Ratio::new(1, 6), Ratio::new(473, 1050));

    // R = 12 and R = 13 at spherical K = 5 (j = 26, floor(sqrt(26)) = 5):
    // Old 2*sqrt(2) fails at K = 5 (negative!), whereas sharpened sqrt(2) is strictly positive!
    assert!(r_old(12, 26, 5) < Ratio::zero());
    assert_eq!(r_sharp(12, 26, 5), Ratio::new(116, 455));
    assert_eq!(r_sharp(13, 26, 5), Ratio::new(27, 140));
    assert!(r_sharp(13, 26, 5) > Ratio::zero());

    // 2. Unsymmetric SPD `G = [[1, 10], [-10, 1]]` refutes unpatched Schur (-99) and Kronecker (-198):
    let g = [[1i64, 10], [-10, 1]];
    let adj = [[1i64, -10], [10, 1]];
    for (i, g_row) in g.iter().enumerate() {
        for j in [0usize, 1] {
            let prod = g_row[0] * adj[0][j] + g_row[1] * adj[1][j];
            assert_eq!(prod, if i == j { 101 } else { 0 });
        }
    }
    let schur_scalar = 101 - 10 * adj[0][0] * 10;
    assert_eq!(schur_scalar, 1);
    let y_vec = [-10i64, 0];
    let mut y_g_y = 0i64;
    for (i, &yi) in y_vec.iter().enumerate() {
        for (j, &yj) in y_vec.iter().enumerate() {
            y_g_y += yi * g[i][j] * yj;
        }
    }
    let coupled_val = 1 + 2 * (10 * y_vec[0]) + y_g_y;
    assert_eq!(coupled_val, -99);
    let mut kron_val = 0i64;
    for i1 in 0..2 {
        for j1 in 0..2 {
            for i2 in 0..2 {
                for j2 in 0..2 {
                    if i1 != i2 && j1 != j2 {
                        kron_val += g[i1][j1] * g[i2][j2];
                    }
                }
            }
        }
    }
    assert_eq!(kron_val, -198);

    // 3. Numerical trapezoidal cross-check of the 3D solenoidal triad `h_n` at `n = 2` on `[0, 2pi]^3`:
    let n = 2.0_f64;
    let m_grid = 16usize;
    let mut lap_sq_sum = 0.0_f64;
    let mut triad_sum = 0.0_f64;
    for ix in 0..m_grid {
        let x = 2.0 * std::f64::consts::PI * (ix as f64) / (m_grid as f64);
        for iy in 0..m_grid {
            let y = 2.0 * std::f64::consts::PI * (iy as f64) / (m_grid as f64);
            for iz in 0..m_grid {
                let z = 2.0 * std::f64::consts::PI * (iz as f64) / (m_grid as f64);
                let h1 = (n * z).cos();
                let h2 = (n * x).cos();
                let h3 = (n * y).cos() + (n * (x + y)).sin();
                let ah1 = n * n * (n * z).cos();
                let ah2 = n * n * (n * x).cos();
                let ah3 = n * n * (n * y).cos() + 2.0 * n * n * (n * (x + y)).sin();
                lap_sq_sum += ah1 * ah1 + ah2 * ah2 + ah3 * ah3;
                let adv1 = h3 * (-n * (n * z).sin());
                let adv2 = h1 * (-n * (n * x).sin());
                let adv3 = h1 * (n * (n * (x + y)).cos())
                    + h2 * (-n * (n * y).sin() + n * (n * (x + y)).cos());
                triad_sum += ah1 * adv1 + ah2 * adv2 + ah3 * adv3;
            }
        }
    }
    let scale_vol = (m_grid * m_grid * m_grid) as f64;
    let lap_sq_avg = lap_sq_sum / scale_vol;
    let triad_avg = triad_sum / scale_vol;
    assert!((lap_sq_avg - 3.5 * n.powi(4)).abs() < 1e-11);
    assert!((triad_avg - (-0.25 * n.powi(3))).abs() < 1e-11);

    // 4. 2D lossless nonnormal ODE equilibrium `(1/m, 1/m^2)` exact residual = 0:
    for m in [2i64, 5, 17] {
        let x = Ratio::new(1, m);
        let y = Ratio::new(1, m * m);
        let k = Ratio::from_integer(m) + Ratio::new(1, m);
        assert_eq!(-x + k * y - x * y, Ratio::zero());
        assert_eq!(-y + x * x, Ratio::zero());
    }
}

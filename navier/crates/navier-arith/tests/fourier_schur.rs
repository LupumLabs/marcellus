//! Signed Fourier Schur and direct factor certificates.

use std::num::NonZeroU64;

use navier_arith::hom_poly::{
    HomStatus,
    schur::{
        DiskCaps, MixedResidualSquares, check_direct_gram, check_direct_gram_panel, check_gram,
    },
};
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use proptest::prelude::*;

fn positive(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).unwrap()
}

fn rational(n: i64, d: i64) -> BigRational {
    BigRational::new(n.into(), d.into())
}

#[test]
fn the_first_omitted_site_carries_the_entire_mixed_error() {
    // Unit w input at site one, with the sign for HX = C. Both ends are zero extended.
    let x = [
        (BigRational::ZERO, BigRational::ZERO),
        (rational(40_656_074, 210_278_205), rational(90_596, 403_605)),
        (rational(-1_926_568, 23_364_245), rational(-1_568, 44_845)),
        (rational(444_768, 23_364_245), rational(1_664, 403_605)),
        (BigRational::ZERO, BigRational::ZERO),
        (BigRational::ZERO, BigRational::ZERO),
    ];
    let mass = |l: i64| 5 + l * l;
    let mut primal = BigRational::ZERO;
    for (i, sites) in x.windows(3).enumerate() {
        let l = i as i64 + 2;
        let m = mass(l);
        let ((fm, gm), (f, g), (fp, gp)) = (&sites[0], &sites[1], &sites[2]);
        let mut rf = f + rational(4, m) * (fm - fp) + rational(2, m) * (gm + gp);
        let mut rg = g + rational(4, m * m)
            * (rational(mass(l - 1) - 1, 1) * gm - rational(mass(l + 1) - 1, 1) * gp);
        if l == 2 {
            rf -= rational(2, 9);
            rg -= rational(20, 81);
        }
        if l < 5 {
            assert_eq!((&rf, &rg), (&BigRational::ZERO, &BigRational::ZERO));
        } else {
            assert_eq!(rf, rational(8_872_768, 3_154_173_075));
            assert_eq!(rg, rational(6_656, 18_162_225));
        }
        primal += rational(5 * m, 1) * rf.pow(2) + rational(5 * m * m, 1) * rg.pow(2);
    }
    let row_f = rational(-4, mass(1));
    let row_g = rational(2, mass(1));
    let center = &row_f * &x[1].0 + &row_g * &x[1].1;
    assert_eq!(center, rational(-11_370_544, 210_278_205));
    let dual =
        row_f.pow(2) / rational(5 * mass(2), 1) + row_g.pow(2) / rational(5 * mass(2).pow(2), 1);
    assert_eq!(dual, rational(37, 3_645));

    // Outward caps on the same squared grid. Use the weaker floor 1/2.
    const GRID: u64 = 1_000_000_000;
    let up = |v: BigRational| u64::try_from((v * BigInt::from(GRID)).ceil().to_integer()).unwrap();
    let caps = MixedResidualSquares {
        primal: up(primal),
        dual: up(dual),
    };
    let check = |gain| caps.check_radius(positive(6), gain, positive(GRID / 4), GRID / 10_000);
    assert_eq!(check(1), HomStatus::Ok);
    assert_eq!(check(3), HomStatus::BracketFailed);
    // Even the loose radius excludes zero after dividing the center by sqrt(6).
    assert!(center < BigRational::ZERO && center.pow(2) > rational(6 * 4, 10_000));
}

#[test]
fn direct_gram_rescues_the_same_fourteen_bit_trial() {
    // main_direct, main_reuse, b14_direct, b14_reuse. Multiply each
    // 48-bit cap by 25 so both 49/100 and 33/200 are exactly representable.
    const GRID: u64 = 25 << 48;
    let check = |caps: DiskCaps| caps.check_defect(positive(GRID / 100 * 49), GRID / 200 * 33);
    let main = DiskCaps {
        finite: 25 * 93_374_743,
        row: 25 * 324_043_256_577_475,
        residual: 25 * 26_963_717_558_196,
        port_residual: 25 * 49_060_707,
    };
    let coarse = DiskCaps {
        finite: 25 * 5_924_581_299_681,
        row: 25 * 324_055_981_621_413,
        residual: 25 * 27_873_630_461_617,
        port_residual: 25 * 2_393_168_047_439,
    };
    assert_eq!(check(main), HomStatus::Ok);
    assert_eq!(
        check(DiskCaps {
            residual: 25 * 36_852_692_183_547,
            ..main
        }),
        HomStatus::Ok
    );
    assert_eq!(check(coarse), HomStatus::Ok);
    assert_eq!(
        check(DiskCaps {
            residual: 25 * 37_550_267_150_946,
            ..coarse
        }),
        HomStatus::BracketFailed
    );
}

#[test]
fn center_is_charged_and_only_the_disk_is_strict() {
    let disk = DiskCaps {
        finite: 1,
        row: 1,
        residual: 1,
        port_residual: 1,
    };
    assert_eq!(disk.check_defect(positive(1), 2), HomStatus::BracketFailed);
    assert_eq!(disk.check_defect(positive(1), 0), HomStatus::BracketFailed);
    assert_eq!(
        DiskCaps {
            port_residual: 0,
            ..disk
        }
        .check_defect(positive(1), 2),
        HomStatus::Ok
    );
    let mixed = MixedResidualSquares {
        primal: u64::MAX,
        dual: u64::MAX,
    };
    assert_eq!(
        mixed.check_radius(
            positive(u64::MAX),
            u32::MAX,
            positive(u64::MAX),
            u64::from(u32::MAX).pow(2)
        ),
        HomStatus::Ok
    );
}

#[test]
fn zero_gain_only_certifies_the_amplified_error() {
    let mixed = MixedResidualSquares {
        primal: u64::MAX,
        dual: u64::MAX,
    };
    let zero_tolerance = |gain| mixed.check_radius(positive(6), gain, positive(1), 0);
    assert_eq!(zero_tolerance(0), HomStatus::Ok);
    assert_eq!(zero_tolerance(1), HomStatus::BracketFailed);
}

#[test]
fn signed_cross_terms_cancel_only_within_a_dot() {
    // The two columns have length 3 and dot product 4 - 2 - 2 = 0.
    let columns = [2, 2, 1, 2, -1, -2];
    assert_eq!(check_gram(&columns, 3, 2, 3), HomStatus::Ok);
    assert_eq!(check_gram(&columns, 3, 2, 2), HomStatus::BracketFailed);
    assert_eq!(
        check_gram(&columns.map(i64::abs), 3, 2, 3),
        HomStatus::BracketFailed
    );
    // Signed row sums would vanish, hiding two large opposite columns.
    assert_eq!(check_gram(&[3, -3], 1, 2, 3), HomStatus::BracketFailed);
    assert_eq!(check_gram(&[0, 0, 0, 1], 2, 2, 0), HomStatus::BracketFailed);
    assert_eq!(check_gram(&[0], 1, 1, 0), HomStatus::Ok);
}

#[test]
fn dropping_the_outgoing_coordinate_can_certify_a_false_cap() {
    let stored = [0, 0, 0];
    assert_eq!(check_gram(&stored, 3, 1, 0), HomStatus::Ok);
    assert_eq!(check_gram(&[0, 0, 0, 1], 4, 1, 0), HomStatus::BracketFailed);
}

#[test]
fn a_matrix_size_that_wraps_to_zero_on_16_bit_targets_is_invalid() {
    assert_eq!(check_gram(&[], 4096, 16, 0), HomStatus::InvalidScale);
    assert_eq!(
        check_gram(&[], usize::MAX / 2 + 1, 2, 0),
        HomStatus::InvalidScale
    );
}

#[test]
fn malformed_shapes_and_out_of_profile_entries_are_distinct() {
    for (rows, cols) in [
        (0, 1),
        (1, 0),
        (1, 1),
        (2, 2),
        (usize::MAX, 2),
        (2, usize::MAX),
    ] {
        assert_eq!(check_gram(&[0, 1], rows, cols, 1), HomStatus::InvalidScale);
    }
    assert_eq!(check_gram(&[0; 4097], 4097, 1, 0), HomStatus::InvalidScale);
    assert_eq!(check_gram(&[0; 513], 1, 513, 0), HomStatus::InvalidScale);
    for x in [i64::MIN, -(1 << 52) - 1, (1 << 52) + 1, i64::MAX] {
        assert_eq!(check_gram(&[1, x], 1, 2, 0), HomStatus::WidthLimit);
    }
}

#[test]
fn extremal_signed_dots_and_carries_are_exact() {
    let full = [-(1 << 52); 4096];
    assert_eq!(check_gram(&full, 4096, 1, 1 << 58), HomStatus::Ok);
    assert_eq!(
        check_gram(&full, 4096, 1, (1 << 58) - 1),
        HomStatus::BracketFailed
    );
    assert_eq!(check_gram(&[1 << 52; 512], 1, 512, u64::MAX), HomStatus::Ok);

    let max = u64::MAX;
    let disk = DiskCaps {
        finite: 0,
        row: max,
        residual: max,
        port_residual: max,
    };
    assert_eq!(
        disk.check_defect(positive(max), max),
        HomStatus::BracketFailed
    );
    assert_eq!(
        DiskCaps {
            port_residual: max - 1,
            ..disk
        }
        .check_defect(positive(max), max),
        HomStatus::Ok
    );
    let mixed = MixedResidualSquares {
        primal: max,
        dual: max,
    };
    let equal = u64::from(u32::MAX).pow(2);
    assert_eq!(
        mixed.check_radius(positive(max), u32::MAX, positive(max), equal - 1),
        HomStatus::BracketFailed
    );
}

fn gram_cases() -> impl Strategy<Value = (usize, usize, Vec<i64>)> {
    (1usize..9, 1usize..7).prop_flat_map(|(rows, cols)| {
        let entry = prop_oneof![
            Just(0),
            Just(1 << 52),
            Just(-(1 << 52)),
            -(1i64 << 52)..=(1i64 << 52)
        ];
        (
            Just(rows),
            Just(cols),
            prop::collection::vec(entry, rows * cols),
        )
    })
}

proptest! {
    #[test]
    fn every_gram_threshold_matches_unbounded_dots((rows, cols, entries) in gram_cases()) {
        let columns = entries.chunks_exact(rows);
        let max_row = columns.clone().map(|left| {
            columns.clone().map(|right| {
                let dot: BigInt = left.iter().zip(right).map(|(&x, &y)| BigInt::from(x) * y).sum();
                dot.into_parts().1
            }).sum::<BigUint>()
        }).max().unwrap();
        let floor = u64::try_from(max_row.sqrt()).unwrap();
        let cap = floor + u64::from(BigUint::from(floor).pow(2) < max_row);
        prop_assert_eq!(check_gram(&entries, rows, cols, cap), HomStatus::Ok);
        if cap > 0 {
            prop_assert_eq!(check_gram(&entries, rows, cols, cap - 1), HomStatus::BracketFailed);
        }
    }

    #[test]
    fn widened_caps_agree_with_unbounded_products(
        finite in any::<u64>(), row in any::<u64>(), residual in any::<u64>(),
        port in any::<u64>(), floor in 1..=u64::MAX, target in any::<u64>(),
        gain in any::<u32>(), mass in 1..=u64::MAX,
    ) {
        let disk = DiskCaps { finite, row, residual, port_residual: port };
        let lhs = BigUint::from(row) * (BigUint::from(residual) + port);
        let rhs = BigUint::from(floor) * target.saturating_sub(finite) * 2u32;
        prop_assert_eq!(disk.check_defect(positive(floor), target) == HomStatus::Ok, lhs < rhs);

        let mixed = MixedResidualSquares { primal: residual, dual: row };
        let lhs = BigUint::from(gain).pow(2) * row * residual;
        let rhs = BigUint::from(mass) * floor * target;
        prop_assert_eq!(mixed.check_radius(positive(mass), gain, positive(floor), target) == HomStatus::Ok, lhs <= rhs);
    }
}

#[test]
fn direct_factor_must_explain_the_signed_corrected_matrix() {
    // Dense and nontriangular. The rows have dot product -1 in real units.
    let unit = 1i64 << 48;
    let reserve = 1i64 << 24;
    let f = 1i64 << 40;
    let matrix = [2 * unit + reserve, -unit, -unit, 5 * unit + reserve];
    let factor = [f, f, -2 * f, f];
    let transpose = [f, -2 * f, f, f];
    assert_eq!(check_direct_gram(&matrix, &factor, 2), HomStatus::Ok);
    assert_eq!(
        check_direct_gram(&matrix, &transpose, 2),
        HomStatus::BracketFailed
    );
    assert_eq!(
        check_direct_gram(&matrix, &[f, f, 2 * f, f], 2),
        HomStatus::BracketFailed
    );
    // Even a perfect fit for a cropped core can miss the boundary charge.
    let mut corrected = matrix;
    corrected[3] -= reserve;
    assert_eq!(
        check_direct_gram(&corrected, &factor, 2),
        HomStatus::BracketFailed
    );
}

#[test]
fn direct_gram_charges_every_entry_rounding_and_accepts_equality() {
    let reserve = 1i64 << 24;
    let mut matrix = [reserve, 0, 0, 1];
    // The last diagonal leaves exactly two half units.
    assert_eq!(check_direct_gram(&matrix, &[0; 4], 2), HomStatus::Ok);
    matrix[3] = 0;
    assert_eq!(
        check_direct_gram(&matrix, &[0; 4], 2),
        HomStatus::BracketFailed
    );
    for n in [0, 2, 513, usize::MAX] {
        assert_eq!(
            check_direct_gram(&[reserve], &[0], n),
            HomStatus::InvalidScale
        );
    }
    assert_eq!(
        check_direct_gram(&[reserve], &[], 1),
        HomStatus::InvalidScale
    );
    assert_eq!(check_direct_gram(&[], &[0], 1), HomStatus::InvalidScale);
    for limit in [i64::MIN, (1 << 52) + 1, i64::MAX] {
        assert_eq!(
            check_direct_gram(&[reserve], &[limit], 1),
            HomStatus::WidthLimit
        );
    }
    let wide = vec![1 << 52; 512 * 512];
    assert_eq!(
        check_direct_gram(&vec![i64::MIN; wide.len()], &wide, 512),
        HomStatus::BracketFailed
    );
}

#[test]
fn a_stencil_only_check_would_accept_indefinite_fill() {
    // path. The factor agrees on the stencil, but (0,2) has Gram value 1.
    // The quadratic form at (2,2,1) is -1 + 9 * 2^-24.
    let unit = 1i64 << 48;
    let reserve = 1i64 << 24;
    let matrix = [
        unit + reserve,
        -unit,
        0,
        -unit,
        2 * unit + reserve,
        -2 * unit,
        0,
        -2 * unit,
        3 * unit + reserve,
    ];
    let f = 1i64 << 40;
    let factor = [f, 0, 0, -f, f, 0, f, -f, f];
    assert_eq!(
        check_direct_gram(&matrix, &factor, 3),
        HomStatus::BracketFailed
    );
    let mut filled = matrix;
    filled[2] = unit;
    filled[6] = unit;
    assert_eq!(check_direct_gram(&filled, &factor, 3), HomStatus::Ok);
}

#[test]
fn star_defects_accumulate_at_both_ends() {
    let reserve = 1i64 << 24;
    for center in [0, 5] {
        let mut matrix = [0; 36];
        for i in 0..6 {
            matrix[i * 6 + i] = reserve;
            if i != center {
                matrix[center * 6 + i] = -reserve / 2;
                matrix[i * 6 + center] = -reserve / 2;
            }
        }
        // Every leaf fits. Only the center violates its row allowance.
        assert_eq!(
            check_direct_gram(&matrix, &[0; 36], 6),
            HomStatus::BracketFailed
        );
    }
}

#[test]
fn disjoint_factor_rows_still_charge_each_matrix_direction() {
    let reserve = 1i64 << 24;
    for position in [1, 2] {
        let mut matrix = [reserve, 0, 0, reserve];
        matrix[position] = reserve - 1;
        assert_eq!(check_direct_gram(&matrix, &[0; 4], 2), HomStatus::Ok);
        matrix[position] += 1;
        assert_eq!(
            check_direct_gram(&matrix, &[0; 4], 2),
            HomStatus::BracketFailed
        );
    }
}

#[test]
fn off_band_entries_are_verified_in_both_triangles() {
    // Offset 185 exceeds the cube-five band. One word still fits. At 2^16
    // the cross term alone exhausts the reserve, but the square still fits.
    let n = 186;
    let mut factor = vec![0; n * n];
    let mut matrix = vec![0; n * n];
    for i in 0..n {
        factor[i * n + i] = 1 << 40;
        matrix[i * n + i] = (1 << 48) + (1 << 24);
    }
    for pos in [n - 1, (n - 1) * n] {
        factor[pos] = 1;
        assert_eq!(check_direct_gram(&matrix, &factor, n), HomStatus::Ok);
        factor[pos] = -(1 << 16);
        assert_eq!(
            check_direct_gram(&matrix, &factor, n),
            HomStatus::BracketFailed
        );
        factor[pos] = 0;
    }
}

#[test]
fn gram_panel_rejects_partial_rows_and_wrapped_ranges() {
    let reserve = 1 << 24;
    for (n, first, count) in [
        (0, 0, 1),
        (1, 0, 0),
        (1, 1, 1),
        (1, usize::MAX, 1),
        (1, 0, usize::MAX),
        (usize::MAX, 0, 1),
    ] {
        assert_eq!(
            check_direct_gram_panel(&[reserve], &[0], n, first, count),
            HomStatus::InvalidScale
        );
    }
    for words in [1, 3, 4] {
        assert_eq!(
            check_direct_gram_panel(&vec![reserve; words], &[0; 4], 2, 0, 1),
            HomStatus::InvalidScale
        );
    }
    assert_eq!(
        check_direct_gram_panel(&[0, reserve], &[0; 3], 2, 1, 1),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_direct_gram_panel(&[0, reserve], &[i64::MIN, 0, 0, 0], 2, 1, 1),
        HomStatus::WidthLimit
    );
    let n = 2049;
    let mut first_row = vec![0; n];
    first_row[0] = reserve;
    assert_eq!(
        check_direct_gram_panel(&first_row, &vec![0; n * n], n, 0, 1),
        HomStatus::InvalidScale
    );

    let n = 513;
    let square = vec![0; n * n];
    assert_eq!(
        check_direct_gram(&square, &square, n),
        HomStatus::InvalidScale
    );
    assert_eq!(
        check_direct_gram_panel(&square, &square, n, 0, n),
        HomStatus::InvalidScale
    );
}

#[test]
fn gram_panel_charges_both_ends_of_a_remote_product() {
    // The first and last rows share a factor column. Each diagonal alone
    // passes even with both cross terms missing from the matrix.
    let n = 1232;
    let mut factor = vec![0; n * n];
    factor[0] = 1 << 40;
    factor[(n - 1) * n] = -(1 << 40);
    let mut matrix = vec![0; n * n];
    for i in 0..n {
        matrix[i * n + i] = 1 << 24;
    }
    matrix[0] += 1 << 48;
    matrix[n * n - 1] += 1 << 48;
    let check = |a: &[i64], first, count| {
        check_direct_gram_panel(&a[first * n..(first + count) * n], &factor, n, first, count)
    };
    assert_eq!(check(&matrix, 0, 1), HomStatus::BracketFailed);
    assert_eq!(check(&matrix, n - 1, 1), HomStatus::BracketFailed);
    matrix[n - 1] = -(1 << 48);
    assert_eq!(check(&matrix, 0, 1), HomStatus::Ok);
    assert_eq!(check(&matrix, n - 1, 1), HomStatus::BracketFailed);
    matrix[(n - 1) * n] = -(1 << 48);
    assert_eq!(check(&matrix, n - 1, 1), HomStatus::Ok);
}

#[test]
fn full_gram_coverage_at_the_dimension_limit() {
    let n = 2048;
    let mut factor = vec![0; n * n];
    for i in 0..n {
        factor[i * n + i] = 1 << 40;
    }
    let mut matrix = vec![0; 512 * n];
    for first in (0..n).step_by(512) {
        matrix.fill(0);
        for row in 0..512 {
            matrix[row * n + first + row] = (1 << 48) + (1 << 24);
        }
        assert_eq!(
            check_direct_gram_panel(&matrix, &factor, n, first, 512),
            HomStatus::Ok
        );
    }
    // Rounding is charged per global column, including disjoint factor bands.
    matrix[0] = (1 << 24) - (n as i64 / 2);
    assert_eq!(
        check_direct_gram_panel(&matrix, &factor, n, n - 512, 512),
        HomStatus::Ok
    );
    matrix[0] += 1;
    assert_eq!(
        check_direct_gram_panel(&matrix, &factor, n, n - 512, 512),
        HomStatus::BracketFailed
    );
    factor.fill(1 << 52);
    assert_eq!(
        check_direct_gram_panel(&vec![i64::MIN; n], &factor, n, n - 1, 1),
        HomStatus::BracketFailed
    );
}

// Full signed products, with no support assumptions and no early row exit.
fn dense_direct(matrix: &[i64], factor: &[i64], n: usize) -> HomStatus {
    if factor.iter().any(|v| v.unsigned_abs() > 1 << 52) {
        return HomStatus::WidthLimit;
    }
    let mut worst = 0;
    for (i, left) in factor.chunks_exact(n).enumerate() {
        let mut row = (n as i128) << 31;
        for (j, right) in factor.chunks_exact(n).enumerate() {
            let product: i128 = left
                .iter()
                .zip(right)
                .map(|(&x, &y)| i128::from(x) * i128::from(y))
                .sum();
            let delta = if i == j { 1 << 56 } else { 0 };
            row += ((i128::from(matrix[i * n + j]) << 32) - product - delta).abs();
        }
        worst = worst.max(row);
    }
    if worst <= 1 << 56 {
        HomStatus::Ok
    } else {
        HomStatus::BracketFailed
    }
}

fn direct_cases() -> impl Strategy<Value = (usize, Vec<i64>, Vec<i64>)> {
    (1usize..10).prop_flat_map(|n| {
        let entry = prop_oneof![Just(0), -(1i64 << 40)..=(1 << 40)];
        (
            Just(n),
            prop::collection::vec(entry, n * n),
            prop::collection::vec(any::<i64>(), n * n),
        )
    })
}

proptest! {
    #[test]
    fn observed_bands_match_dense_direct_rows(
        (n, mut factor, mut matrix) in direct_cases(),
        lower in 0usize..9, upper in 0usize..9, pick in 0usize..81, boundary in 0usize..10,
        perturb in -(1i64 << 25)..=(1 << 25), extreme in any::<i64>(),
    ) {
        for (p, value) in factor.iter_mut().enumerate() {
            let (i, k) = (p / n, p % n);
            if i > k + lower || k > i + upper {
                *value = 0;
            }
        }
        prop_assert_eq!(check_direct_gram(&matrix, &factor, n), dense_direct(&matrix, &factor, n));

        // A consistent matrix visits every row. Then perturb only one direction.
        for (p, word) in matrix.iter_mut().enumerate() {
            let (i, j) = (p / n, p % n);
            let product: i128 = (0..n).map(|k| i128::from(factor[i * n + k]) * i128::from(factor[j * n + k])).sum();
            *word = i64::try_from(product >> 32).unwrap() + if i == j { 1 << 24 } else { 0 };
        }
        prop_assert_eq!(check_direct_gram(&matrix, &factor, n), HomStatus::Ok);
        let pos = pick % (n * n);
        matrix[pos] += perturb;
        let cut = boundary % (n + 1);
        for (first, end) in [(0, cut), (cut, n)] {
            if first == end {
                continue;
            }
            let panel = &matrix[first * n..end * n];
            let mut reference = matrix.clone();
            if !(first * n..end * n).contains(&pos) {
                reference[pos] -= perturb;
            }
            prop_assert_eq!(
                check_direct_gram_panel(panel, &factor, n, first, end - first),
                dense_direct(&reference, &factor, n)
            );
        }
        prop_assert_eq!(check_direct_gram(&matrix, &factor, n), dense_direct(&matrix, &factor, n));
        for x in [extreme, -(1 << 52), 1 << 52] {
            factor[pos] = x;
            prop_assert_eq!(check_direct_gram(&matrix, &factor, n), dense_direct(&matrix, &factor, n));
        }
    }
}

#[test]
fn a_scout_can_pass_even_when_the_optimal_trial_fails() {
    // TrialOptimality.trialScout_false_positive with a = 3 and Zm = B = W = 1.
    // Inputs have 24 fractional bits, so every product is an exact matrix word.
    let unit = 1_i64 << 24;
    for exponent in 5..=22 {
        let t = unit >> exponent;
        let positive = 2 * unit + t;
        let trial = unit / 2 + 2 * t;
        let residual = positive - 4 * trial;
        let scout = 3 * unit.pow(2) - positive.pow(2) + positive * trial;
        let actual = 3 * unit.pow(2) - (positive - trial).pow(2) - 3 * trial.pow(2);
        assert_eq!(actual, scout + residual * trial);

        // The true optimum is negative. Even deducting the quadratic loss
        // from the scout leaves enough room for an accepted integer factor.
        let loss = residual.pow(2) / 4;
        let optimistic = scout - loss;
        let optimum = actual + loss;
        assert!(optimum < 0);
        let radicand = i128::from(optimistic - unit) << 32;
        let factor = [i64::try_from(radicand.isqrt()).unwrap()];
        assert_eq!(check_direct_gram(&[optimistic], &factor, 1), HomStatus::Ok);
        for word in [actual, optimum] {
            assert_eq!(
                check_direct_gram(&[word], &factor, 1),
                HomStatus::BracketFailed
            );
        }
    }
}

//! Exact-arithmetic and numerical companion tests for periodic 3D Navier-Stokes UPOs,
//! equivariant O_24 x S^1 Hopf reductions, coupled true-orbit-to-Floquet Hill witnesses,
//! shifted periodic indefinite inertia, and exact fixed-width I320/U512 dual-border streaming.

use navier_arith::hom_poly::{U512, u512_add, u512_cmp};

/// Canonical 320-bit signed-magnitude accumulator mirroring the Charon/Aeneas `I320` contract:
/// all arithmetic methods preserve canonical zero (`is_canonical()` rejects `-0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CanonicalI320 {
    negative: bool,
    limbs: [u64; 5],
}

impl CanonicalI320 {
    const ZERO: Self = Self {
        negative: false,
        limbs: [0; 5],
    };

    fn is_zero(self) -> bool {
        self.limbs == [0; 5]
    }

    fn is_canonical(self) -> bool {
        !self.negative || !self.is_zero()
    }

    /// Negate while strictly preserving canonical zero (never creates `-0`).
    fn neg(self) -> Self {
        if self.is_zero() {
            Self::ZERO
        } else {
            Self {
                negative: !self.negative,
                limbs: self.limbs,
            }
        }
    }

    fn from_i128_product(a: i64, b: i64) -> Self {
        let neg = (a < 0) ^ (b < 0);
        let mag = (a as i128).unsigned_abs() * (b as i128).unsigned_abs();
        let limbs = [mag as u64, (mag >> 64) as u64, 0, 0, 0];
        if limbs == [0; 5] {
            Self::ZERO
        } else {
            Self {
                negative: neg,
                limbs,
            }
        }
    }

    fn cmp_mag(a: [u64; 5], b: [u64; 5]) -> std::cmp::Ordering {
        for i in (0..5).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn add_mag(a: [u64; 5], b: [u64; 5]) -> Option<[u64; 5]> {
        let mut out = [0u64; 5];
        let mut carry = 0u128;
        for i in 0..5 {
            let s = a[i] as u128 + b[i] as u128 + carry;
            out[i] = s as u64;
            carry = s >> 64;
        }
        if carry == 0 { Some(out) } else { None }
    }

    fn sub_mag_ge(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
        let mut out = [0u64; 5];
        let mut borrow = 0u128;
        for i in 0..5 {
            let av = a[i] as u128;
            let bv = b[i] as u128 + borrow;
            if av >= bv {
                out[i] = (av - bv) as u64;
                borrow = 0;
            } else {
                out[i] = ((1u128 << 64) + av - bv) as u64;
                borrow = 1;
            }
        }
        debug_assert_eq!(borrow, 0);
        out
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.negative == rhs.negative {
            let limbs = Self::add_mag(self.limbs, rhs.limbs)?;
            if limbs == [0; 5] {
                Some(Self::ZERO)
            } else {
                Some(Self {
                    negative: self.negative,
                    limbs,
                })
            }
        } else {
            match Self::cmp_mag(self.limbs, rhs.limbs) {
                std::cmp::Ordering::Equal => Some(Self::ZERO),
                std::cmp::Ordering::Greater => Some(Self {
                    negative: self.negative,
                    limbs: Self::sub_mag_ge(self.limbs, rhs.limbs),
                }),
                std::cmp::Ordering::Less => Some(Self {
                    negative: rhs.negative,
                    limbs: Self::sub_mag_ge(rhs.limbs, self.limbs),
                }),
            }
        }
    }
}

/// Outward right-shift of a 320-bit magnitude into a 256-bit `[u64; 4]` value.
/// Returns `None` if `ceil(mag / 2^shift) >= 2^256`.
fn rshift_ceil_u320_to_u256(mag: [u64; 5], shift: u32) -> Option<[u64; 4]> {
    if shift >= 320 {
        return Some([u64::from(mag != [0; 5]), 0, 0, 0]);
    }
    let word = (shift / 64) as usize;
    let bit = shift % 64;
    let mut rem = mag[..word].iter().any(|&w| w != 0);
    if bit != 0 && (mag[word] & ((1u64 << bit) - 1)) != 0 {
        rem = true;
    }
    let mut shifted = [0u64; 5];
    for (i, slot) in shifted.iter_mut().enumerate().take(5 - word) {
        let lo = mag[i + word] >> bit;
        let hi = if bit == 0 || i + word + 1 >= 5 {
            0
        } else {
            mag[i + word + 1] << (64 - bit)
        };
        *slot = lo | hi;
    }
    if rem {
        let mut carry = 1u128;
        for slot in &mut shifted {
            let s = *slot as u128 + carry;
            *slot = s as u64;
            carry = s >> 64;
            if carry == 0 {
                break;
            }
        }
        if carry != 0 {
            return None;
        }
    }
    if shifted[4] != 0 {
        return None;
    }
    Some([shifted[0], shifted[1], shifted[2], shifted[3]])
}

fn u512_from_u256_mul_u64(a: [u64; 4], w: u64) -> U512 {
    let mut limbs = [0u64; 8];
    let mut carry = 0u128;
    for i in 0..4 {
        let p = a[i] as u128 * w as u128 + carry;
        limbs[i] = p as u64;
        carry = p >> 64;
    }
    limbs[4] = carry as u64;
    U512 { limbs }
}

fn u512_shl_u64(w: u64, shift: u32) -> Option<U512> {
    if w == 0 {
        return Some(U512 { limbs: [0; 8] });
    }
    if shift >= 512 {
        return None;
    }
    let word = (shift / 64) as usize;
    let bit = shift % 64;
    let mut limbs = [0u64; 8];
    limbs[word] = w << bit;
    if bit != 0 {
        let hi = w >> (64 - bit);
        if hi != 0 {
            if word + 1 >= 8 {
                return None;
            }
            limbs[word + 1] = hi;
        }
    }
    Some(U512 { limbs })
}

fn u256_sub(a: [u64; 4], b: [u64; 4]) -> Option<[u64; 4]> {
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    for i in 0..4 {
        let ai = a[i] as u128;
        let bi = b[i] as u128 + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
    }
    if borrow != 0 { None } else { Some(out) }
}

/// Exact division-free max-product dual-border streaming gate on full 256-bit unsigned entries
/// `[[a, b^T], [c, D]]` scaled by `2^e` (`e < 256`) with integer field weights `w[0..n]`.
/// Checks BOTH coupled max-product contraction inequalities without division:
/// - Scalar row dual norm: `|a| + max_j (|b_j| / w_j) < 2^e` (`|b_j| < (2^e - |a|) * w_j`);
/// - Field row weighted `l^1_w` norm: `sum_i w_i |c_i| + max_j ((sum_i w_i |D_ij|) / w_j) < 2^e`
///   (equivalently `sum_i w_i |c_i| < 2^e` and `sum_i w_i |D_ij| < (2^e - sum_i w_i |c_i|) * w_j`).
fn check_max_product_dual_border_gate_u256(
    a_abs: [u64; 4],
    b_abs: &[[u64; 4]],
    c_abs: &[[u64; 4]],
    d_abs: &[Vec<[u64; 4]>],
    weights: &[u64],
    scale_exp: u32,
) -> bool {
    let n = weights.len();
    assert_eq!(b_abs.len(), n);
    assert_eq!(c_abs.len(), n);
    assert_eq!(d_abs.len(), n);
    for row in d_abs {
        assert_eq!(row.len(), n);
    }
    if weights.contains(&0) || scale_exp >= 256 {
        return false;
    }
    let Some(unit_512) = u512_shl_u64(1, scale_exp) else {
        return false;
    };
    let unit_256 = [
        unit_512.limbs[0],
        unit_512.limbs[1],
        unit_512.limbs[2],
        unit_512.limbs[3],
    ];
    let a_512 = U512 {
        limbs: [a_abs[0], a_abs[1], a_abs[2], a_abs[3], 0, 0, 0, 0],
    };
    if u512_cmp(a_512, unit_512) >= 0 {
        return false;
    }
    let Some(rem_a) = u256_sub(unit_256, a_abs) else {
        return false;
    };
    // Exact division-free scalar-row check: for every j, |b_j| / w_j < rem_a <=> |b_j| < rem_a * w_j.
    for j in 0..n {
        let b_512 = U512 {
            limbs: [
                b_abs[j][0],
                b_abs[j][1],
                b_abs[j][2],
                b_abs[j][3],
                0,
                0,
                0,
                0,
            ],
        };
        let thresh_b = u512_from_u256_mul_u64(rem_a, weights[j]);
        if u512_cmp(b_512, thresh_b) >= 0 {
            return false;
        }
    }
    // Field column weighted l^1_w check for scalar border column `c`:
    let mut c_sum = U512 { limbs: [0; 8] };
    for i in 0..n {
        let term = u512_from_u256_mul_u64(c_abs[i], weights[i]);
        let Some(next) = u512_add(c_sum, term) else {
            return false;
        };
        c_sum = next;
    }
    if u512_cmp(c_sum, unit_512) >= 0 {
        return false;
    }
    // Since `c_sum < 2^scale_exp < 2^256`, limbs 4..8 are zero and `rem_c = 2^e - c_sum` fits in U256.
    debug_assert!(c_sum.limbs[4..].iter().all(|&l| l == 0));
    let Some(rem_c) = u256_sub(
        unit_256,
        [
            c_sum.limbs[0],
            c_sum.limbs[1],
            c_sum.limbs[2],
            c_sum.limbs[3],
        ],
    ) else {
        return false;
    };
    // Coupled field-row check: `c_w + d_w(j) < 1 <=> col_j < (2^e - c_sum) * w_j`.
    for j in 0..n {
        let mut col = U512 { limbs: [0; 8] };
        for i in 0..n {
            let term = u512_from_u256_mul_u64(d_abs[i][j], weights[i]);
            let Some(next) = u512_add(col, term) else {
                return false;
            };
            col = next;
        }
        let thresh = u512_from_u256_mul_u64(rem_c, weights[j]);
        if u512_cmp(col, thresh) >= 0 {
            return false;
        }
    }
    true
}

/// Convenience `u64`-entry wrapper forwarding into `check_max_product_dual_border_gate_u256`.
fn check_max_product_dual_border_gate(
    a_abs: u64,
    b_abs: &[u64],
    c_abs: &[u64],
    d_abs: &[Vec<u64>],
    weights: &[u64],
    scale_exp: u32,
) -> bool {
    let b_u256: Vec<[u64; 4]> = b_abs.iter().map(|&x| [x, 0, 0, 0]).collect();
    let c_u256: Vec<[u64; 4]> = c_abs.iter().map(|&x| [x, 0, 0, 0]).collect();
    let d_u256: Vec<Vec<[u64; 4]>> = d_abs
        .iter()
        .map(|row| row.iter().map(|&x| [x, 0, 0, 0]).collect())
        .collect();
    check_max_product_dual_border_gate_u256(
        [a_abs, 0, 0, 0],
        &b_u256,
        &c_u256,
        &d_u256,
        weights,
        scale_exp,
    )
}

#[test]
fn canonical_i320_rshift_and_dual_border_gate_tests() {
    // 1. Canonical zero invariant: negating `0 * nonzero` MUST stay canonical `+0`,
    //    while a manually constructed `-0` fails `is_canonical()`.
    let zero_prod = CanonicalI320::from_i128_product(0, -17);
    assert!(zero_prod.is_canonical() && !zero_prod.negative);
    let neg_zero_prod = zero_prod.neg();
    assert!(neg_zero_prod.is_canonical() && !neg_zero_prod.negative);
    assert_eq!(neg_zero_prod, CanonicalI320::ZERO);
    let bad_neg_zero = CanonicalI320 {
        negative: true,
        limbs: [0; 5],
    };
    assert!(!bad_neg_zero.is_canonical());

    // 2. Exact signed I320 arithmetic: cancellation, same-sign add, 320-bit overflow,
    //    opposite-sign Greater/Less with multi-limb borrow, and `i64::MIN * i64::MIN`.
    let pos = CanonicalI320::from_i128_product(1_000_000_007, 998_244_353);
    let neg = pos.neg();
    assert_eq!(pos.checked_add(neg), Some(CanonicalI320::ZERO));

    let big_pos = CanonicalI320 {
        negative: false,
        limbs: [u64::MAX, u64::MAX, 0, 0, 0],
    };
    let one_pos = CanonicalI320::from_i128_product(1, 1);
    let carried = big_pos.checked_add(one_pos).unwrap();
    assert_eq!(
        carried,
        CanonicalI320 {
            negative: false,
            limbs: [0, 0, 1, 0, 0],
        }
    );
    // Multi-limb borrow in both opposite-sign orderings (Greater and Less):
    let two_128 = carried;
    assert_eq!(two_128.checked_add(one_pos.neg()), Some(big_pos));
    assert_eq!(one_pos.checked_add(two_128.neg()), Some(big_pos.neg()));
    // 320-bit overflow returns None:
    let max_i320 = CanonicalI320 {
        negative: false,
        limbs: [u64::MAX; 5],
    };
    assert_eq!(max_i320.checked_add(one_pos), None);
    // `i64::MIN * i64::MIN = 2^126` stays exact and nonnegative:
    let min_sq = CanonicalI320::from_i128_product(i64::MIN, i64::MIN);
    assert!(min_sq.is_canonical() && !min_sq.negative);
    assert_eq!(min_sq.limbs, [0, 1u64 << 62, 0, 0, 0]);

    // 3. Outward right-shift ceiling boundaries:
    //    - `shift == 0` exact identity on U256 and overflow on 257-bit value;
    //    - exact multiple (`rem == false`) vs remainder (`rem == true`);
    //    - word-aligned `shift == 64` with zero vs nonzero dropped lower limb;
    //    - `2^274 - 1` at `s = 18` (overflows U256) vs `s = 19` (`2^255`);
    //    - `s = 320` saturation.
    assert_eq!(
        rshift_ceil_u320_to_u256([42, 7, 0, 0, 0], 0),
        Some([42, 7, 0, 0])
    );
    assert_eq!(rshift_ceil_u320_to_u256([0, 0, 0, 0, 1], 0), None);
    assert_eq!(
        rshift_ceil_u320_to_u256([16, 0, 0, 0, 0], 4),
        Some([1, 0, 0, 0])
    );
    assert_eq!(
        rshift_ceil_u320_to_u256([17, 0, 0, 0, 0], 4),
        Some([2, 0, 0, 0])
    );
    assert_eq!(
        rshift_ceil_u320_to_u256([0, 9, 0, 0, 0], 64),
        Some([9, 0, 0, 0])
    );
    assert_eq!(
        rshift_ceil_u320_to_u256([1, 9, 0, 0, 0], 64),
        Some([10, 0, 0, 0])
    );
    let two_274_minus_1 = [u64::MAX, u64::MAX, u64::MAX, u64::MAX, (1u64 << 18) - 1];
    assert_eq!(rshift_ceil_u320_to_u256(two_274_minus_1, 18), None);
    assert_eq!(
        rshift_ceil_u320_to_u256(two_274_minus_1, 19),
        Some([0, 0, 0, 1u64 << 63])
    );
    assert_eq!(rshift_ceil_u320_to_u256([0; 5], 320), Some([0, 0, 0, 0]));
    assert_eq!(
        rshift_ceil_u320_to_u256([1, 0, 0, 0, 0], 320),
        Some([1, 0, 0, 0])
    );

    // 4. Max-product dual-border gate vs unweighted concatenation and decoupled-row traps:
    //    With scale 2^10 = 1024, weights = [1, 4]:
    //    - a = 256, b = [512, 2048] => |a| + max |b_j|/w_j = 256 + 512 = 768 < 1024;
    //    - c = [64, 64] => c_w = 1*64 + 4*64 = 320;
    //    - d_ok = [[128, 256], [128, 512]] => col0 = 1*128 + 4*128 = 640 (d_w(0) = 640),
    //      col1 = 1*256 + 4*512 = 2304 (d_w(1) = 576);
    //    - c_w + max d_w = 320 + 640 = 960 < 1024 (PASS).
    let d_ok = vec![vec![128, 256], vec![128, 512]];
    assert!(check_max_product_dual_border_gate(
        256,
        &[512, 2048],
        &[64, 64],
        &d_ok,
        &[1, 4],
        10
    ));
    // Coupled field-row rejection: c = [100, 100] satisfies c_w = 500 < 1024 and d_w(0) = 640 < 1024
    // individually, yet c_w + d_w(0) = 1140 >= 1024 (MUST REJECT!).
    assert!(!check_max_product_dual_border_gate(
        256,
        &[512, 2048],
        &[100, 100],
        &d_ok,
        &[1, 4],
        10
    ));
    // Expanding 2x2 matrix with spectral radius > 1 (a=512, b=410, c=920, D=920) MUST REJECT:
    assert!(!check_max_product_dual_border_gate(
        512,
        &[410],
        &[920],
        &[vec![920]],
        &[1],
        10
    ));
    // Scalar-row dual rejection: b_1 = 3072 => |a| + 3072/4 = 1024 >= 1024 (REJECT).
    assert!(!check_max_product_dual_border_gate(
        256,
        &[512, 3072],
        &[64, 64],
        &d_ok,
        &[1, 4],
        10
    ));
    // Scalar border column `c` weighted l^1_w rejection: 1*200 + 4*206 = 1024 >= 1024 (REJECT).
    assert!(!check_max_product_dual_border_gate(
        256,
        &[512, 2048],
        &[200, 206],
        &d_ok,
        &[1, 4],
        10
    ));
    // Field column `D` rejection with `c = 0`: col0 = 1*256 + 4*192 = 1024 >= 1024 (REJECT).
    let d_bad = vec![vec![256, 256], vec![192, 512]];
    assert!(!check_max_product_dual_border_gate(
        256,
        &[512, 2048],
        &[0, 0],
        &d_bad,
        &[1, 4],
        10
    ));
    // Multi-limb U512 carry coverage (both multiplication carry and `u512_add` limb-carry):
    // 1) Product carry: `2 * 2^63 = 2^64` has low limb `0` and upper limb `1`.
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0],
        &[1u64 << 63],
        &[vec![0]],
        &[2],
        10
    ));
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0],
        &[0],
        &[vec![1u64 << 63]],
        &[2],
        10
    ));
    // 2) `u512_add` carry between limbs: two individually one-limb weighted terms `2^63 + 2^63 = 2^64`
    //    (low limb `0`, upper limb `1`) must reject for BOTH `c` and `D` accumulators.
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0, 0],
        &[1u64 << 63, 1u64 << 63],
        &[vec![0, 0], vec![0, 0]],
        &[1, 1],
        10
    ));
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0, 0],
        &[0, 0],
        &[vec![1u64 << 63, 0], vec![1u64 << 63, 0]],
        &[1, 1],
        10
    ));
    // Tight 2-limb pass/reject boundary on column `D` at `scale_exp = 62`, `weight = 16`:
    // RHS is `2^62 * 16 = 2^66` (`limbs = [0, 4, ...]`); `d = 2^62 - 1` gives `2^66 - 16` (PASS),
    // while `d = 2^62` gives `2^66` (low limb `0`, upper limb `4` -> REJECT).
    assert!(check_max_product_dual_border_gate(
        0,
        &[0],
        &[0],
        &[vec![(1u64 << 62) - 1]],
        &[16],
        62
    ));
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0],
        &[0],
        &[vec![1u64 << 62]],
        &[16],
        62
    ));

    // 5. End-to-end `rshift_ceil_u320_to_u256 -> check_max_product_dual_border_gate_u256` handoff
    //    with nonzero upper limbs (limbs 1..3), exercising acceptance just below threshold and
    //    rejection at equality for `c`, `D`, and `b`:
    //    - `two_274_minus_1` shifted right by 74 with ceiling rounds up to exact `2^200 = [0, 0, 0, 1 << 8]`.
    //    - `(2^274 - 2^74)` shifted right by 74 gives exact `2^200 - 1 = [MAX, MAX, MAX, (1 << 8) - 1]`.
    let rounded_eq = rshift_ceil_u320_to_u256(two_274_minus_1, 74).expect("fits in U256");
    assert_eq!(rounded_eq, [0, 0, 0, 1u64 << 8]);
    let exact_below_320 = [0, u64::MAX << 10, u64::MAX, u64::MAX, (1u64 << 18) - 1];
    let rounded_below = rshift_ceil_u320_to_u256(exact_below_320, 74).expect("fits in U256");
    assert_eq!(
        rounded_below,
        [u64::MAX, u64::MAX, u64::MAX, (1u64 << 8) - 1]
    );
    let zero_u256 = [0u64; 4];
    // Feed directly into `c` (weight 1, scale 2^200): `2^200 - 1` passes, `2^200` rejects.
    assert!(check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[rounded_below],
        &[vec![zero_u256]],
        &[1],
        200
    ));
    assert!(!check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[rounded_eq],
        &[vec![zero_u256]],
        &[1],
        200
    ));
    // Feed directly into `D` (weight 4, scale 2^200 -> weighted threshold `4 * 2^200`):
    // `4 * (2^200 - 1) < 4 * 2^200` passes, `4 * 2^200` rejects (and low limbs of `rounded_eq` are 0).
    assert!(check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[zero_u256],
        &[vec![rounded_below]],
        &[4],
        200
    ));
    assert!(!check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[zero_u256],
        &[vec![rounded_eq]],
        &[4],
        200
    ));
    // Feed directly into `b` (weight 1, `a = 0`, scale 2^200): `2^200 - 1` passes, `2^200` rejects.
    assert!(check_max_product_dual_border_gate_u256(
        zero_u256,
        &[rounded_below],
        &[zero_u256],
        &[vec![zero_u256]],
        &[1],
        200
    ));
    assert!(!check_max_product_dual_border_gate_u256(
        zero_u256,
        &[rounded_eq],
        &[zero_u256],
        &[vec![zero_u256]],
        &[1],
        200
    ));
    // Full-width fifth-limb carry coverage: at `scale_exp = 255`, `c = 2^255` with weight `2`
    // yields `2^256` (low 4 limbs all `0`, limb 4 = `1`), which must reject for BOTH `c` and `D`.
    let two_255 = [0, 0, 0, 1u64 << 63];
    assert!(!check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[two_255],
        &[vec![zero_u256]],
        &[2],
        255
    ));
    assert!(!check_max_product_dual_border_gate_u256(
        zero_u256,
        &[zero_u256],
        &[zero_u256],
        &[vec![two_255]],
        &[2],
        255
    ));
    // Invalid parameter rejections: zero weight, `scale_exp >= 256`, and `a_abs >= 2^scale_exp`:
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0, 0],
        &[0, 0],
        &[vec![0, 0], vec![0, 0]],
        &[0, 1],
        10
    ));
    assert!(!check_max_product_dual_border_gate(
        0,
        &[0],
        &[0],
        &[vec![0]],
        &[1],
        256
    ));
    assert!(!check_max_product_dual_border_gate(
        1024,
        &[0],
        &[0],
        &[vec![0]],
        &[1],
        10
    ));
}

#[test]
fn o24_hopf_counts_d2_vs_d4_floquet_bottleneck_and_wiener_vs_hilbert_tail() {
    // 1. Exact spherical K = 5 (0 < |k|^2 <= 25) and K = 4 (0 < |k|^2 <= 16) lattice enumeration:
    let count_sphere = |k_max: i32| -> (i64, i64, i64, i64) {
        let mut modes = 0i64;
        for kx in -k_max..=k_max {
            for ky in -k_max..=k_max {
                for kz in -k_max..=k_max {
                    let r2 = kx * kx + ky * ky + kz * kz;
                    if r2 > 0 && r2 <= k_max * k_max {
                        modes += 1;
                    }
                }
            }
        }
        let d_full = 2 * modes;
        let a2 = 2 * (1 - if k_max % 2 == 0 { 1 } else { -1 });
        let b2_axis = (1..=k_max).filter(|&m| 2 * m * m <= k_max * k_max).count() as i64;
        let c3_axis = (1..=k_max).filter(|&m| 3 * m * m <= k_max * k_max).count() as i64;
        let b2 = -4 * b2_axis;
        let c3 = -2 * c3_axis;
        (d_full, a2, b2, c3)
    };

    let (d5, a2_5, b2_5, c3_5) = count_sphere(5);
    assert_eq!((d5, a2_5, b2_5, c3_5), (1028, 4, -12, -4));
    let (d4, a2_4, b2_4, c3_4) = count_sphere(4);
    assert_eq!((d4, a2_4, b2_4, c3_4), (512, 0, -8, -4));
    // Conditional orbit and character-sector dimension counts (assuming operator equivariance
    // under the corresponding subgroup; simplicity/reality of Floquet eigenvalues is not certified here):
    // Twisted standing D_4 orbit (K = 5, M = 10): n_even = (D + a2 + 2a2 + 2b2)/8 = 127,
    // n_odd = (D + a2 - 2a2 - 2b2)/8 = 131, d_st = n_0 + 2*(5*131 + 5*127) + 1 = 2708.
    let d4_even = (d5 + a2_5 + 2 * a2_5 + 2 * b2_5) / 8;
    let d4_odd = (d5 + a2_5 - 2 * a2_5 - 2 * b2_5) / 8;
    assert_eq!((d4_even, d4_odd), (127, 131));
    let d4_orbit = d4_even + 2 * (5 * d4_odd + 5 * d4_even) + 1;
    assert_eq!(d4_orbit, 2708);
    // D_4 maximal V_4 = <(r^2, 0), (h, 1/2)> transverse complex character-sector dimension count:
    // n_even = (D - a2 + a2 - a2)/4 = (D - a2)/4 = 256, n_odd = 256 => 1 real profile = 256 + 2*10*256 = 5376,
    // complex eigenpair (P + i Q, alpha + i beta) = 2 * 5376 + 2 = 10754 real unknowns.
    let d4_v4_mode = (d5 - a2_5) / 4;
    assert_eq!(d4_v4_mode, 256);
    let d4_floquet_real = 2 * (d4_v4_mode + 2 * 10 * d4_v4_mode) + 2;
    assert_eq!(d4_floquet_real, 10_754);

    // Conditional twisted standing D_2 orbit (K = 5, M = 10) vs (-1, +1) character-sector counts (K = 5, K = 4):
    let d2_even = (d5 + b2_5 + (a2_5 + b2_5)) / 4;
    let d2_odd = (d5 + b2_5 - (a2_5 + b2_5)) / 4;
    assert_eq!((d2_even, d2_odd), (252, 256));
    let d2_orbit = d2_even + 2 * (5 * d2_odd + 5 * d2_even) + 1;
    assert_eq!(d2_orbit, 5333);
    // (-1, +1) character under Sigma_{D2} = <(d, 0), (s, 1/2)>:
    // n_m = (D - b2 + (-1)^m * (a2 - b2)) / 4 => even = (1028 + 12 + 16)/4 = 264, odd = (1028 + 12 - 16)/4 = 256.
    // Conditional real eigenpair count (phi, lambda) = 264 + 2*(5*256 + 5*264) + 1 = 5465 (< 10754).
    let d2_fl_even = (d5 - b2_5 + (a2_5 - b2_5)) / 4;
    let d2_fl_odd = (d5 - b2_5 - (a2_5 - b2_5)) / 4;
    assert_eq!((d2_fl_even, d2_fl_odd), (264, 256));
    let d2_floquet_real = d2_fl_even + 2 * (5 * d2_fl_odd + 5 * d2_fl_even) + 1;
    assert_eq!(d2_floquet_real, 5465);
    // At K = 4, M = 10, the same (-1, +1) D_2 character-sector count is 2733 unknowns:
    let d2_fl4_even = (d4 - b2_4 + (a2_4 - b2_4)) / 4;
    let d2_fl4_odd = (d4 - b2_4 - (a2_4 - b2_4)) / 4;
    assert_eq!((d2_fl4_even, d2_fl4_odd), (132, 128));
    let d2_floquet4_real = d2_fl4_even + 2 * (5 * d2_fl4_odd + 5 * d2_fl4_even) + 1;
    assert_eq!(d2_floquet4_real, 2733);
    assert!(
        2 * d2_floquet_real > d4_floquet_real - 200 && d2_floquet_real * 2 < d4_floquet_real + 200
    );
    // Dense 8-byte inverse for D_4 orbit (2708) already exceeds 20 MB:
    assert_eq!(d4_orbit * d4_orbit * 8, 58_666_112);

    // 2. Equal-ABC R = 13.044 Wiener diagonal-tail wall vs Hilbert skew-symmetric coercivity:
    let r = 13.044_f64;
    let wiener_tail = |k: u32| -> f64 {
        let rk = ((k * k + 1) as f64).sqrt();
        let stencil = (1.0 + 1.0 / rk).powi(2);
        let v_a0 = 3.0 * std::f64::consts::SQRT_2;
        (r / rk + r / (rk * rk)) * v_a0 * stencil
    };
    assert!(wiener_tail(5) > 18.5, "K = 5 Wiener tail must exceed 18.5");
    assert!(wiener_tail(58) > 1.0, "K = 58 Wiener tail still exceeds 1");
    assert!(
        wiener_tail(59) < 1.0,
        "K = 59 first drops Wiener tail below 1"
    );
    // Meanwhile Hilbert L^2/H^1 skew-symmetric coercivity needs sqrt(sqrt(2)*R) < sqrt(K^2+1):
    let hilbert_cutoff = (std::f64::consts::SQRT_2 * r).sqrt();
    assert!(
        hilbert_cutoff < 26.0_f64.sqrt(),
        "Hilbert already coercive at K = 5"
    );
}

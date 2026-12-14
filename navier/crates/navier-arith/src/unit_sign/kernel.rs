//! Division-free replay of sign certificates for integer polynomials on `[0, 1]`.
//!
//! The Lean capture compiles this file alone, so it names nothing outside it. Every
//! intermediate is an exact `Word`, a signed magnitude of 35 limbs; an operation that leaves its
//! range refuses with `WidthCap` instead of wrapping or panicking. The caps keep every
//! intermediate inside the range, so no entry point returns `WidthCap` (proved in the capture).
#![expect(
    clippy::question_mark,
    reason = "Explicit Option branches avoid Try trait externs in the pinned Aeneas capture."
)]

/// Largest formal degree of every polynomial the kernel stores.
pub const UNIT_SIGN_MAX_DEGREE: usize = 32;

/// Coefficients stored per polynomial, `UNIT_SIGN_MAX_DEGREE + 1`.
pub const UNIT_SIGN_COEFFICIENTS: usize = 33;

/// Most leaves in one positivity cover.
pub const UNIT_SIGN_MAX_LEAVES: usize = 4096;

/// Largest leaf depth. Endpoint numerators stay below `2^61`, so the exact endpoint
/// comparisons stay below `2^121`.
pub const UNIT_SIGN_MAX_DEPTH: u32 = 60;

const N: usize = UNIT_SIGN_COEFFICIENTS;

/// Limbs of a `Word`. Within the caps every intermediate stays below `2^2182` in absolute value,
/// inside the `2^2240` of 35 limbs.
const LIMBS: usize = 35;

/// Limbs of the full product of two magnitudes.
const PRODUCT_LIMBS: usize = 2 * LIMBS;

/// The exact scalar: a sign and a magnitude below `2^(64 LIMBS)` in little-endian limbs of 64
/// bits. Zero is never negative, so every integer in range has one representation and equal
/// words have equal fields. The fields are private: words come from the constants, the
/// conversions and the operations below, each of which keeps zero nonnegative. The algorithm
/// uses words only through `word_add`, `word_mul`, the sign tests, `word_eq`, `word_lt`, the
/// conversions and the constants.
#[derive(Clone, Copy)]
pub(super) struct Word {
    negative: bool,
    limbs: [u64; LIMBS],
}

/// `0`.
const ZERO: Word = Word {
    negative: false,
    limbs: [0; LIMBS],
};

/// `1`.
const ONE: Word = Word {
    negative: false,
    limbs: [
        1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0,
    ],
};

/// `-1`.
const MINUS_ONE: Word = Word {
    negative: true,
    limbs: ONE.limbs,
};

/// `2`.
const TWO: Word = Word {
    negative: false,
    limbs: [
        2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0,
    ],
};

/// The word of `value`.
pub(super) fn word_from_u64(value: u64) -> Word {
    let mut limbs = [0; LIMBS];
    limbs[0] = value;
    Word {
        negative: false,
        limbs,
    }
}

/// `|value|`. For a negative value it is `(-1 - value) + 1`, which is `2^127` at `i128::MIN`.
fn magnitude_of(value: i128) -> u128 {
    if value < 0 {
        (-1 - value) as u128 + 1
    } else {
        value as u128
    }
}

/// The word of `value`, `i128::MIN` included.
pub(super) fn word_from_i128(value: i128) -> Word {
    let magnitude = magnitude_of(value);
    let mut limbs = [0; LIMBS];
    limbs[0] = magnitude as u64;
    limbs[1] = (magnitude >> 64) as u64;
    Word {
        negative: value < 0,
        limbs,
    }
}

/// One more than the index of the highest nonzero limb, and zero for a zero magnitude.
fn length(limbs: &[u64; LIMBS]) -> usize {
    let mut n = LIMBS;
    while n > 0 && limbs[n - 1] == 0 {
        n -= 1;
    }
    n
}

/// The word of this sign and magnitude, nonnegative when the magnitude is zero.
fn signed(negative: bool, limbs: [u64; LIMBS]) -> Word {
    Word {
        negative: negative && length(&limbs) != 0,
        limbs,
    }
}

/// Whether magnitude `left` is below magnitude `right`, from the highest limb down.
fn magnitude_less(left: &[u64; LIMBS], right: &[u64; LIMBS]) -> bool {
    let mut index = LIMBS;
    while index > 0 {
        index -= 1;
        if left[index] != right[index] {
            return left[index] < right[index];
        }
    }
    false
}

/// Whether the two magnitudes are equal.
fn magnitude_eq(left: &[u64; LIMBS], right: &[u64; LIMBS]) -> bool {
    let mut index = 0;
    while index < LIMBS {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// `left + right`, or `None` at `2^(64 LIMBS)` and above.
fn magnitude_add(left: &[u64; LIMBS], right: &[u64; LIMBS]) -> Option<[u64; LIMBS]> {
    let mut sum = [0; LIMBS];
    let mut carry = false;
    let mut index = 0;
    while index < LIMBS {
        let (low, first) = left[index].overflowing_add(right[index]);
        let (low, second) = low.overflowing_add(carry as u64);
        sum[index] = low;
        carry = first || second;
        index += 1;
    }
    if carry { None } else { Some(sum) }
}

/// `left − right` for `right ≤ left`; the final borrow is then zero.
fn magnitude_sub(left: &[u64; LIMBS], right: &[u64; LIMBS]) -> [u64; LIMBS] {
    let mut difference = [0; LIMBS];
    let mut borrow = false;
    let mut index = 0;
    while index < LIMBS {
        let (low, first) = left[index].overflowing_sub(right[index]);
        let (low, second) = low.overflowing_sub(borrow as u64);
        difference[index] = low;
        borrow = first || second;
        index += 1;
    }
    difference
}

/// `wide + digit · right · 2^(64 row)` over the first `length` limbs of `right`, for `wide`
/// zero from limb `row + length` up. A limb product plus a limb and a carry fits `u128`.
fn mul_row(
    mut wide: [u64; PRODUCT_LIMBS],
    digit: u64,
    right: &[u64; LIMBS],
    length: usize,
    row: usize,
) -> [u64; PRODUCT_LIMBS] {
    let mut carry: u128 = 0;
    let mut column = 0;
    while column < length {
        let slot = row + column;
        let total = (digit as u128) * (right[column] as u128) + (wide[slot] as u128) + carry;
        wide[slot] = total as u64;
        carry = total >> 64;
        column += 1;
    }
    wide[row + length] = carry as u64;
    wide
}

/// Whether the limbs from `LIMBS` up are zero.
fn high_zero(wide: &[u64; PRODUCT_LIMBS]) -> bool {
    let mut index = LIMBS;
    while index < PRODUCT_LIMBS {
        if wide[index] != 0 {
            return false;
        }
        index += 1;
    }
    true
}

/// The limbs below `LIMBS`.
fn low_half(wide: &[u64; PRODUCT_LIMBS]) -> [u64; LIMBS] {
    let mut low = [0; LIMBS];
    let mut index = 0;
    while index < LIMBS {
        low[index] = wide[index];
        index += 1;
    }
    low
}

/// `left · right` by schoolbook rows over the nonzero limbs, or `None` at `2^(64 LIMBS)` and
/// above.
fn magnitude_mul(left: &[u64; LIMBS], right: &[u64; LIMBS]) -> Option<[u64; LIMBS]> {
    let left_length = length(left);
    let right_length = length(right);
    let mut wide = [0; PRODUCT_LIMBS];
    let mut row = 0;
    while row < left_length {
        wide = mul_row(wide, left[row], right, right_length, row);
        row += 1;
    }
    if high_zero(&wide) {
        Some(low_half(&wide))
    } else {
        None
    }
}

/// `left + right`, or `None` exactly when it leaves the word range.
pub(super) fn word_add(left: Word, right: Word) -> Option<Word> {
    if left.negative == right.negative {
        let Some(sum) = magnitude_add(&left.limbs, &right.limbs) else {
            return None;
        };
        Some(signed(left.negative, sum))
    } else if magnitude_less(&left.limbs, &right.limbs) {
        Some(signed(
            right.negative,
            magnitude_sub(&right.limbs, &left.limbs),
        ))
    } else {
        Some(signed(
            left.negative,
            magnitude_sub(&left.limbs, &right.limbs),
        ))
    }
}

/// `left · right`, or `None` exactly when it leaves the word range.
pub(super) fn word_mul(left: Word, right: Word) -> Option<Word> {
    let Some(product) = magnitude_mul(&left.limbs, &right.limbs) else {
        return None;
    };
    Some(signed(left.negative != right.negative, product))
}

/// `word = 0`.
pub(super) fn word_is_zero(word: Word) -> bool {
    length(&word.limbs) == 0
}

/// `word < 0`.
pub(super) fn word_is_negative(word: Word) -> bool {
    word.negative
}

/// `word > 0`.
pub(super) fn word_is_positive(word: Word) -> bool {
    !word.negative && !word_is_zero(word)
}

/// `left = right`.
pub(super) fn word_eq(left: Word, right: Word) -> bool {
    left.negative == right.negative && magnitude_eq(&left.limbs, &right.limbs)
}

/// `left < right`.
pub(super) fn word_lt(left: Word, right: Word) -> bool {
    if left.negative != right.negative {
        left.negative
    } else if left.negative {
        magnitude_less(&right.limbs, &left.limbs)
    } else {
        magnitude_less(&left.limbs, &right.limbs)
    }
}

/// Ascending coefficients, zero beyond the formal degree.
pub(super) type Poly = [Word; N];

/// The sign claimed on the closed unit interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitSignClaim {
    /// `0 ≤ p(u)` for every `u` in `[0, 1]`.
    Nonnegative,
    /// `0 < p(u)` for every `u` in `[0, 1]`.
    Positive,
    /// `0 < p(u)` for every `u` in `[0, 1)` and `p(1) = 0`.
    FirstContact,
}

/// The closed dyadic interval `[index / 2^depth, (index + 1) / 2^depth]`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DyadicLeaf {
    pub depth: u32,
    pub index: u64,
}

/// A certificate `k p = u^α (1 − u)^β s² h` with `h` positive on every leaf.
///
/// Coefficient slices are ascending. The formal degree of a slice is its length minus
/// one, and zero for an empty slice, which denotes the zero polynomial.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSignCertificate<'a> {
    /// The positive multiplier `k`.
    pub scale: u64,
    /// The order `α` of the factor `u`.
    pub left_order: usize,
    /// The order `β` of the factor `1 − u`.
    pub right_order: usize,
    /// The square root `s` of the square factor.
    pub root: &'a [i128],
    /// The factor `h`, positive on each leaf.
    pub factor: &'a [i128],
    /// Leaves tiling `[0, 1]` in increasing order.
    pub leaves: &'a [DyadicLeaf],
}

/// A polynomial operand of the certificate identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitSignOperand {
    Polynomial,
    Root,
    Factor,
}

/// What the claim requires of the certificate shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitSignShape {
    /// `Positive` and `FirstContact` need `α = 0`.
    LeftOrder,
    /// `Positive` needs `β = 0`, `FirstContact` needs `β ≥ 1`.
    RightOrder,
    /// `Positive` and `FirstContact` need `s` of length one and nonzero. Under `Nonnegative`
    /// the weighted form also refuses a zero `S` of at most `UNIT_SIGN_COEFFICIENTS`
    /// coefficients; a longer `S` is left to the offset and coefficient checks that follow.
    Root,
}

/// The computation whose exact intermediate left the `Word` range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitSignStage {
    /// `k p`.
    Scaled,
    /// `u^α (1 − u)^β s² h`.
    Product,
    /// The leaf scale `2^depth`, its endpoint products, or its Bernstein controls.
    Leaf { leaf: usize },
}

/// A refusal from [`verify_unit_sign`], naming the first failed check. The stages run in
/// this order: claim shape; coefficient caps of `p`, `s`, `h`; zero scale; product degree;
/// `k p` and then the product, each refusing with `WidthCap`; the identity; the leaf count.
/// Each leaf then runs, before the next: depth, `2^depth` (`WidthCap`), index range,
/// endpoint products (`WidthCap`), gap, overlap, controls (`WidthCap`), control signs and
/// the next cursor (`WidthCap`). `ShortCover` comes last.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitSignRefusal {
    /// The certificate shape does not fit the claim.
    ClaimShape { shape: UnitSignShape },
    /// The operand has more than `UNIT_SIGN_COEFFICIENTS` coefficients.
    DegreeCap { operand: UnitSignOperand },
    /// The scale `k` is zero.
    ZeroScale,
    /// `α + β + 2 deg s + deg h` exceeds `UNIT_SIGN_MAX_DEGREE`.
    ProductDegreeCap,
    /// An exact intermediate left the `Word` range.
    WidthCap { stage: UnitSignStage },
    /// `k p` and the certified product first differ at this coefficient.
    Identity { coefficient: usize },
    /// There are no leaves or more than `UNIT_SIGN_MAX_LEAVES`.
    LeafCount,
    /// The depth exceeds `UNIT_SIGN_MAX_DEPTH` or the index is at least `2^depth`.
    LeafRange { leaf: usize },
    /// The left end lies right of the previous right end, or of `0` for the first leaf.
    LeafGap { leaf: usize },
    /// The left end lies left of the previous right end, or of `0` for the first leaf.
    LeafOverlap { leaf: usize },
    /// The leaf test fails at this scaled Bernstein coefficient: the first is checked for
    /// positivity, then the `n`-th, then the others in ascending order for nonnegativity.
    LeafSign { leaf: usize, coefficient: usize },
    /// The last leaf ends before `1`.
    ShortCover,
}

/// Evidence that the claim holds for the borrowed coefficients, issued on acceptance by
/// [`verify_unit_sign`] or [`verify_weighted_unit_sign`]; it does not name the evidence form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSignProof<'a> {
    claim: UnitSignClaim,
    polynomial: &'a [i128],
}

impl<'a> UnitSignProof<'a> {
    /// The claim the accepted certificate proves.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim
    }

    /// The exact coefficient slice the certificate was checked against.
    pub const fn polynomial(&self) -> &'a [i128] {
        self.polynomial
    }
}

/// The rational point `numerator / denominator`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitPoint {
    pub numerator: u64,
    pub denominator: u64,
}

/// Evidence that [`refute_unit_sign`] found the claim violated at this point by the
/// borrowed coefficients.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSignRefutation<'a> {
    claim: UnitSignClaim,
    point: UnitPoint,
    polynomial: &'a [i128],
}

impl<'a> UnitSignRefutation<'a> {
    /// The refuted claim.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim
    }

    /// The point of violation. For `FirstContact` at `1` it shows `p(1) ≠ 0`.
    pub const fn point(&self) -> UnitPoint {
        self.point
    }

    /// The exact coefficient slice that violates the claim.
    pub const fn polynomial(&self) -> &'a [i128] {
        self.polynomial
    }
}

/// A refusal from [`refute_unit_sign`]: no violation was proved.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitRefutationRefusal {
    /// The polynomial has more than `UNIT_SIGN_COEFFICIENTS` coefficients.
    DegreeCap,
    /// The denominator is zero or the point exceeds `1`.
    PointRange,
    /// An exact intermediate of the evaluation left the `Word` range.
    WidthCap,
    /// The value at the point does not violate the claim.
    NoViolation,
}

/// The formal degree of a coefficient slice.
pub(super) const fn formal_degree(len: usize) -> usize {
    if len == 0 { 0 } else { len - 1 }
}

/// The words of the slice padded with zeros, or `None` beyond `N` coefficients.
pub(super) fn load(coefficients: &[i128]) -> Option<Poly> {
    if coefficients.len() > N {
        return None;
    }
    let mut out = [ZERO; N];
    let mut k = 0;
    while k < coefficients.len() {
        out[k] = word_from_i128(coefficients[k]);
        k += 1;
    }
    Some(out)
}

/// The words of a padded coefficient array.
fn widen(coefficients: &[i128; N]) -> Poly {
    let mut out = [ZERO; N];
    let mut k = 0;
    while k < N {
        out[k] = word_from_i128(coefficients[k]);
        k += 1;
    }
    out
}

/// Whether `poly · (low + high u)` fits `N` coefficients.
fn shift_fits(poly: &Poly, high: Word) -> bool {
    word_is_zero(high) || word_is_zero(poly[N - 1])
}

/// `poly · (low + high u) + factor · other`, or `None` on overflow or when `high` and the
/// top coefficient of `poly` are both nonzero.
fn step(poly: &Poly, low: Word, high: Word, factor: Word, other: &Poly) -> Option<Poly> {
    if !shift_fits(poly, high) {
        return None;
    }
    let mut out = [ZERO; N];
    let mut previous = ZERO;
    let mut k = 0;
    while k < N {
        let current = poly[k];
        let Some(shifted) = word_mul(high, previous) else {
            return None;
        };
        let Some(kept) = word_mul(low, current) else {
            return None;
        };
        let Some(added) = word_mul(factor, other[k]) else {
            return None;
        };
        let Some(partial) = word_add(kept, shifted) else {
            return None;
        };
        let Some(sum) = word_add(partial, added) else {
            return None;
        };
        out[k] = sum;
        previous = current;
        k += 1;
    }
    Some(out)
}

/// `left · right` by Horner's rule over `right`, or `None` on overflow or beyond degree
/// `N − 1`.
fn convolve(left: &Poly, right: &Poly) -> Option<Poly> {
    let mut acc = [ZERO; N];
    let mut j = N;
    while j > 0 {
        j -= 1;
        let Some(next) = step(&acc, ZERO, ONE, right[j], left) else {
            return None;
        };
        acc = next;
    }
    Some(acc)
}

/// `poly · (low + high u)^times`.
fn power(poly: &Poly, low: Word, high: Word, times: usize) -> Option<Poly> {
    let zero = [ZERO; N];
    let mut acc = *poly;
    let mut m = 0;
    while m < times {
        let Some(next) = step(&acc, low, high, ZERO, &zero) else {
            return None;
        };
        acc = next;
        m += 1;
    }
    Some(acc)
}

/// `u^α (1 − u)^β s² h`.
fn product(root: &Poly, factor: &Poly, left_order: usize, right_order: usize) -> Option<Poly> {
    let Some(square) = convolve(root, root) else {
        return None;
    };
    let Some(core) = convolve(&square, factor) else {
        return None;
    };
    let Some(right) = power(&core, ONE, MINUS_ONE, right_order) else {
        return None;
    };
    power(&right, ZERO, ONE, left_order)
}

/// The first index where the two polynomials differ.
fn first_difference(left: &Poly, right: &Poly) -> Option<usize> {
    let mut k = 0;
    while k < N {
        if !word_eq(left[k], right[k]) {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// `2^depth`.
pub(super) fn pow2(depth: u32) -> Option<Word> {
    let mut value = ONE;
    let mut d = 0;
    while d < depth {
        let Some(next) = word_mul(value, TWO) else {
            return None;
        };
        value = next;
        d += 1;
    }
    Some(value)
}

/// Coefficients of `G(t) = Σ_j h_j (a + (a + 1) t)^j (2^D (1 + t))^(n − j)`. Their value
/// at `t = v / (1 − v)` is `2^(Dn) h((a + v) / 2^D) / (1 − v)^n`, so they are `C(n, k) b_k`
/// for the Bernstein coefficients `b_k` of `2^(Dn) h` on the leaf.
pub(super) fn leaf_controls(
    factor: &Poly,
    degree: usize,
    index: Word,
    scale: Word,
) -> Option<Poly> {
    let Some(next_index) = word_add(index, ONE) else {
        return None;
    };
    let zero = [ZERO; N];
    let mut power = [ZERO; N];
    power[0] = ONE;
    let mut acc = [ZERO; N];
    acc[0] = factor[degree];
    let mut j = degree;
    while j > 0 {
        j -= 1;
        let Some(next_power) = step(&power, scale, scale, ZERO, &zero) else {
            return None;
        };
        power = next_power;
        let Some(next) = step(&acc, index, next_index, factor[j], &power) else {
            return None;
        };
        acc = next;
    }
    Some(acc)
}

/// The first control that fails the leaf test, checking the first and then the degree-th
/// for positivity, then the others in ascending order for nonnegativity.
pub(super) fn first_bad_control(controls: &Poly, degree: usize) -> Option<usize> {
    if !word_is_positive(controls[0]) {
        return Some(0);
    }
    if !word_is_positive(controls[degree]) {
        return Some(degree);
    }
    let mut k = 1;
    while k < N {
        if word_is_negative(controls[k]) {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Checks that the leaves tile `[0, 1]` in order and that `h` passes the Bernstein test on
/// each. The cursor `numerator / 2^depth` is the right end of the leaves read so far.
fn check_leaves(
    factor: &Poly,
    degree: usize,
    leaves: &[DyadicLeaf],
) -> Result<(), UnitSignRefusal> {
    if leaves.is_empty() || leaves.len() > UNIT_SIGN_MAX_LEAVES {
        return Err(UnitSignRefusal::LeafCount);
    }
    let mut cursor = ZERO;
    let mut cursor_scale = ONE;
    let mut i = 0;
    while i < leaves.len() {
        let leaf = leaves[i];
        let width = UnitSignRefusal::WidthCap {
            stage: UnitSignStage::Leaf { leaf: i },
        };
        if leaf.depth > UNIT_SIGN_MAX_DEPTH {
            return Err(UnitSignRefusal::LeafRange { leaf: i });
        }
        let Some(scale) = pow2(leaf.depth) else {
            return Err(width);
        };
        let index = word_from_u64(leaf.index);
        if !word_lt(index, scale) {
            return Err(UnitSignRefusal::LeafRange { leaf: i });
        }
        let Some(left) = word_mul(index, cursor_scale) else {
            return Err(width);
        };
        let Some(right) = word_mul(cursor, scale) else {
            return Err(width);
        };
        if word_lt(right, left) {
            return Err(UnitSignRefusal::LeafGap { leaf: i });
        }
        if word_lt(left, right) {
            return Err(UnitSignRefusal::LeafOverlap { leaf: i });
        }
        let Some(controls) = leaf_controls(factor, degree, index, scale) else {
            return Err(width);
        };
        if let Some(coefficient) = first_bad_control(&controls, degree) {
            return Err(UnitSignRefusal::LeafSign {
                leaf: i,
                coefficient,
            });
        }
        let Some(next) = word_add(index, ONE) else {
            return Err(width);
        };
        cursor = next;
        cursor_scale = scale;
        i += 1;
    }
    if !word_eq(cursor, cursor_scale) {
        return Err(UnitSignRefusal::ShortCover);
    }
    Ok(())
}

/// Checks the shape the claim requires of the certificate.
fn check_shape(
    claim: UnitSignClaim,
    left_order: usize,
    right_order: usize,
    root: &[i128],
) -> Result<(), UnitSignRefusal> {
    let constant_root = root.len() == 1 && root[0] != 0;
    match claim {
        UnitSignClaim::Nonnegative => Ok(()),
        UnitSignClaim::Positive => {
            if left_order != 0 {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::LeftOrder,
                })
            } else if right_order != 0 {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::RightOrder,
                })
            } else if !constant_root {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::Root,
                })
            } else {
                Ok(())
            }
        }
        UnitSignClaim::FirstContact => {
            if left_order != 0 {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::LeftOrder,
                })
            } else if right_order == 0 {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::RightOrder,
                })
            } else if !constant_root {
                Err(UnitSignRefusal::ClaimShape {
                    shape: UnitSignShape::Root,
                })
            } else {
                Ok(())
            }
        }
    }
}

/// Replays a sign certificate for the polynomial with these ascending coefficients.
///
/// Acceptance means: the certificate has the shape the claim requires, every operand
/// fits `UNIT_SIGN_COEFFICIENTS`, `k > 0`, the identity `k p = u^α (1 − u)^β s² h` holds
/// coefficient by coefficient, the leaves tile `[0, 1]` in increasing order with depth at
/// most `UNIT_SIGN_MAX_DEPTH`, and on each leaf the scaled Bernstein coefficients of `h`
/// (with `n` the formal degree of `h`) are nonnegative with the first and the `n`-th
/// positive. Then `h > 0` on `[0, 1]` and the claim holds.
pub fn verify_unit_sign<'a>(
    claim: UnitSignClaim,
    polynomial: &'a [i128],
    certificate: &UnitSignCertificate,
) -> Result<UnitSignProof<'a>, UnitSignRefusal> {
    let left_order = certificate.left_order;
    let right_order = certificate.right_order;
    if let Err(refusal) = check_shape(claim, left_order, right_order, certificate.root) {
        return Err(refusal);
    }
    let Some(p) = load(polynomial) else {
        return Err(UnitSignRefusal::DegreeCap {
            operand: UnitSignOperand::Polynomial,
        });
    };
    let Some(root) = load(certificate.root) else {
        return Err(UnitSignRefusal::DegreeCap {
            operand: UnitSignOperand::Root,
        });
    };
    let Some(factor) = load(certificate.factor) else {
        return Err(UnitSignRefusal::DegreeCap {
            operand: UnitSignOperand::Factor,
        });
    };
    if certificate.scale == 0 {
        return Err(UnitSignRefusal::ZeroScale);
    }
    let root_degree = formal_degree(certificate.root.len());
    let degree = formal_degree(certificate.factor.len());
    if left_order > UNIT_SIGN_MAX_DEGREE
        || right_order > UNIT_SIGN_MAX_DEGREE
        || left_order + right_order + 2 * root_degree + degree > UNIT_SIGN_MAX_DEGREE
    {
        return Err(UnitSignRefusal::ProductDegreeCap);
    }
    let zero = [ZERO; N];
    let Some(scaled) = step(&p, word_from_u64(certificate.scale), ZERO, ZERO, &zero) else {
        return Err(UnitSignRefusal::WidthCap {
            stage: UnitSignStage::Scaled,
        });
    };
    let Some(certified) = product(&root, &factor, left_order, right_order) else {
        return Err(UnitSignRefusal::WidthCap {
            stage: UnitSignStage::Product,
        });
    };
    if let Some(coefficient) = first_difference(&scaled, &certified) {
        return Err(UnitSignRefusal::Identity { coefficient });
    }
    if let Err(refusal) = check_leaves(&factor, degree, certificate.leaves) {
        return Err(refusal);
    }
    Ok(UnitSignProof { claim, polynomial })
}

/// `Σ_i p_i x^i y^(n − i)` for the formal degree `n`, by Horner's rule.
fn homogeneous_value(poly: &Poly, degree: usize, x: Word, y: Word) -> Option<Word> {
    let mut value = poly[degree];
    let mut weight = ONE;
    let mut j = degree;
    while j > 0 {
        j -= 1;
        let Some(next_weight) = word_mul(weight, y) else {
            return None;
        };
        weight = next_weight;
        let Some(kept) = word_mul(value, x) else {
            return None;
        };
        let Some(added) = word_mul(poly[j], weight) else {
            return None;
        };
        let Some(sum) = word_add(kept, added) else {
            return None;
        };
        value = sum;
    }
    Some(value)
}

/// Proves the claim false at the point, or refuses. With `n` the formal degree, the sign of
/// `Σ_i p_i num^i den^(n − i) = den^n p(x)` decides: `Nonnegative` is violated by a negative
/// value, `Positive` by a nonpositive one, and `FirstContact` by a nonpositive value before
/// `1` or a nonzero value at `1`.
pub fn refute_unit_sign<'a>(
    claim: UnitSignClaim,
    polynomial: &'a [i128],
    point: UnitPoint,
) -> Result<UnitSignRefutation<'a>, UnitRefutationRefusal> {
    let Some(p) = load(polynomial) else {
        return Err(UnitRefutationRefusal::DegreeCap);
    };
    if point.denominator == 0 || point.numerator > point.denominator {
        return Err(UnitRefutationRefusal::PointRange);
    }
    let numerator = word_from_u64(point.numerator);
    let denominator = word_from_u64(point.denominator);
    let degree = formal_degree(polynomial.len());
    let Some(value) = homogeneous_value(&p, degree, numerator, denominator) else {
        return Err(UnitRefutationRefusal::WidthCap);
    };
    if !violates(claim, value, point.numerator < point.denominator) {
        return Err(UnitRefutationRefusal::NoViolation);
    }
    Ok(UnitSignRefutation {
        claim,
        point,
        polynomial,
    })
}

/// Whether `den^n p(x)` violates the claim at a point before `1`, or at `1`.
fn violates(claim: UnitSignClaim, value: Word, before_end: bool) -> bool {
    match claim {
        UnitSignClaim::Nonnegative => word_is_negative(value),
        UnitSignClaim::Positive => !word_is_positive(value),
        UnitSignClaim::FirstContact => {
            if before_end {
                !word_is_positive(value)
            } else {
                !word_is_zero(value)
            }
        }
    }
}

/// The claims a divisor bracket refutes. A root inside `(0, 1)` is consistent with `0 ≤ p`,
/// as for `(2u − 1)²`, so `Nonnegative` has no variant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitBracketClaim {
    /// `0 < p(u)` for every `u` in `[0, 1]`.
    Positive,
    /// `0 < p(u)` for every `u` in `[0, 1)` and `p(1) = 0`.
    FirstContact,
}

impl UnitBracketClaim {
    /// The sign claim of the same name.
    pub const fn claim(self) -> UnitSignClaim {
        match self {
            UnitBracketClaim::Positive => UnitSignClaim::Positive,
            UnitBracketClaim::FirstContact => UnitSignClaim::FirstContact,
        }
    }
}

/// A root of `p` strictly between the ends `a` and `b`: `k p = f g` with `k > 0`,
/// `0 ≤ a < b ≤ 1`, and `f(a)`, `f(b)` nonzero of opposite signs.
///
/// Coefficient slices are ascending, with formal degree as in [`UnitSignCertificate`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSignBracket<'a> {
    /// The positive multiplier `k`.
    pub scale: u64,
    /// The divisor `f`, whose sign changes between the ends.
    pub divisor: &'a [i128],
    /// The cofactor `g`.
    pub cofactor: &'a [i128],
    /// The left end `a`.
    pub low: UnitPoint,
    /// The right end `b`.
    pub high: UnitPoint,
}

/// A polynomial operand of the bracket identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitBracketOperand {
    Polynomial,
    Divisor,
    Cofactor,
}

/// An end of a bracket.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitBracketEnd {
    Low,
    High,
}

/// The bracket computation whose exact intermediate left the `Word` range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitBracketStage {
    /// The cross products of the end comparison.
    Ends,
    /// `k p`.
    Scaled,
    /// `f g`.
    Product,
    /// The homogenized value of `f` at this end.
    Value { end: UnitBracketEnd },
}

/// A refusal from [`refute_unit_sign_bracket`]: no root was proved. The checks run in this
/// order: coefficient caps of `p`, `f`, `g`; zero scale; product degree; the range of `a`,
/// then of `b`; the end comparison (`WidthCap`, then `Order`); `k p` and then `f g`, each
/// refusing with `WidthCap`; the identity; the values at `a` and then `b` (`WidthCap`);
/// their signs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitBracketRefusal {
    /// The operand has more than `UNIT_SIGN_COEFFICIENTS` coefficients.
    DegreeCap { operand: UnitBracketOperand },
    /// The scale `k` is zero.
    ZeroScale,
    /// `deg f + deg g` exceeds `UNIT_SIGN_MAX_DEGREE`.
    ProductDegreeCap,
    /// The end has a zero denominator or exceeds `1`.
    PointRange { end: UnitBracketEnd },
    /// The ends are not in increasing order: `a ≥ b`.
    Order,
    /// An exact intermediate left the `Word` range.
    WidthCap { stage: UnitBracketStage },
    /// `k p` and `f g` first differ at this coefficient.
    Identity { coefficient: usize },
    /// `f(a)` and `f(b)` are not nonzero of opposite signs.
    SameSign,
}

/// Evidence that [`refute_unit_sign_bracket`] found a root of the borrowed coefficients
/// strictly between the two ends, which refutes the claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSignBracketRefutation<'a> {
    claim: UnitBracketClaim,
    low: UnitPoint,
    high: UnitPoint,
    polynomial: &'a [i128],
}

impl<'a> UnitSignBracketRefutation<'a> {
    /// The refuted claim.
    pub const fn claim(&self) -> UnitSignClaim {
        self.claim.claim()
    }

    /// The left end of the bracket.
    pub const fn low(&self) -> UnitPoint {
        self.low
    }

    /// The right end of the bracket.
    pub const fn high(&self) -> UnitPoint {
        self.high
    }

    /// The exact coefficient slice with a root between the ends.
    pub const fn polynomial(&self) -> &'a [i128] {
        self.polynomial
    }
}

/// Whether the point lies in `[0, 1]` with a nonzero denominator.
fn in_unit_interval(point: UnitPoint) -> bool {
    point.denominator != 0 && point.numerator <= point.denominator
}

/// Whether both values are nonzero with opposite signs, decided without their product.
fn opposite_signs(left: Word, right: Word) -> bool {
    if word_is_negative(left) {
        word_is_positive(right)
    } else {
        word_is_positive(left) && word_is_negative(right)
    }
}

/// Proves the claim false by a root of `p` strictly between the ends, or refuses.
///
/// With `n` the formal degree of `f`, the signs of `Σ_i f_i num^i den^(n − i) =
/// den^n f(num / den)` at the two ends must be strict and opposite. Then `f` vanishes in
/// `(a, b)`, and so does `p` by the identity `k p = f g`. Since `b ≤ 1` the root lies
/// before `1`, which refutes `Positive` and `FirstContact` alike.
pub fn refute_unit_sign_bracket<'a>(
    claim: UnitBracketClaim,
    polynomial: &'a [i128],
    bracket: &UnitSignBracket,
) -> Result<UnitSignBracketRefutation<'a>, UnitBracketRefusal> {
    let Some(p) = load(polynomial) else {
        return Err(UnitBracketRefusal::DegreeCap {
            operand: UnitBracketOperand::Polynomial,
        });
    };
    let Some(divisor) = load(bracket.divisor) else {
        return Err(UnitBracketRefusal::DegreeCap {
            operand: UnitBracketOperand::Divisor,
        });
    };
    let Some(cofactor) = load(bracket.cofactor) else {
        return Err(UnitBracketRefusal::DegreeCap {
            operand: UnitBracketOperand::Cofactor,
        });
    };
    if bracket.scale == 0 {
        return Err(UnitBracketRefusal::ZeroScale);
    }
    let degree = formal_degree(bracket.divisor.len());
    if degree + formal_degree(bracket.cofactor.len()) > UNIT_SIGN_MAX_DEGREE {
        return Err(UnitBracketRefusal::ProductDegreeCap);
    }
    let low = bracket.low;
    let high = bracket.high;
    if !in_unit_interval(low) {
        return Err(UnitBracketRefusal::PointRange {
            end: UnitBracketEnd::Low,
        });
    }
    if !in_unit_interval(high) {
        return Err(UnitBracketRefusal::PointRange {
            end: UnitBracketEnd::High,
        });
    }
    let low_numerator = word_from_u64(low.numerator);
    let low_denominator = word_from_u64(low.denominator);
    let high_numerator = word_from_u64(high.numerator);
    let high_denominator = word_from_u64(high.denominator);
    let ends = UnitBracketRefusal::WidthCap {
        stage: UnitBracketStage::Ends,
    };
    let Some(left) = word_mul(low_numerator, high_denominator) else {
        return Err(ends);
    };
    let Some(right) = word_mul(high_numerator, low_denominator) else {
        return Err(ends);
    };
    if !word_lt(left, right) {
        return Err(UnitBracketRefusal::Order);
    }
    let zero = [ZERO; N];
    let Some(scaled) = step(&p, word_from_u64(bracket.scale), ZERO, ZERO, &zero) else {
        return Err(UnitBracketRefusal::WidthCap {
            stage: UnitBracketStage::Scaled,
        });
    };
    let Some(factored) = convolve(&divisor, &cofactor) else {
        return Err(UnitBracketRefusal::WidthCap {
            stage: UnitBracketStage::Product,
        });
    };
    if let Some(coefficient) = first_difference(&scaled, &factored) {
        return Err(UnitBracketRefusal::Identity { coefficient });
    }
    let Some(low_value) = homogeneous_value(&divisor, degree, low_numerator, low_denominator)
    else {
        return Err(UnitBracketRefusal::WidthCap {
            stage: UnitBracketStage::Value {
                end: UnitBracketEnd::Low,
            },
        });
    };
    let Some(high_value) = homogeneous_value(&divisor, degree, high_numerator, high_denominator)
    else {
        return Err(UnitBracketRefusal::WidthCap {
            stage: UnitBracketStage::Value {
                end: UnitBracketEnd::High,
            },
        });
    };
    if !opposite_signs(low_value, high_value) {
        return Err(UnitBracketRefusal::SameSign);
    }
    Ok(UnitSignBracketRefutation {
        claim,
        low,
        high,
        polynomial,
    })
}

/// Most terms in one weighted certificate, above the `4d + 6` squares of the
/// construction at the degree cap.
pub const UNIT_SIGN_MAX_TERMS: usize = 256;

/// The multiplier of a weighted square, nonnegative on `[0, 1]`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitMultiplier {
    /// `1`.
    One,
    /// `u`.
    Left,
    /// `1 − u`.
    Right,
    /// `u (1 − u)`.
    Both,
}

/// The term `weight · multiplier · F²` of a weighted certificate.
///
/// `F` is stored at the kernel's capacity: a slice of terms that each borrow their square
/// does not extract through the pinned Aeneas, whose loops refuse nested borrows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitSquareTerm {
    /// The multiplier.
    pub multiplier: UnitMultiplier,
    /// The weight, nonnegative.
    pub weight: i128,
    /// The ascending coefficients of `F`, zero beyond its degree.
    pub square: [i128; UNIT_SIGN_COEFFICIENTS],
}

impl UnitSquareTerm {
    /// The term whose `F` has these ascending coefficients, or `None` beyond
    /// `UNIT_SIGN_COEFFICIENTS` of them.
    pub fn new(multiplier: UnitMultiplier, weight: i128, square: &[i128]) -> Option<Self> {
        let mut padded = [0; UNIT_SIGN_COEFFICIENTS];
        padded.get_mut(..square.len())?.copy_from_slice(square);
        Some(Self {
            multiplier,
            weight,
            square: padded,
        })
    }
}

/// A certificate `K p = u^α (1 − u)^β S² R` with `R = E + Σ weight · multiplier · F²`,
/// `K > 0`, `S ≠ 0`, `E ≥ 0` and every weight nonnegative, so `R ≥ E` on `[0, 1]`.
///
/// Coefficient slices are ascending, with formal degree as in [`UnitSignCertificate`].
/// Soundness needs no parity rule and no degree cap beyond the word array. The verifier caps
/// the bound `α + β + 2 deg S + max (2 deg F + deg multiplier)`, computed before expansion:
/// cancellation among the terms does not lower it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnitWeightedCertificate<'a> {
    /// The positive multiplier `K`. A full `i128`, unlike [`UnitSignCertificate::scale`]: it
    /// clears the denominators of rational weights and may exceed `u64` while `K p` fits.
    pub scale: i128,
    /// The order `α` of the factor `u`.
    pub left_order: usize,
    /// The order `β` of the factor `1 − u`.
    pub right_order: usize,
    /// The square root `S` of the square factor.
    pub root: &'a [i128],
    /// The offset `E`.
    pub offset: i128,
    /// The weighted squares of `R`, at most `UNIT_SIGN_MAX_TERMS`.
    pub terms: &'a [UnitSquareTerm],
}

/// A coefficient slice of the weighted identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitWeightedOperand {
    Polynomial,
    Root,
}

/// The weighted computation whose exact intermediate left the `Word` range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitWeightedStage {
    /// `K p`.
    Scaled,
    /// The square, weight and multiplier of this term, or its addition to `R`.
    Term { term: usize },
    /// `u^α (1 − u)^β S² R`.
    Product,
}

/// A refusal from [`verify_weighted_unit_sign`], naming the first failed check. The checks
/// run in this order: claim shape; offset; coefficient caps of `p` and `S`; the term count;
/// the weights in term order; scale; product degree; `K p`, each term in order and the
/// product, each refusing with `WidthCap`; the identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitWeightedRefusal {
    /// `α`, `β` or `S` do not fit the claim, as for [`verify_unit_sign`], or, under
    /// `Nonnegative`, `S` is zero with at most `UNIT_SIGN_COEFFICIENTS` coefficients.
    ClaimShape { shape: UnitSignShape },
    /// `E` is negative, or zero for `Positive` and `FirstContact`.
    Offset,
    /// The operand has more than `UNIT_SIGN_COEFFICIENTS` coefficients.
    DegreeCap { operand: UnitWeightedOperand },
    /// There are more than `UNIT_SIGN_MAX_TERMS` terms.
    TermCount,
    /// The weight of this term is negative.
    Weight { term: usize },
    /// The scale `K` is not positive.
    Scale,
    /// `α + β + 2 deg S + deg R` exceeds `UNIT_SIGN_MAX_DEGREE`, with `deg R` bounded before
    /// expansion by the largest `2 deg F` plus the multiplier's degree, even where terms
    /// cancel.
    ProductDegreeCap,
    /// An exact intermediate left the `Word` range.
    WidthCap { stage: UnitWeightedStage },
    /// `K p` and the certified product first differ at this coefficient.
    Identity { coefficient: usize },
}

/// The order `l` of the multiplier `u^l (1 − u)^r`.
fn left_order_of(multiplier: UnitMultiplier) -> usize {
    match multiplier {
        UnitMultiplier::One | UnitMultiplier::Right => 0,
        UnitMultiplier::Left | UnitMultiplier::Both => 1,
    }
}

/// The order `r` of the multiplier `u^l (1 − u)^r`.
fn right_order_of(multiplier: UnitMultiplier) -> usize {
    match multiplier {
        UnitMultiplier::One | UnitMultiplier::Left => 0,
        UnitMultiplier::Right | UnitMultiplier::Both => 1,
    }
}

/// Whether every coefficient is zero, as in an empty slice.
fn is_zero_slice(coefficients: &[i128]) -> bool {
    let mut k = 0;
    while k < coefficients.len() {
        if coefficients[k] != 0 {
            return false;
        }
        k += 1;
    }
    true
}

/// Checks the shape the claim requires of a weighted certificate: that of
/// [`verify_unit_sign`] for `α`, `β`, `S`, with a zero `S` of at most `N` coefficients refused
/// for `Nonnegative` too, then `E ≥ 0`, and `E ≥ 1` for the strict claims. A longer `S` skips
/// the zero scan, which so reads at most `N` words, and meets the checks that follow.
fn check_weighted_shape(
    claim: UnitSignClaim,
    left_order: usize,
    right_order: usize,
    root: &[i128],
    offset: i128,
) -> Result<(), UnitWeightedRefusal> {
    let constant_root = root.len() == 1 && root[0] != 0;
    let (shape, least) = match claim {
        UnitSignClaim::Nonnegative => {
            if root.len() <= N && is_zero_slice(root) {
                (Some(UnitSignShape::Root), 0)
            } else {
                (None, 0)
            }
        }
        UnitSignClaim::Positive => {
            if left_order != 0 {
                (Some(UnitSignShape::LeftOrder), 1)
            } else if right_order != 0 {
                (Some(UnitSignShape::RightOrder), 1)
            } else if !constant_root {
                (Some(UnitSignShape::Root), 1)
            } else {
                (None, 1)
            }
        }
        UnitSignClaim::FirstContact => {
            if left_order != 0 {
                (Some(UnitSignShape::LeftOrder), 1)
            } else if right_order == 0 {
                (Some(UnitSignShape::RightOrder), 1)
            } else if !constant_root {
                (Some(UnitSignShape::Root), 1)
            } else {
                (None, 1)
            }
        }
    };
    if let Some(shape) = shape {
        return Err(UnitWeightedRefusal::ClaimShape { shape });
    }
    if offset < least {
        return Err(UnitWeightedRefusal::Offset);
    }
    Ok(())
}

/// The larger of two degrees.
fn larger(left: usize, right: usize) -> usize {
    if left < right { right } else { left }
}

/// The degree of the polynomial, zero for the zero polynomial.
fn degree_of(poly: &[i128; N]) -> usize {
    let mut degree = 0;
    let mut k = 0;
    while k < N {
        let nonzero = if poly[k] != 0 { k } else { 0 };
        degree = larger(degree, nonzero);
        k += 1;
    }
    degree
}

/// Checks the term count, then each weight's sign in term order, and returns a degree bound
/// of `R`: the largest `2 deg F` plus the multiplier's degree.
fn check_terms(terms: &[UnitSquareTerm]) -> Result<usize, UnitWeightedRefusal> {
    if terms.len() > UNIT_SIGN_MAX_TERMS {
        return Err(UnitWeightedRefusal::TermCount);
    }
    let mut degree = 0;
    let mut i = 0;
    while i < terms.len() {
        let term = terms[i];
        if term.weight < 0 {
            return Err(UnitWeightedRefusal::Weight { term: i });
        }
        let left = left_order_of(term.multiplier);
        let right = right_order_of(term.multiplier);
        degree = larger(degree, 2 * degree_of(&term.square) + left + right);
        i += 1;
    }
    Ok(degree)
}

/// `R = E + Σ weight · u^l (1 − u)^r · F²` in term order, or the index of the term whose
/// arithmetic left the range. Each term is the landed product with root `F` and the constant
/// factor `weight`.
fn weighted_core(offset: i128, terms: &[UnitSquareTerm]) -> Result<Poly, usize> {
    let mut sum = [ZERO; N];
    sum[0] = word_from_i128(offset);
    let mut i = 0;
    while i < terms.len() {
        let term = terms[i];
        let mut weight = [ZERO; N];
        weight[0] = word_from_i128(term.weight);
        let left = left_order_of(term.multiplier);
        let right = right_order_of(term.multiplier);
        let Some(value) = product(&widen(&term.square), &weight, left, right) else {
            return Err(i);
        };
        let Some(next) = step(&sum, ONE, ZERO, ONE, &value) else {
            return Err(i);
        };
        sum = next;
        i += 1;
    }
    Ok(sum)
}

/// Replays a weighted-square certificate for the polynomial with these ascending
/// coefficients.
///
/// Acceptance means: the shape fits the claim (`α`, `β`, `S` as for [`verify_unit_sign`],
/// `S ≠ 0`, `E ≥ 0`, and `E > 0` for the strict claims), every operand fits
/// `UNIT_SIGN_COEFFICIENTS`, there are at most `UNIT_SIGN_MAX_TERMS` terms with nonnegative
/// weights, `K > 0`, and `K p = u^α (1 − u)^β S² R` holds coefficient by coefficient. Every
/// multiplier is nonnegative on `[0, 1]`, so `R ≥ E` there and the claim holds. The proof
/// token is the one [`verify_unit_sign`] returns: it names the claim and the slice, not the
/// evidence form.
pub fn verify_weighted_unit_sign<'a>(
    claim: UnitSignClaim,
    polynomial: &'a [i128],
    certificate: &UnitWeightedCertificate,
) -> Result<UnitSignProof<'a>, UnitWeightedRefusal> {
    let left_order = certificate.left_order;
    let right_order = certificate.right_order;
    if let Err(refusal) = check_weighted_shape(
        claim,
        left_order,
        right_order,
        certificate.root,
        certificate.offset,
    ) {
        return Err(refusal);
    }
    let Some(p) = load(polynomial) else {
        return Err(UnitWeightedRefusal::DegreeCap {
            operand: UnitWeightedOperand::Polynomial,
        });
    };
    let Some(root) = load(certificate.root) else {
        return Err(UnitWeightedRefusal::DegreeCap {
            operand: UnitWeightedOperand::Root,
        });
    };
    let core_degree = match check_terms(certificate.terms) {
        Ok(degree) => degree,
        Err(refusal) => return Err(refusal),
    };
    if certificate.scale <= 0 {
        return Err(UnitWeightedRefusal::Scale);
    }
    let root_degree = formal_degree(certificate.root.len());
    if left_order > UNIT_SIGN_MAX_DEGREE
        || right_order > UNIT_SIGN_MAX_DEGREE
        || left_order + right_order + 2 * root_degree + core_degree > UNIT_SIGN_MAX_DEGREE
    {
        return Err(UnitWeightedRefusal::ProductDegreeCap);
    }
    let zero = [ZERO; N];
    let Some(scaled) = step(&p, word_from_i128(certificate.scale), ZERO, ZERO, &zero) else {
        return Err(UnitWeightedRefusal::WidthCap {
            stage: UnitWeightedStage::Scaled,
        });
    };
    let sum = match weighted_core(certificate.offset, certificate.terms) {
        Ok(sum) => sum,
        Err(term) => {
            return Err(UnitWeightedRefusal::WidthCap {
                stage: UnitWeightedStage::Term { term },
            });
        }
    };
    let Some(certified) = product(&root, &sum, left_order, right_order) else {
        return Err(UnitWeightedRefusal::WidthCap {
            stage: UnitWeightedStage::Product,
        });
    };
    if let Some(coefficient) = first_difference(&scaled, &certified) {
        return Err(UnitWeightedRefusal::Identity { coefficient });
    }
    Ok(UnitSignProof { claim, polynomial })
}

#[cfg(test)]
impl Word {
    /// The sign and the little-endian limbs.
    pub(super) const fn parts(self) -> (bool, [u64; LIMBS]) {
        (self.negative, self.limbs)
    }
}

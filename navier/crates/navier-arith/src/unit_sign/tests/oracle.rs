//! The 128-bit sign kernel as landed before the wide word (`c5263fd1`), kept as a test oracle.
//!
//! Its algorithm is the kernel's over `Word = i128`, with `?` for the early returns the capture
//! spells out; it reads the kernel's public types and returns `Ok(())` where the kernel returns a
//! token. The differential tests check that the wide word changes no verdict except width
//! refusals.

use crate::unit_sign::{
    DyadicLeaf, UNIT_SIGN_COEFFICIENTS, UNIT_SIGN_MAX_DEGREE, UNIT_SIGN_MAX_DEPTH,
    UNIT_SIGN_MAX_LEAVES, UNIT_SIGN_MAX_TERMS, UnitBracketClaim, UnitBracketEnd,
    UnitBracketOperand, UnitBracketRefusal, UnitBracketStage, UnitMultiplier, UnitPoint,
    UnitRefutationRefusal, UnitSignBracket, UnitSignCertificate, UnitSignClaim, UnitSignOperand,
    UnitSignRefusal, UnitSignShape, UnitSignStage, UnitSquareTerm, UnitWeightedCertificate,
    UnitWeightedOperand, UnitWeightedRefusal, UnitWeightedStage,
};

const N: usize = UNIT_SIGN_COEFFICIENTS;

/// The landed scalar.
type Word = i128;

fn word_add(left: Word, right: Word) -> Option<Word> {
    left.checked_add(right)
}

fn word_mul(left: Word, right: Word) -> Option<Word> {
    left.checked_mul(right)
}

/// Ascending coefficients, zero beyond the formal degree.
type Poly = [Word; N];

/// The formal degree of a coefficient slice.
const fn formal_degree(len: usize) -> usize {
    if len == 0 { 0 } else { len - 1 }
}

/// The slice padded with zeros, or `None` beyond `N` coefficients.
fn load(coefficients: &[Word]) -> Option<Poly> {
    if coefficients.len() > N {
        return None;
    }
    let mut out = [0; N];
    let mut k = 0;
    while k < coefficients.len() {
        out[k] = coefficients[k];
        k += 1;
    }
    Some(out)
}

/// Whether `poly · (low + high u)` fits `N` coefficients.
fn shift_fits(poly: &Poly, high: Word) -> bool {
    high == 0 || poly[N - 1] == 0
}

/// `poly · (low + high u) + factor · other`, or `None` on overflow or when `high` and the
/// top coefficient of `poly` are both nonzero.
fn step(poly: &Poly, low: Word, high: Word, factor: Word, other: &Poly) -> Option<Poly> {
    if !shift_fits(poly, high) {
        return None;
    }
    let mut out = [0; N];
    let mut previous = 0;
    let mut k = 0;
    while k < N {
        let current = poly[k];
        let shifted = word_mul(high, previous)?;
        let kept = word_mul(low, current)?;
        let added = word_mul(factor, other[k])?;
        let partial = word_add(kept, shifted)?;
        let sum = word_add(partial, added)?;
        out[k] = sum;
        previous = current;
        k += 1;
    }
    Some(out)
}

/// `left · right` by Horner's rule over `right`, or `None` on overflow or beyond degree
/// `N − 1`.
fn convolve(left: &Poly, right: &Poly) -> Option<Poly> {
    let mut acc = [0; N];
    let mut j = N;
    while j > 0 {
        j -= 1;
        let next = step(&acc, 0, 1, right[j], left)?;
        acc = next;
    }
    Some(acc)
}

/// `poly · (low + high u)^times`.
fn power(poly: &Poly, low: Word, high: Word, times: usize) -> Option<Poly> {
    let zero = [0; N];
    let mut acc = *poly;
    let mut m = 0;
    while m < times {
        let next = step(&acc, low, high, 0, &zero)?;
        acc = next;
        m += 1;
    }
    Some(acc)
}

/// `u^α (1 − u)^β s² h`.
fn product(root: &Poly, factor: &Poly, left_order: usize, right_order: usize) -> Option<Poly> {
    let square = convolve(root, root)?;
    let core = convolve(&square, factor)?;
    let right = power(&core, 1, -1, right_order)?;
    power(&right, 0, 1, left_order)
}

/// The first index where the two polynomials differ.
fn first_difference(left: &Poly, right: &Poly) -> Option<usize> {
    let mut k = 0;
    while k < N {
        if left[k] != right[k] {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// `2^depth`.
fn pow2(depth: u32) -> Option<Word> {
    let mut value: Word = 1;
    let mut d = 0;
    while d < depth {
        let next = word_mul(value, 2)?;
        value = next;
        d += 1;
    }
    Some(value)
}

/// Coefficients of `G(t) = Σ_j h_j (a + (a + 1) t)^j (2^D (1 + t))^(n − j)`. Their value
/// at `t = v / (1 − v)` is `2^(Dn) h((a + v) / 2^D) / (1 − v)^n`, so they are `C(n, k) b_k`
/// for the Bernstein coefficients `b_k` of `2^(Dn) h` on the leaf.
fn leaf_controls(factor: &Poly, degree: usize, index: Word, scale: Word) -> Option<Poly> {
    let next_index = word_add(index, 1)?;
    let zero = [0; N];
    let mut power = [0; N];
    power[0] = 1;
    let mut acc = [0; N];
    acc[0] = factor[degree];
    let mut j = degree;
    while j > 0 {
        j -= 1;
        let next_power = step(&power, scale, scale, 0, &zero)?;
        power = next_power;
        let next = step(&acc, index, next_index, factor[j], &power)?;
        acc = next;
    }
    Some(acc)
}

/// The first control that fails the leaf test, checking the first and then the degree-th
/// for positivity, then the others in ascending order for nonnegativity.
fn first_bad_control(controls: &Poly, degree: usize) -> Option<usize> {
    if controls[0] <= 0 {
        return Some(0);
    }
    if controls[degree] <= 0 {
        return Some(degree);
    }
    let mut k = 1;
    while k < N {
        if controls[k] < 0 {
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
    let mut cursor: Word = 0;
    let mut cursor_scale: Word = 1;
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
        let index = leaf.index as Word;
        if index >= scale {
            return Err(UnitSignRefusal::LeafRange { leaf: i });
        }
        let Some(left) = word_mul(index, cursor_scale) else {
            return Err(width);
        };
        let Some(right) = word_mul(cursor, scale) else {
            return Err(width);
        };
        if left > right {
            return Err(UnitSignRefusal::LeafGap { leaf: i });
        }
        if left < right {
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
        let Some(next) = word_add(index, 1) else {
            return Err(width);
        };
        cursor = next;
        cursor_scale = scale;
        i += 1;
    }
    if cursor != cursor_scale {
        return Err(UnitSignRefusal::ShortCover);
    }
    Ok(())
}

/// Checks the shape the claim requires of the certificate.
fn check_shape(
    claim: UnitSignClaim,
    left_order: usize,
    right_order: usize,
    root: &[Word],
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
pub(super) fn verify_unit_sign(
    claim: UnitSignClaim,
    polynomial: &[i128],
    certificate: &UnitSignCertificate,
) -> Result<(), UnitSignRefusal> {
    let left_order = certificate.left_order;
    let right_order = certificate.right_order;
    check_shape(claim, left_order, right_order, certificate.root)?;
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
    let zero = [0; N];
    let Some(scaled) = step(&p, certificate.scale as Word, 0, 0, &zero) else {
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
    check_leaves(&factor, degree, certificate.leaves)?;
    Ok(())
}

/// `Σ_i p_i x^i y^(n − i)` for the formal degree `n`, by Horner's rule.
fn homogeneous_value(poly: &Poly, degree: usize, x: Word, y: Word) -> Option<Word> {
    let mut value = poly[degree];
    let mut weight: Word = 1;
    let mut j = degree;
    while j > 0 {
        j -= 1;
        let next_weight = word_mul(weight, y)?;
        weight = next_weight;
        let kept = word_mul(value, x)?;
        let added = word_mul(poly[j], weight)?;
        let sum = word_add(kept, added)?;
        value = sum;
    }
    Some(value)
}

/// Proves the claim false at the point, or refuses. With `n` the formal degree, the sign of
/// `Σ_i p_i num^i den^(n − i) = den^n p(x)` decides: `Nonnegative` is violated by a negative
/// value, `Positive` by a nonpositive one, and `FirstContact` by a nonpositive value before
/// `1` or a nonzero value at `1`.
pub(super) fn refute_unit_sign(
    claim: UnitSignClaim,
    polynomial: &[i128],
    point: UnitPoint,
) -> Result<(), UnitRefutationRefusal> {
    let Some(p) = load(polynomial) else {
        return Err(UnitRefutationRefusal::DegreeCap);
    };
    if point.denominator == 0 || point.numerator > point.denominator {
        return Err(UnitRefutationRefusal::PointRange);
    }
    let numerator = point.numerator as Word;
    let denominator = point.denominator as Word;
    let degree = formal_degree(polynomial.len());
    let Some(value) = homogeneous_value(&p, degree, numerator, denominator) else {
        return Err(UnitRefutationRefusal::WidthCap);
    };
    if !violates(claim, value, numerator < denominator) {
        return Err(UnitRefutationRefusal::NoViolation);
    }
    Ok(())
}

/// Whether `den^n p(x)` violates the claim at a point before `1`, or at `1`.
fn violates(claim: UnitSignClaim, value: Word, before_end: bool) -> bool {
    match claim {
        UnitSignClaim::Nonnegative => value < 0,
        UnitSignClaim::Positive => value <= 0,
        UnitSignClaim::FirstContact => {
            if before_end {
                value <= 0
            } else {
                value != 0
            }
        }
    }
}

/// Whether the point lies in `[0, 1]` with a nonzero denominator.
fn in_unit_interval(point: UnitPoint) -> bool {
    point.denominator != 0 && point.numerator <= point.denominator
}

/// Whether both values are nonzero with opposite signs, decided without their product.
fn opposite_signs(left: Word, right: Word) -> bool {
    if left < 0 {
        right > 0
    } else {
        left > 0 && right < 0
    }
}

/// Proves the claim false by a root of `p` strictly between the ends, or refuses.
///
/// With `n` the formal degree of `f`, the signs of `Σ_i f_i num^i den^(n − i) =
/// den^n f(num / den)` at the two ends must be strict and opposite. Then `f` vanishes in
/// `(a, b)`, and so does `p` by the identity `k p = f g`. Since `b ≤ 1` the root lies
/// before `1`, which refutes `Positive` and `FirstContact` alike.
pub(super) fn refute_unit_sign_bracket(
    _claim: UnitBracketClaim,
    polynomial: &[i128],
    bracket: &UnitSignBracket,
) -> Result<(), UnitBracketRefusal> {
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
    let low_numerator = low.numerator as Word;
    let low_denominator = low.denominator as Word;
    let high_numerator = high.numerator as Word;
    let high_denominator = high.denominator as Word;
    let ends = UnitBracketRefusal::WidthCap {
        stage: UnitBracketStage::Ends,
    };
    let Some(left) = word_mul(low_numerator, high_denominator) else {
        return Err(ends);
    };
    let Some(right) = word_mul(high_numerator, low_denominator) else {
        return Err(ends);
    };
    if left >= right {
        return Err(UnitBracketRefusal::Order);
    }
    let zero = [0; N];
    let Some(scaled) = step(&p, bracket.scale as Word, 0, 0, &zero) else {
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
    Ok(())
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
fn is_zero_slice(coefficients: &[Word]) -> bool {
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
    root: &[Word],
    offset: Word,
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
fn degree_of(poly: &Poly) -> usize {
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
fn weighted_core(offset: Word, terms: &[UnitSquareTerm]) -> Result<Poly, usize> {
    let mut sum = [0; N];
    sum[0] = offset;
    let mut i = 0;
    while i < terms.len() {
        let term = terms[i];
        let mut weight = [0; N];
        weight[0] = term.weight;
        let left = left_order_of(term.multiplier);
        let right = right_order_of(term.multiplier);
        let Some(value) = product(&term.square, &weight, left, right) else {
            return Err(i);
        };
        let Some(next) = step(&sum, 1, 0, 1, &value) else {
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
pub(super) fn verify_weighted_unit_sign(
    claim: UnitSignClaim,
    polynomial: &[i128],
    certificate: &UnitWeightedCertificate,
) -> Result<(), UnitWeightedRefusal> {
    let left_order = certificate.left_order;
    let right_order = certificate.right_order;
    check_weighted_shape(
        claim,
        left_order,
        right_order,
        certificate.root,
        certificate.offset,
    )?;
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
    let core_degree = check_terms(certificate.terms)?;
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
    let zero = [0; N];
    let Some(scaled) = step(&p, certificate.scale, 0, 0, &zero) else {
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
    Ok(())
}

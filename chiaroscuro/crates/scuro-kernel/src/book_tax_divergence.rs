//! Book-vs-tax income divergence and intangible/goodwill padding audit
//! (Graham and Dodd, *Security Analysis*, Ch. 33, pp. 435-441: Park and
//! Tilford 1925-1930 federal tax check and goodwill write-up padding, and
//! United Cigar Stores 1924-1927 leasehold appraisal appreciation).

use alloc::vec::Vec;

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::debt_discount::combine_wide_int_and_ratio;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RADIX_64, RatioOrdering, SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256,
    add_u256_u128, cmp_u256, div_rem_u256_by_u128, gcd_u128, mul_u128_wide,
    non_negative_i128_to_u128, sub_u256_to_u128,
};

/// Maximum number of reporting periods in one book-vs-tax divergence audit.
pub const MAX_BOOK_TAX_PERIODS: usize = 32;

/// One reporting period in a Ch. 33 book-vs-tax income cross-check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelBookTaxPeriod {
    /// Pre-tax income reported to stockholders in the published income account.
    pub reported_pretax_income: i128,
    /// Current statutory/federal income tax accrued for the period (non-negative).
    pub current_tax_accrued: u128,
    /// Numerator of the applicable statutory tax rate (`0 < num <= den`).
    pub statutory_tax_rate_num: u128,
    /// Denominator of the applicable statutory tax rate (`den > 0`).
    pub statutory_tax_rate_den: u128,
    /// Untaxed intangible/goodwill write-up or appraisal appreciation booked
    /// into reported income or deducted from operating expenses (Park and
    /// Tilford, United Cigar Stores).
    pub intangible_writeup_padding: u128,
    /// Operating or special charges routed directly to surplus bypassing the
    /// published income account (Park and Tilford 1930).
    pub direct_surplus_charges: u128,
}

/// Output of [`evaluate_book_tax_divergence`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelBookTaxAudit {
    /// Number of periods evaluated (`1..=MAX_BOOK_TAX_PERIODS`).
    pub period_count: usize,
    /// Cumulative pre-tax income reported to stockholders.
    pub total_reported_pretax_income: i128,
    /// Cumulative current statutory income tax accrued.
    pub total_current_tax_accrued: u128,
    /// Cumulative intangible/goodwill write-up or appraisal padding.
    pub total_intangible_padding: u128,
    /// Cumulative direct-to-surplus charges bypassing the income account.
    pub total_direct_surplus_charges: u128,
    /// Cumulative taxable income implied by accrued current taxes
    /// (`sum_k (current_tax_accrued_k * den_k / num_k)`), reduced.
    pub total_implied_taxable_income: RationalU128,
    /// Cumulative book-minus-tax pre-tax divergence
    /// (`total_reported_pretax_income - total_implied_taxable_income`), reduced.
    pub book_minus_tax_divergence: RationalI128,
    /// Residual book-minus-tax divergence after stripping identified intangible
    /// padding (`book_minus_tax_divergence - total_intangible_padding`), reduced.
    pub unexplained_book_tax_gap: RationalI128,
    /// Park and Tilford corrected pre-tax income
    /// (`total_reported_pretax_income - total_intangible_padding - total_direct_surplus_charges`).
    pub adjusted_pretax_income: i128,
    /// Apparent effective tax rate (`total_current_tax_accrued / total_reported_pretax_income`)
    /// when `total_reported_pretax_income > 0`, reduced.
    pub effective_tax_rate: Option<RationalU128>,
    /// Adjusted effective tax rate (`total_current_tax_accrued / adjusted_pretax_income`)
    /// when `adjusted_pretax_income > 0`, reduced.
    pub adjusted_effective_tax_rate: Option<RationalU128>,
    /// Number of periods where `reported_pretax_income > implied_taxable_income`.
    pub book_exceeds_tax_period_count: usize,
    /// Number of periods with positive intangible padding or direct surplus charges.
    pub padded_period_count: usize,
    /// True iff `total_intangible_padding > 0 || total_direct_surplus_charges > 0`.
    pub has_padding_or_surplus_artifice: bool,
}

/// Validation or arithmetic failure in [`evaluate_book_tax_divergence`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BookTaxKernelError {
    EmptyPeriods,
    TooManyPeriods,
    InvalidTaxRate,
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct BookTaxAcc {
    reported_acc: SignedAcc256,
    total_tax: u128,
    total_padding: u128,
    total_surplus_charges: u128,
    implied_int_pos: U256,
    book_exceeds_tax_count: usize,
    padded_count: usize,
}

// --- Exact little-endian base-2^64 unsigned multi-precision helpers ---
// Each limb lies in `0..RADIX_64`. Bounded by `MAX_BOOK_TAX_PERIODS = 32`,
// so intermediate denominators hold at most 65 limbs (`<= 2^4096`) and every
// cross-denominator cancellation completes before narrowing to `u128`.

fn limb_at(a: &[u128], idx: usize) -> u128 {
    if idx < a.len() { a[idx] } else { 0 }
}

fn big_cmp(a: &[u128], b: &[u128]) -> RatioOrdering {
    let mut i = if a.len() > b.len() { a.len() } else { b.len() };
    while i > 0 {
        i -= 1;
        let la = limb_at(a, i);
        let lb = limb_at(b, i);
        if la < lb {
            return RatioOrdering::Less;
        }
        if la > lb {
            return RatioOrdering::Greater;
        }
    }
    RatioOrdering::Equal
}

fn big_add(a: &[u128], b: &[u128]) -> Vec<u128> {
    let max_len = if a.len() > b.len() { a.len() } else { b.len() };
    let mut out: Vec<u128> = Vec::new();
    let mut carry: u128 = 0;
    let mut i: usize = 0;
    while i < max_len {
        let sum = limb_at(a, i) + limb_at(b, i) + carry;
        out.push(sum % RADIX_64);
        carry = sum / RADIX_64;
        i += 1;
    }
    if carry > 0 {
        out.push(carry);
    }
    out
}

/// Exact subtraction `a - b` when `a >= b`.
fn big_sub_ge(a: &[u128], b: &[u128]) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::new();
    let mut borrow: u128 = 0;
    let mut i: usize = 0;
    while i < a.len() {
        let la = a[i];
        let sub = limb_at(b, i) + borrow;
        if la >= sub {
            out.push(la - sub);
            borrow = 0;
        } else {
            out.push((RADIX_64 + la) - sub);
            borrow = 1;
        }
        i += 1;
    }
    out
}

/// Multiply a base-`2^64` limb slice by a single 64-bit factor (`f < RADIX_64`),
/// optionally shifting left by one `2^64` limb.
fn big_mul_limb(a: &[u128], f: u128, shift_one: bool) -> Vec<u128> {
    if f == 0 {
        return Vec::new();
    }
    let mut out: Vec<u128> = Vec::new();
    if shift_one {
        out.push(0);
    }
    let mut carry: u128 = 0;
    let mut i: usize = 0;
    while i < a.len() {
        let prod = a[i] * f + carry;
        out.push(prod % RADIX_64);
        carry = prod / RADIX_64;
        i += 1;
    }
    if carry > 0 {
        out.push(carry);
    }
    out
}

/// Multiply a base-`2^64` limb slice by an arbitrary `u128`.
fn big_mul_u128(a: &[u128], factor: u128) -> Vec<u128> {
    let f_lo = factor % RADIX_64;
    let f_hi = factor / RADIX_64;
    let lo_part = big_mul_limb(a, f_lo, false);
    if f_hi == 0 {
        lo_part
    } else {
        let hi_part = big_mul_limb(a, f_hi, true);
        big_add(&lo_part, &hi_part)
    }
}

fn big_reverse_limbs(rev: &[u128]) -> Vec<u128> {
    let mut out: Vec<u128> = Vec::new();
    let mut idx = rev.len();
    while idx > 0 {
        idx -= 1;
        out.push(rev[idx]);
    }
    out
}

/// Exact division of a base-`2^64` limb slice by a positive `u128`, returning
/// `(quotient_limbs, remainder)` with `remainder < d`.
#[allow(clippy::question_mark)]
fn big_div_rem_u128(limbs: &[u128], divisor: u128) -> Option<(Vec<u128>, u128)> {
    if divisor == 0 {
        return None;
    }
    let mut rev_q: Vec<u128> = Vec::new();
    let mut rem: u128 = 0;
    let mut idx = limbs.len();
    while idx > 0 {
        idx -= 1;
        let hi = rem / RADIX_64;
        let lo = (rem % RADIX_64) * RADIX_64 + limbs[idx];
        let Some((q_wide, next_rem)) = div_rem_u256_by_u128(U256 { hi, lo }, divisor) else {
            return None;
        };
        rev_q.push(q_wide.lo);
        rem = next_rem;
    }
    Some((big_reverse_limbs(&rev_q), rem))
}

/// Narrow a base-`2^64` limb slice to `u128` iff all limbs at index `>= 2` are zero.
fn big_to_u128(a: &[u128]) -> Option<u128> {
    let mut i: usize = 2;
    while i < a.len() {
        if a[i] != 0 {
            return None;
        }
        i += 1;
    }
    Some(limb_at(a, 1) * RADIX_64 + limb_at(a, 0))
}

#[allow(clippy::question_mark)]
fn signed_acc_mag(acc: SignedAcc256) -> Option<(u128, bool)> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Equal => Some((0, false)),
        RatioOrdering::Greater => {
            let Some(mag) = sub_u256_to_u128(acc.pos, acc.neg) else {
                return None;
            };
            Some((mag, false))
        }
        RatioOrdering::Less => {
            let Some(mag) = sub_u256_to_u128(acc.neg, acc.pos) else {
                return None;
            };
            Some((mag, true))
        }
    }
}

fn validate_tax_rates(periods: &[KernelBookTaxPeriod]) -> Result<(), BookTaxKernelError> {
    let mut i: usize = 0;
    while i < periods.len() {
        let p = periods[i];
        if p.statutory_tax_rate_num == 0
            || p.statutory_tax_rate_den == 0
            || p.statutory_tax_rate_num > p.statutory_tax_rate_den
        {
            return Err(BookTaxKernelError::InvalidTaxRate);
        }
        i += 1;
    }
    Ok(())
}

fn period_book_exceeds_tax(p: KernelBookTaxPeriod) -> bool {
    let Some(rp_u) = non_negative_i128_to_u128(p.reported_pretax_income) else {
        return false;
    };
    let lhs = mul_u128_wide(rp_u, p.statutory_tax_rate_num);
    let rhs = mul_u128_wide(p.current_tax_accrued, p.statutory_tax_rate_den);
    matches!(cmp_u256(lhs, rhs), RatioOrdering::Greater)
}

pub(crate) struct ExactFracAcc {
    pub(crate) num: Vec<u128>,
    pub(crate) den: Vec<u128>,
    pub(crate) den_factors: Vec<u128>,
}

/// Add a proper fraction `rem / n2` (`0 < rem < n2`) into `frac` without
/// narrowing the running denominator, recording `d_step = n2 / gcd(den, n2)`
/// so exact full cancellation can later divide out every common prime power.
#[allow(clippy::question_mark)]
pub(crate) fn add_proper_frac_exact(
    frac: &mut ExactFracAcc,
    rem: u128,
    n2: u128,
) -> Result<(), BookTaxKernelError> {
    if rem == 0 {
        return Ok(());
    }
    let Some((_, den_mod)) = big_div_rem_u128(&frac.den, n2) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let g = gcd_u128(n2, den_mod);
    let d_step = n2 / g;
    let Some((den_div_g, _)) = big_div_rem_u128(&frac.den, g) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let term1 = big_mul_u128(&frac.num, d_step);
    let term2 = big_mul_u128(&den_div_g, rem);
    frac.num = big_add(&term1, &term2);
    frac.den = big_mul_u128(&frac.den, d_step);
    if d_step > 1 {
        frac.den_factors.push(d_step);
    }
    Ok(())
}

#[allow(clippy::question_mark)]
fn extract_whole_carries(
    mut num: Vec<u128>,
    den: &[u128],
    mut int_pos: U256,
) -> Result<(Vec<u128>, U256), BookTaxKernelError> {
    while !matches!(big_cmp(&num, den), RatioOrdering::Less) {
        num = big_sub_ge(&num, den);
        let Some(next_int) = add_u256_u128(int_pos, 1) else {
            return Err(BookTaxKernelError::Overflow);
        };
        int_pos = next_int;
    }
    Ok((num, int_pos))
}

#[allow(clippy::question_mark)]
fn reduce_exact_frac_by_factors(
    mut num: Vec<u128>,
    mut den: Vec<u128>,
    factors: &[u128],
) -> Result<(Vec<u128>, Vec<u128>), BookTaxKernelError> {
    // Because `den == prod(factors)`, dividing out `gcd(num, s)` for each
    // factor `s` removes `min(v_p(num), v_p(den))` for every prime `p`,
    // leaving `gcd(num, den) == 1` exactly.
    let mut i: usize = 0;
    while i < factors.len() {
        let s = factors[i];
        let Some((_, num_mod)) = big_div_rem_u128(&num, s) else {
            return Err(BookTaxKernelError::Overflow);
        };
        let g = gcd_u128(s, num_mod);
        if g > 1 {
            let Some((next_num, _)) = big_div_rem_u128(&num, g) else {
                return Err(BookTaxKernelError::Overflow);
            };
            let Some((next_den, _)) = big_div_rem_u128(&den, g) else {
                return Err(BookTaxKernelError::Overflow);
            };
            num = next_num;
            den = next_den;
        }
        i += 1;
    }
    Ok((num, den))
}

/// Extract whole-unit carries (`< periods.len()`) into `int_pos`, cancel every
/// shared factor in `frac.den_factors` so `gcd(num, den) = 1` unconditionally,
/// and narrow the exact reduced proper fraction to `(u128, u128)`.
#[allow(clippy::question_mark)]
pub(crate) fn finalize_exact_frac(
    frac: ExactFracAcc,
    int_pos: U256,
) -> Result<(U256, u128, u128), BookTaxKernelError> {
    let (carried_num, next_int) = extract_whole_carries(frac.num, &frac.den, int_pos)?;
    let (red_num, red_den) =
        reduce_exact_frac_by_factors(carried_num, frac.den, &frac.den_factors)?;
    let Some(final_num) = big_to_u128(&red_num) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(final_den) = big_to_u128(&red_den) else {
        return Err(BookTaxKernelError::Overflow);
    };
    Ok((next_int, final_num, final_den))
}

#[allow(clippy::question_mark)]
fn step_book_tax_period(
    acc: BookTaxAcc,
    frac: &mut ExactFracAcc,
    p: KernelBookTaxPeriod,
) -> Result<BookTaxAcc, BookTaxKernelError> {
    let Some(reported_acc) = acc_add_i128(acc.reported_acc, p.reported_pretax_income) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(total_tax) = acc.total_tax.checked_add(p.current_tax_accrued) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(total_padding) = acc.total_padding.checked_add(p.intangible_writeup_padding) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(total_surplus_charges) = acc
        .total_surplus_charges
        .checked_add(p.direct_surplus_charges)
    else {
        return Err(BookTaxKernelError::Overflow);
    };

    // Double-GCD pre-reduction followed by exact 256-bit product division.
    let g1 = gcd_u128(p.current_tax_accrued, p.statutory_tax_rate_num);
    let t1 = p.current_tax_accrued / g1;
    let n1 = p.statutory_tax_rate_num / g1;
    let g2 = gcd_u128(p.statutory_tax_rate_den, n1);
    let d1 = p.statutory_tax_rate_den / g2;
    let n2 = n1 / g2;

    let prod_wide = mul_u128_wide(t1, d1);
    let Some((q_wide, rem)) = div_rem_u256_by_u128(prod_wide, n2) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(implied_int_pos) = add_u256(acc.implied_int_pos, q_wide) else {
        return Err(BookTaxKernelError::Overflow);
    };
    add_proper_frac_exact(frac, rem, n2)?;

    let book_exceeds_tax_count = if period_book_exceeds_tax(p) {
        acc.book_exceeds_tax_count + 1
    } else {
        acc.book_exceeds_tax_count
    };
    let padded_count = if p.intangible_writeup_padding > 0 || p.direct_surplus_charges > 0 {
        acc.padded_count + 1
    } else {
        acc.padded_count
    };

    Ok(BookTaxAcc {
        reported_acc,
        total_tax,
        total_padding,
        total_surplus_charges,
        implied_int_pos,
        book_exceeds_tax_count,
        padded_count,
    })
}

#[allow(clippy::vec_init_then_push)] // Avoid `vec![1]` boxed-slice macro for Charon/Aeneas extraction.
fn accumulate_book_tax_periods(
    periods: &[KernelBookTaxPeriod],
) -> Result<(BookTaxAcc, u128, u128), BookTaxKernelError> {
    let mut acc = BookTaxAcc {
        reported_acc: SignedAcc256::ZERO,
        total_tax: 0,
        total_padding: 0,
        total_surplus_charges: 0,
        implied_int_pos: U256 { hi: 0, lo: 0 },
        book_exceeds_tax_count: 0,
        padded_count: 0,
    };
    let mut init_den: Vec<u128> = Vec::new();
    init_den.push(1);
    let mut frac = ExactFracAcc {
        num: Vec::new(),
        den: init_den,
        den_factors: Vec::new(),
    };
    let mut i: usize = 0;
    while i < periods.len() {
        acc = step_book_tax_period(acc, &mut frac, periods[i])?;
        i += 1;
    }
    let (final_int, frac_num, frac_den) = finalize_exact_frac(frac, acc.implied_int_pos)?;
    acc.implied_int_pos = final_int;
    Ok((acc, frac_num, frac_den))
}

#[allow(clippy::question_mark)]
fn optional_tax_rate(
    total_tax: u128,
    pretax: i128,
) -> Result<Option<RationalU128>, BookTaxKernelError> {
    if pretax <= 0 {
        return Ok(None);
    }
    let Some(pretax_u) = non_negative_i128_to_u128(pretax) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Ok(rate) = reduce_rational_u128(total_tax, pretax_u) else {
        return Err(BookTaxKernelError::Overflow);
    };
    Ok(Some(rate))
}

#[allow(clippy::question_mark)]
fn finalize_book_tax_audit(
    period_count: usize,
    acc: BookTaxAcc,
    implied_frac_num: u128,
    implied_frac_den: u128,
) -> Result<KernelBookTaxAudit, BookTaxKernelError> {
    let Some(total_reported_pretax_income) = acc_to_i128(acc.reported_acc) else {
        return Err(BookTaxKernelError::Overflow);
    };

    let Some(implied_int_u128) = sub_u256_to_u128(acc.implied_int_pos, U256 { hi: 0, lo: 0 })
    else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(implied_scaled) = implied_int_u128.checked_mul(implied_frac_den) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(implied_total_num) = implied_scaled.checked_add(implied_frac_num) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Ok(total_implied_taxable_income) =
        reduce_rational_u128(implied_total_num, implied_frac_den)
    else {
        return Err(BookTaxKernelError::Overflow);
    };

    let Some(div_neg) = add_u256(acc.reported_acc.neg, acc.implied_int_pos) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let div_int_acc = SignedAcc256 {
        pos: acc.reported_acc.pos,
        neg: div_neg,
    };
    let Some((div_mag, div_is_neg)) = signed_acc_mag(div_int_acc) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(book_minus_tax_divergence) = combine_wide_int_and_ratio(
        div_mag,
        div_is_neg,
        implied_frac_num,
        implied_frac_num != 0,
        implied_frac_den,
    ) else {
        return Err(BookTaxKernelError::Overflow);
    };

    let Some(unexp_neg) = add_u256_u128(div_int_acc.neg, acc.total_padding) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let unexp_int_acc = SignedAcc256 {
        pos: div_int_acc.pos,
        neg: unexp_neg,
    };
    let Some((unexp_mag, unexp_is_neg)) = signed_acc_mag(unexp_int_acc) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(unexplained_book_tax_gap) = combine_wide_int_and_ratio(
        unexp_mag,
        unexp_is_neg,
        implied_frac_num,
        implied_frac_num != 0,
        implied_frac_den,
    ) else {
        return Err(BookTaxKernelError::Overflow);
    };

    let Some(adj_neg_1) = add_u256_u128(acc.reported_acc.neg, acc.total_padding) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(adj_neg_2) = add_u256_u128(adj_neg_1, acc.total_surplus_charges) else {
        return Err(BookTaxKernelError::Overflow);
    };
    let Some(adjusted_pretax_income) = acc_to_i128(SignedAcc256 {
        pos: acc.reported_acc.pos,
        neg: adj_neg_2,
    }) else {
        return Err(BookTaxKernelError::Overflow);
    };

    let effective_tax_rate = optional_tax_rate(acc.total_tax, total_reported_pretax_income)?;
    let adjusted_effective_tax_rate = optional_tax_rate(acc.total_tax, adjusted_pretax_income)?;

    Ok(KernelBookTaxAudit {
        period_count,
        total_reported_pretax_income,
        total_current_tax_accrued: acc.total_tax,
        total_intangible_padding: acc.total_padding,
        total_direct_surplus_charges: acc.total_surplus_charges,
        total_implied_taxable_income,
        book_minus_tax_divergence,
        unexplained_book_tax_gap,
        adjusted_pretax_income,
        effective_tax_rate,
        adjusted_effective_tax_rate,
        book_exceeds_tax_period_count: acc.book_exceeds_tax_count,
        padded_period_count: acc.padded_count,
        has_padding_or_surplus_artifice: acc.total_padding > 0 || acc.total_surplus_charges > 0,
    })
}

/// Evaluate Ch. 33 book-vs-tax income divergence and intangible/surplus padding
/// across `1..=MAX_BOOK_TAX_PERIODS` periods.
pub fn evaluate_book_tax_divergence(
    periods: &[KernelBookTaxPeriod],
) -> Result<KernelBookTaxAudit, BookTaxKernelError> {
    if periods.is_empty() {
        return Err(BookTaxKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_BOOK_TAX_PERIODS {
        return Err(BookTaxKernelError::TooManyPeriods);
    }
    validate_tax_rates(periods)?;
    let (acc, frac_num, frac_den) = accumulate_book_tax_periods(periods)?;
    finalize_book_tax_audit(periods.len(), acc, frac_num, frac_den)
}

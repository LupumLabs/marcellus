//! Bond discount and debt-expense amortization restatement
//! (Graham and Dodd, *Security Analysis*, Ch. 32, pp. 433-434:
//! Associated Gas and Electric Company 1932 `$5,892,000` surplus write-off
//! of debt discount and expense; NYSE and SEC prohibition).

use alloc::vec::Vec;

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::lease_coverage::div_rational_u128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_u128_to_i128, cmp_u256, gcd_u128, mul_u128_wide, negate_u128_to_i128,
    non_negative_i128_to_u128, sub_u256_to_u128, u128_to_non_negative_i128,
};

/// Maximum funded debt tranches audited in one debt-discount restatement.
pub const MAX_DEBT_DISCOUNT_TRANCHES: usize = 32;

/// One funded debt tranche audited for straight-line discount or premium
/// amortization restatement (Graham and Dodd, Ch. 32, pp. 433-434).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDebtDiscountTranche {
    /// Principal (face/par) value repayable at maturity.
    pub face_value: u128,
    /// Net cash proceeds realized at issuance after underwriting discount and
    /// debt-issuance expense (`< face_value` for discount, `> face_value` for
    /// premium).
    pub net_proceeds: u128,
    /// Contractual term to maturity in reporting periods (`> 0`).
    pub term_periods: u128,
    /// Contractual periodic nominal cash coupon charge.
    pub annual_nominal_coupon: u128,
    /// Amortization actually charged in the reported income statement
    /// (negative for premium amortization credit; `0` when discount was
    /// charged directly to surplus).
    pub reported_amortization_in_income: i128,
    /// Unamortized bond discount and expense written off directly to surplus
    /// rather than amortized through income.
    pub discount_written_off_to_surplus: u128,
}

/// Output of [`evaluate_debt_discount`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDebtDiscountAudit {
    pub tranche_count: usize,
    pub total_face_value: u128,
    pub total_net_proceeds: u128,
    /// Aggregate `total_face_value - total_net_proceeds` (positive for net
    /// issuance discount, negative for net premium).
    pub net_issuance_discount: i128,
    pub total_nominal_coupon: u128,
    pub total_reported_amortization: i128,
    /// `total_nominal_coupon + total_reported_amortization`.
    pub total_reported_interest_expense: i128,
    pub total_surplus_discount_writeoffs: u128,
    /// Sum of straight-line `(face_value - net_proceeds) / term_periods`
    /// across all tranches, reduced to lowest terms.
    pub total_true_annual_amortization: RationalI128,
    /// `total_nominal_coupon + total_true_annual_amortization`, reduced.
    pub total_effective_interest_cost: RationalI128,
    /// `total_true_annual_amortization - total_reported_amortization`, reduced.
    pub annual_interest_understatement: RationalI128,
    /// `reported_net_income - annual_interest_understatement`, reduced.
    pub restated_net_income: RationalI128,
    /// True when surplus discount write-offs are positive and annual interest
    /// expense is understated (`annual_interest_understatement > 0`).
    pub surplus_writeoff_artifice: bool,
    /// `reported_ebit_before_interest / total_reported_interest_expense` when
    /// `EBIT >= 0` and reported interest expense is strictly positive.
    pub reported_coverage_ratio: Option<RationalU128>,
    /// `reported_ebit_before_interest / total_effective_interest_cost` when
    /// `EBIT >= 0` and effective interest cost is strictly positive.
    pub effective_coverage_ratio: Option<RationalU128>,
}

/// Validation or arithmetic failure in [`evaluate_debt_discount`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DebtDiscountKernelError {
    TooManyTranches,
    ZeroTermPeriods(usize),
    Overflow,
}

#[allow(clippy::question_mark)]
fn reduce_signed_mag_ratio(mag: u128, is_neg: bool, den: u128) -> Option<RationalI128> {
    if den == 0 {
        return None;
    }
    if mag == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
    }
    let g = gcd_u128(mag, den);
    let red_mag = mag / g;
    let red_den = den / g;
    if is_neg {
        let Some(neg) = negate_u128_to_i128(red_mag) else {
            return None;
        };
        Some(RationalI128 {
            num: neg,
            den: red_den,
        })
    } else {
        let Some(pos) = u128_to_non_negative_i128(red_mag) else {
            return None;
        };
        Some(RationalI128 {
            num: pos,
            den: red_den,
        })
    }
}

/// Exact 256-bit signed linear combination
/// `(lhs_neg ? -lhs_mag : +lhs_mag) + (rhs_neg ? -rhs_mag : +rhs_mag) / den`,
/// canceling opposite-sign terms before narrowing and reducing to lowest terms.
#[allow(clippy::question_mark)]
pub fn combine_wide_int_and_ratio(
    lhs_mag: u128,
    lhs_neg: bool,
    rhs_mag: u128,
    rhs_neg: bool,
    den: u128,
) -> Option<RationalI128> {
    if den == 0 {
        return None;
    }
    if lhs_mag == 0 {
        return reduce_signed_mag_ratio(rhs_mag, rhs_neg, den);
    }
    if rhs_mag == 0 {
        return reduce_signed_mag_ratio(lhs_mag, lhs_neg, 1);
    }

    let g_rhs = gcd_u128(rhs_mag, den);
    let rhs_red_mag = rhs_mag / g_rhs;
    let den_red = den / g_rhs;

    let lhs_scaled = mul_u128_wide(lhs_mag, den_red);
    let rhs_u256 = U256 {
        hi: 0,
        lo: rhs_red_mag,
    };

    if lhs_neg == rhs_neg {
        let Some(sum) = add_u256_u128(lhs_scaled, rhs_red_mag) else {
            return None;
        };
        if sum.hi != 0 {
            return None;
        }
        reduce_signed_mag_ratio(sum.lo, lhs_neg, den_red)
    } else {
        match cmp_u256(lhs_scaled, rhs_u256) {
            RatioOrdering::Equal => Some(RationalI128 { num: 0, den: 1 }),
            RatioOrdering::Greater => {
                let Some(diff) = sub_u256_to_u128(lhs_scaled, rhs_u256) else {
                    return None;
                };
                reduce_signed_mag_ratio(diff, lhs_neg, den_red)
            }
            RatioOrdering::Less => {
                let Some(diff) = sub_u256_to_u128(rhs_u256, lhs_scaled) else {
                    return None;
                };
                reduce_signed_mag_ratio(diff, rhs_neg, den_red)
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct TermBucket {
    term: u128,
    acc: SignedAcc256,
}

/// Reduced proper fraction `(rem_neg ? -rem_mag : +rem_mag) / den` with
/// `den > 0` and `rem_mag < den`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ProperFrac {
    rem_mag: u128,
    rem_neg: bool,
    den: u128,
}

fn acc_add_signed_u128(
    acc: SignedAcc256,
    mag: u128,
    is_neg: bool,
) -> Result<SignedAcc256, DebtDiscountKernelError> {
    if is_neg {
        let Some(next_neg) = add_u256_u128(acc.neg, mag) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        Ok(SignedAcc256 {
            pos: acc.pos,
            neg: next_neg,
        })
    } else {
        let Some(next_pos) = add_u256_u128(acc.pos, mag) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        Ok(SignedAcc256 {
            pos: next_pos,
            neg: acc.neg,
        })
    }
}

fn add_to_term_bucket(
    buckets: &mut Vec<TermBucket>,
    term: u128,
    pos_add: u128,
    neg_add: u128,
) -> Result<(), DebtDiscountKernelError> {
    let mut i: usize = 0;
    while i < buckets.len() {
        let b = buckets[i];
        if b.term == term {
            let Some(next_pos) = add_u256_u128(b.acc.pos, pos_add) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            let Some(next_neg) = add_u256_u128(b.acc.neg, neg_add) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            buckets[i] = TermBucket {
                term,
                acc: SignedAcc256 {
                    pos: next_pos,
                    neg: next_neg,
                },
            };
            return Ok(());
        }
        i += 1;
    }

    let Some(pos) = add_u256_u128(U256 { hi: 0, lo: 0 }, pos_add) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(neg) = add_u256_u128(U256 { hi: 0, lo: 0 }, neg_add) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    buckets.push(TermBucket {
        term,
        acc: SignedAcc256 { pos, neg },
    });
    Ok(())
}

/// Add two signed proper fractions with identical denominator `den` (`lhs_mag < den`,
/// `rhs_mag < den`), emitting any unit carry into `int_acc` and returning the
/// reduced remainder `< den`.
fn add_same_den_proper(
    int_acc: SignedAcc256,
    lhs_mag: u128,
    lhs_neg: bool,
    rhs_mag: u128,
    rhs_neg: bool,
    den: u128,
) -> Result<(SignedAcc256, ProperFrac), DebtDiscountKernelError> {
    if lhs_neg == rhs_neg {
        let headroom = den - lhs_mag;
        if rhs_mag >= headroom {
            let next_int = acc_add_signed_u128(int_acc, 1, lhs_neg)?;
            let rem = rhs_mag - headroom;
            Ok((
                next_int,
                ProperFrac {
                    rem_mag: rem,
                    rem_neg: rem != 0 && lhs_neg,
                    den,
                },
            ))
        } else {
            let rem = lhs_mag + rhs_mag;
            Ok((
                int_acc,
                ProperFrac {
                    rem_mag: rem,
                    rem_neg: rem != 0 && lhs_neg,
                    den,
                },
            ))
        }
    } else if lhs_mag >= rhs_mag {
        let diff = lhs_mag - rhs_mag;
        Ok((
            int_acc,
            ProperFrac {
                rem_mag: diff,
                rem_neg: diff != 0 && lhs_neg,
                den,
            },
        ))
    } else {
        let diff = rhs_mag - lhs_mag;
        Ok((
            int_acc,
            ProperFrac {
                rem_mag: diff,
                rem_neg: rhs_neg,
                den,
            },
        ))
    }
}

fn add_proper_frac_to_den_bucket(
    buckets: &mut Vec<ProperFrac>,
    int_acc: SignedAcc256,
    frac: ProperFrac,
) -> Result<SignedAcc256, DebtDiscountKernelError> {
    let mut i: usize = 0;
    while i < buckets.len() {
        let b = buckets[i];
        if b.den == frac.den {
            let (next_int, next_b) = add_same_den_proper(
                int_acc,
                b.rem_mag,
                b.rem_neg,
                frac.rem_mag,
                frac.rem_neg,
                b.den,
            )?;
            buckets[i] = next_b;
            return Ok(next_int);
        }
        i += 1;
    }
    buckets.push(frac);
    Ok(int_acc)
}

fn step_term_bucket_split(
    b: TermBucket,
    int_acc: SignedAcc256,
    frac_buckets: &mut Vec<ProperFrac>,
) -> Result<SignedAcc256, DebtDiscountKernelError> {
    let (mag, is_neg) = match cmp_u256(b.acc.pos, b.acc.neg) {
        RatioOrdering::Equal => return Ok(int_acc),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256_to_u128(b.acc.pos, b.acc.neg) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            (m, false)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256_to_u128(b.acc.neg, b.acc.pos) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            (m, true)
        }
    };

    let quot = mag / b.term;
    let rem = mag % b.term;
    let next_int = acc_add_signed_u128(int_acc, quot, is_neg)?;
    if rem == 0 {
        return Ok(next_int);
    }
    let g = gcd_u128(rem, b.term);
    let red_rem = rem / g;
    let red_den = b.term / g;
    add_proper_frac_to_den_bucket(
        frac_buckets,
        next_int,
        ProperFrac {
            rem_mag: red_rem,
            rem_neg: is_neg,
            den: red_den,
        },
    )
}

fn split_term_buckets(
    term_buckets: &[TermBucket],
) -> Result<(SignedAcc256, Vec<ProperFrac>), DebtDiscountKernelError> {
    let mut int_acc = SignedAcc256::ZERO;
    let mut frac_buckets: Vec<ProperFrac> = Vec::new();
    let mut i: usize = 0;
    while i < term_buckets.len() {
        int_acc = step_term_bucket_split(term_buckets[i], int_acc, &mut frac_buckets)?;
        i += 1;
    }
    Ok((int_acc, frac_buckets))
}

#[allow(clippy::manual_swap)]
fn sift_frac_down(buckets: &mut [ProperFrac], start: usize) {
    let mut j = start;
    while j > 0 && buckets[j].den < buckets[j - 1].den {
        let prev = buckets[j - 1];
        buckets[j - 1] = buckets[j];
        buckets[j] = prev;
        j -= 1;
    }
}

fn sort_frac_buckets_by_den(buckets: &mut [ProperFrac]) {
    let mut i: usize = 1;
    while i < buckets.len() {
        sift_frac_down(buckets, i);
        i += 1;
    }
}

fn add_proper_frac_running(
    int_acc: SignedAcc256,
    run: ProperFrac,
    item: ProperFrac,
) -> Result<(SignedAcc256, ProperFrac), DebtDiscountKernelError> {
    if item.rem_mag == 0 {
        return Ok((int_acc, run));
    }
    let g_item = gcd_u128(item.rem_mag, item.den);
    let item_mag = item.rem_mag / g_item;
    let item_den = item.den / g_item;
    if run.rem_mag == 0 {
        return Ok((
            int_acc,
            ProperFrac {
                rem_mag: item_mag,
                rem_neg: item.rem_neg,
                den: item_den,
            },
        ));
    }

    let g = gcd_u128(run.den, item_den);
    let run_scale = item_den / g;
    let item_scale = run.den / g;
    let Some(common_den) = run.den.checked_mul(run_scale) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(lhs) = run.rem_mag.checked_mul(run_scale) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(rhs) = item_mag.checked_mul(item_scale) else {
        return Err(DebtDiscountKernelError::Overflow);
    };

    let (next_int, raw) =
        add_same_den_proper(int_acc, lhs, run.rem_neg, rhs, item.rem_neg, common_den)?;
    if raw.rem_mag == 0 {
        return Ok((
            next_int,
            ProperFrac {
                rem_mag: 0,
                rem_neg: false,
                den: 1,
            },
        ));
    }
    let g_out = gcd_u128(raw.rem_mag, raw.den);
    Ok((
        next_int,
        ProperFrac {
            rem_mag: raw.rem_mag / g_out,
            rem_neg: raw.rem_neg,
            den: raw.den / g_out,
        },
    ))
}

fn fold_sorted_proper_fracs(
    mut int_acc: SignedAcc256,
    sorted_fracs: &[ProperFrac],
) -> Result<RationalI128, DebtDiscountKernelError> {
    let mut run = ProperFrac {
        rem_mag: 0,
        rem_neg: false,
        den: 1,
    };
    let mut i: usize = 0;
    while i < sorted_fracs.len() {
        let (next_int, next_run) = add_proper_frac_running(int_acc, run, sorted_fracs[i])?;
        int_acc = next_int;
        run = next_run;
        i += 1;
    }

    let (int_mag, int_neg) = match cmp_u256(int_acc.pos, int_acc.neg) {
        RatioOrdering::Equal => (0, false),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256_to_u128(int_acc.pos, int_acc.neg) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            (m, false)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256_to_u128(int_acc.neg, int_acc.pos) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            (m, true)
        }
    };

    let Some(res) = combine_wide_int_and_ratio(int_mag, int_neg, run.rem_mag, run.rem_neg, run.den)
    else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    Ok(res)
}

fn compute_debt_discount_coverage(
    reported_ebit_before_interest: i128,
    total_reported_interest_expense: i128,
    total_effective_interest_cost: RationalI128,
) -> Result<(Option<RationalU128>, Option<RationalU128>), DebtDiscountKernelError> {
    let reported_coverage_ratio =
        if reported_ebit_before_interest >= 0 && total_reported_interest_expense > 0 {
            let Some(ebit_u) = non_negative_i128_to_u128(reported_ebit_before_interest) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            let Some(rep_int_u) = non_negative_i128_to_u128(total_reported_interest_expense) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            let Ok(cov) = reduce_rational_u128(ebit_u, rep_int_u) else {
                return Err(DebtDiscountKernelError::Overflow);
            };
            Some(cov)
        } else {
            None
        };

    let effective_coverage_ratio = if reported_ebit_before_interest >= 0
        && total_effective_interest_cost.num > 0
    {
        let Some(ebit_u) = non_negative_i128_to_u128(reported_ebit_before_interest) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Some(eff_num_u) = non_negative_i128_to_u128(total_effective_interest_cost.num) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Ok(cov) = div_rational_u128(
            RationalU128 {
                num: ebit_u,
                den: 1,
            },
            RationalU128 {
                num: eff_num_u,
                den: total_effective_interest_cost.den,
            },
        ) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        Some(cov)
    } else {
        None
    };

    Ok((reported_coverage_ratio, effective_coverage_ratio))
}

#[allow(clippy::too_many_arguments)]
fn finalize_debt_discount_audit(
    reported_ebit_before_interest: i128,
    reported_net_income: i128,
    tranche_count: usize,
    total_face_value: u128,
    total_net_proceeds: u128,
    total_nominal_coupon: u128,
    reported_amort_acc: SignedAcc256,
    total_surplus_discount_writeoffs: u128,
    total_true_annual_amortization: RationalI128,
) -> Result<KernelDebtDiscountAudit, DebtDiscountKernelError> {
    let Some(net_issuance_discount) =
        checked_sub_u128_to_i128(total_face_value, total_net_proceeds)
    else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(total_reported_amortization) = acc_to_i128(reported_amort_acc) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(rep_int_pos) = add_u256_u128(reported_amort_acc.pos, total_nominal_coupon) else {
        return Err(DebtDiscountKernelError::Overflow);
    };
    let Some(total_reported_interest_expense) = acc_to_i128(SignedAcc256 {
        pos: rep_int_pos,
        neg: reported_amort_acc.neg,
    }) else {
        return Err(DebtDiscountKernelError::Overflow);
    };

    let Some(total_effective_interest_cost) = combine_wide_int_and_ratio(
        total_nominal_coupon,
        false,
        abs_i128_to_u128(total_true_annual_amortization.num),
        total_true_annual_amortization.num < 0,
        total_true_annual_amortization.den,
    ) else {
        return Err(DebtDiscountKernelError::Overflow);
    };

    let Some(annual_interest_understatement) = combine_wide_int_and_ratio(
        abs_i128_to_u128(total_reported_amortization),
        total_reported_amortization > 0,
        abs_i128_to_u128(total_true_annual_amortization.num),
        total_true_annual_amortization.num < 0,
        total_true_annual_amortization.den,
    ) else {
        return Err(DebtDiscountKernelError::Overflow);
    };

    let Some(restated_net_income) = combine_wide_int_and_ratio(
        abs_i128_to_u128(reported_net_income),
        reported_net_income < 0,
        abs_i128_to_u128(annual_interest_understatement.num),
        annual_interest_understatement.num > 0,
        annual_interest_understatement.den,
    ) else {
        return Err(DebtDiscountKernelError::Overflow);
    };

    let surplus_writeoff_artifice =
        total_surplus_discount_writeoffs > 0 && annual_interest_understatement.num > 0;

    let (reported_coverage_ratio, effective_coverage_ratio) = compute_debt_discount_coverage(
        reported_ebit_before_interest,
        total_reported_interest_expense,
        total_effective_interest_cost,
    )?;

    Ok(KernelDebtDiscountAudit {
        tranche_count,
        total_face_value,
        total_net_proceeds,
        net_issuance_discount,
        total_nominal_coupon,
        total_reported_amortization,
        total_reported_interest_expense,
        total_surplus_discount_writeoffs,
        total_true_annual_amortization,
        total_effective_interest_cost,
        annual_interest_understatement,
        restated_net_income,
        surplus_writeoff_artifice,
        reported_coverage_ratio,
        effective_coverage_ratio,
    })
}

/// Evaluates Graham and Dodd Ch. 32 bond discount and debt-expense
/// amortization restatement across up to [`MAX_DEBT_DISCOUNT_TRANCHES`] debt
/// tranches.
///
/// Groups tranches by contractual term in 256-bit signed accumulators, splits
/// integer quotients from reduced proper fractions, and folds proper fractions
/// in canonical ascending denominator order so evaluation is permutation-invariant
/// across all tranche orderings. Returns [`DebtDiscountKernelError::Overflow`]
/// when the fixed-width `u128` running LCM or final signed output exceeds
/// `u128`/`i128`, signaling callers (such as `scuro`) to execute their
/// arbitrary-precision `BigInt` fallback.
pub fn evaluate_debt_discount(
    reported_ebit_before_interest: i128,
    reported_net_income: i128,
    tranches: &[KernelDebtDiscountTranche],
) -> Result<KernelDebtDiscountAudit, DebtDiscountKernelError> {
    if tranches.len() > MAX_DEBT_DISCOUNT_TRANCHES {
        return Err(DebtDiscountKernelError::TooManyTranches);
    }

    let mut total_face_value: u128 = 0;
    let mut total_net_proceeds: u128 = 0;
    let mut total_nominal_coupon: u128 = 0;
    let mut reported_amort_acc = SignedAcc256::ZERO;
    let mut total_surplus_discount_writeoffs: u128 = 0;
    let mut term_buckets: Vec<TermBucket> = Vec::new();

    let mut idx: usize = 0;
    while idx < tranches.len() {
        let t = tranches[idx];
        if t.term_periods == 0 {
            return Err(DebtDiscountKernelError::ZeroTermPeriods(idx));
        }

        let Some(next_face) = total_face_value.checked_add(t.face_value) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Some(next_proceeds) = total_net_proceeds.checked_add(t.net_proceeds) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Some(next_coupon) = total_nominal_coupon.checked_add(t.annual_nominal_coupon) else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Some(next_rep_amort_acc) =
            acc_add_i128(reported_amort_acc, t.reported_amortization_in_income)
        else {
            return Err(DebtDiscountKernelError::Overflow);
        };
        let Some(next_writeoffs) =
            total_surplus_discount_writeoffs.checked_add(t.discount_written_off_to_surplus)
        else {
            return Err(DebtDiscountKernelError::Overflow);
        };

        add_to_term_bucket(
            &mut term_buckets,
            t.term_periods,
            t.face_value,
            t.net_proceeds,
        )?;

        total_face_value = next_face;
        total_net_proceeds = next_proceeds;
        total_nominal_coupon = next_coupon;
        reported_amort_acc = next_rep_amort_acc;
        total_surplus_discount_writeoffs = next_writeoffs;
        idx += 1;
    }

    let (int_acc, mut frac_buckets) = split_term_buckets(&term_buckets)?;
    sort_frac_buckets_by_den(&mut frac_buckets);
    let total_true_annual_amortization = fold_sorted_proper_fracs(int_acc, &frac_buckets)?;

    finalize_debt_discount_audit(
        reported_ebit_before_interest,
        reported_net_income,
        tranches.len(),
        total_face_value,
        total_net_proceeds,
        total_nominal_coupon,
        reported_amort_acc,
        total_surplus_discount_writeoffs,
        total_true_annual_amortization,
    )
}

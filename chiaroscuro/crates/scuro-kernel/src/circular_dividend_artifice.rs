//! Ch. 33 (pp. 447-449): Parent-subsidiary circular surplus-to-dividend
//! laundering (Western Pacific 1925, Nickel Plate 1930-1931), accumulated
//! subsidiary-surplus special-dividend stripping (Erie Railroad 1922,
//! Northern Pacific 1930-1931), unpaid declared-dividend booking, and bond
//! legal-list fixed-charge coverage manufacture (Wabash / Ann Arbor 1930,
//! fn. 10).

use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256, add_u256_u128,
    cmp_u128_ratio, cmp_u256, div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide,
    negative_i128_magnitude, non_negative_i128_to_u128, reduce_signed_u256_over_u128, sub_u256,
};

/// Strictly price-free inputs for [`evaluate_circular_dividend_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCircularDividendInput {
    /// Parent's standalone pre-interest operating income excluding affiliate dividends.
    pub parent_standalone_ebit: i128,
    /// Parent's annual fixed / interest charges (`0` if unlevered).
    pub parent_fixed_charges: u128,
    /// Parent's annual preferred dividends.
    pub parent_preferred_dividends: u128,
    /// Parent's common shares outstanding (`> 0`).
    pub parent_common_shares: u128,
    /// Parent's ownership fraction numerator in the subsidiary (`0 < num <= den`).
    pub ownership_num: u128,
    /// Parent's ownership fraction denominator (`> 0`).
    pub ownership_den: u128,
    /// Subsidiary's actual current-period net earnings available for the parent's class.
    pub subsidiary_current_earnings: i128,
    /// Cash or capital donated / returned by parent out of surplus into the subsidiary.
    pub parent_surplus_donation_to_sub: u128,
    /// Actual cash dividends paid by the subsidiary to the parent in the period.
    pub cash_dividends_paid_by_sub: u128,
    /// Dividends declared by the subsidiary and booked as parent income but never paid.
    pub unpaid_declared_dividends_booked: u128,
    /// Legal-list or indenture fixed-charge coverage threshold numerator (`>= den`).
    pub coverage_threshold_num: u128,
    /// Legal-list or indenture fixed-charge coverage threshold denominator (`> 0`).
    pub coverage_threshold_den: u128,
}

/// Verified outputs from [`evaluate_circular_dividend_artifice`].
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCircularDividendAudit {
    /// Total affiliate dividend income booked by the parent (`cash + unpaid_declared`).
    pub total_booked_sub_dividends: u128,
    /// Portion of cash dividends funded by a circular parent surplus donation (`min(donation, cash)`).
    pub round_trip_laundered_component: u128,
    /// Genuine subsidiary cash dividends excluding circular parent donations (`cash - round_trip`).
    pub net_cash_dividends_ex_round_trip: u128,
    /// Parent's ownership equity in subsidiary current-period earnings (`ownership * sub_current`).
    pub parent_share_of_sub_current_earnings: RationalI128,
    /// Excess genuine cash dividend over parent's share of positive current subsidiary earnings
    /// (`net_cash_dividends_ex_round_trip - max(ownership * sub_current, 0)`; positive iff a
    /// non-round-trip cash dividend exceeded current subsidiary earnings).
    pub prior_surplus_draw_component: RationalI128,
    /// Unconsolidated subsidiary current operating loss omitted by parent-only reporting
    /// (`max(-ownership * sub_current, 0) >= 0`).
    pub concealed_sub_loss_component: RationalI128,
    /// Parent reported pre-interest income (`parent_standalone_ebit + total_booked_sub_dividends`).
    pub parent_reported_ebit: i128,
    /// Parent reported common earnings (`parent_reported_ebit - fixed_charges - preferred_dividends`).
    pub parent_reported_common_earnings: i128,
    /// Consolidated true current pre-interest income (`parent_standalone_ebit + ownership * sub_current`).
    pub consolidated_true_ebit: RationalI128,
    /// Consolidated true current common earnings (`consolidated_true_ebit - fixed_charges - preferred_dividends`).
    pub consolidated_true_common_earnings: RationalI128,
    /// Total parent earnings overstatement (`parent_reported_ebit - consolidated_true_ebit`).
    pub total_earnings_overstatement: RationalI128,
    /// Parent reported EPS (`parent_reported_common_earnings / parent_common_shares`).
    pub reported_eps: RationalI128,
    /// Consolidated true current EPS (`consolidated_true_common_earnings / parent_common_shares`).
    pub consolidated_true_eps: RationalI128,
    /// Overstatement per parent common share (`total_earnings_overstatement / parent_common_shares`).
    pub overstatement_per_share: RationalI128,
    /// Parent reported fixed-charge coverage (`None` iff `parent_fixed_charges == 0`).
    pub reported_fixed_charge_coverage: Option<RationalI128>,
    /// Consolidated true fixed-charge coverage (`None` iff `parent_fixed_charges == 0`).
    pub true_fixed_charge_coverage: Option<RationalI128>,
    /// True iff `round_trip_laundered_component > 0`.
    pub round_trip_laundering_detected: bool,
    /// True iff `unpaid_declared_dividends_booked > 0`.
    pub unpaid_dividend_booking_detected: bool,
    /// True iff `prior_surplus_draw_component > 0` (requires positive non-round-trip cash dividends).
    pub prior_surplus_stripping_detected: bool,
    /// True iff `concealed_sub_loss_component > 0` (subsidiary reported a current operating loss).
    pub concealed_sub_loss_detected: bool,
    /// True iff `total_earnings_overstatement > 0`.
    pub parent_overstates_current_earnings: bool,
    /// True iff parent reported EBIT satisfies the coverage threshold (`>= 0` when unlevered).
    pub reported_passes_legal_threshold: bool,
    /// True iff consolidated true EBIT satisfies the coverage threshold (`>= 0` when unlevered).
    pub true_passes_legal_threshold: bool,
    /// True iff `parent_fixed_charges > 0 && reported_passes_legal_threshold && !true_passes_legal_threshold`.
    pub coverage_threshold_manufactured: bool,
    /// True iff `parent_reported_common_earnings >= 0` while `consolidated_true_common_earnings < 0`.
    pub masked_consolidated_deficit: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_circular_dividend_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CircularDividendKernelError {
    /// Parent common share count must be strictly positive.
    ZeroCommonShares,
    /// Subsidiary ownership fraction must lie in `(0, 1]`.
    InvalidOwnershipFraction,
    /// Fixed-charge coverage threshold must satisfy `den > 0 && num >= den`.
    InvalidCoverageThreshold,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

#[derive(Clone, Copy)]
struct ParentReportedOutputs {
    total_booked_sub_dividends: u128,
    round_trip_laundered_component: u128,
    net_cash_dividends_ex_round_trip: u128,
    parent_reported_ebit: i128,
    parent_reported_common_earnings: i128,
}

#[derive(Clone, Copy)]
struct ConsolidatedOutputs {
    parent_share_of_sub_current_earnings: RationalI128,
    prior_surplus_draw_component: RationalI128,
    concealed_sub_loss_component: RationalI128,
    consolidated_true_ebit: RationalI128,
    consolidated_true_common_earnings: RationalI128,
    total_earnings_overstatement: RationalI128,
    true_ebit_acc: SignedAcc256,
    true_common_acc: SignedAcc256,
    overstatement_acc: SignedAcc256,
}

struct RatiosAndCoverageOutputs {
    reported_eps: RationalI128,
    consolidated_true_eps: RationalI128,
    overstatement_per_share: RationalI128,
    reported_fixed_charge_coverage: Option<RationalI128>,
    true_fixed_charge_coverage: Option<RationalI128>,
    reported_passes_legal_threshold: bool,
    true_passes_legal_threshold: bool,
}

#[allow(clippy::question_mark)]
fn acc_add_u128_pos(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(pos) = add_u256_u128(acc.pos, v) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg: acc.neg })
}

#[allow(clippy::question_mark)]
fn acc_add_u128_neg(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(neg) = add_u256_u128(acc.neg, v) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

#[allow(clippy::question_mark)]
fn acc_add_scaled_u128(acc: SignedAcc256, v: u128, scale: u128) -> Option<SignedAcc256> {
    let prod = mul_u128_wide(v, scale);
    let Some(pos) = add_u256(acc.pos, prod) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg: acc.neg })
}

#[allow(clippy::question_mark)]
fn acc_sub_scaled_u128(acc: SignedAcc256, v: u128, scale: u128) -> Option<SignedAcc256> {
    let prod = mul_u128_wide(v, scale);
    let Some(neg) = add_u256(acc.neg, prod) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

#[allow(clippy::question_mark)]
fn acc_add_scaled_i128(acc: SignedAcc256, v: i128, scale: u128) -> Option<SignedAcc256> {
    if let Some(mag) = non_negative_i128_to_u128(v) {
        let prod = mul_u128_wide(mag, scale);
        let Some(pos) = add_u256(acc.pos, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos, neg: acc.neg })
    } else {
        let Some(mag) = negative_i128_magnitude(v) else {
            return None;
        };
        let prod = mul_u128_wide(mag, scale);
        let Some(neg) = add_u256(acc.neg, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos: acc.pos, neg })
    }
}

#[allow(clippy::question_mark)]
fn acc_sub_scaled_i128(acc: SignedAcc256, v: i128, scale: u128) -> Option<SignedAcc256> {
    if let Some(mag) = non_negative_i128_to_u128(v) {
        let prod = mul_u128_wide(mag, scale);
        let Some(neg) = add_u256(acc.neg, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos: acc.pos, neg })
    } else {
        let Some(mag) = negative_i128_magnitude(v) else {
            return None;
        };
        let prod = mul_u128_wide(mag, scale);
        let Some(pos) = add_u256(acc.pos, prod) else {
            return None;
        };
        Some(SignedAcc256 { pos, neg: acc.neg })
    }
}

#[allow(clippy::question_mark)]
fn acc_to_signed_mag(acc: SignedAcc256) -> Option<(bool, U256)> {
    match cmp_u256(acc.pos, acc.neg) {
        RatioOrdering::Less => {
            let Some(mag) = sub_u256(acc.neg, acc.pos) else {
                return None;
            };
            Some((true, mag))
        }
        RatioOrdering::Equal => Some((false, U256 { hi: 0, lo: 0 })),
        RatioOrdering::Greater => {
            let Some(mag) = sub_u256(acc.pos, acc.neg) else {
                return None;
            };
            Some((false, mag))
        }
    }
}

#[allow(clippy::question_mark)]
fn reduce_acc_over_u128(acc: SignedAcc256, den: u128) -> Option<RationalI128> {
    let Some((num, d)) = reduce_signed_u256_over_u128(acc.pos, acc.neg, den) else {
        return None;
    };
    Some(RationalI128 { num, den: d })
}

#[allow(clippy::question_mark)]
fn reduce_acc_over_product(acc: SignedAcc256, d1: u128, d2: u128) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let Some((is_neg, mag)) = acc_to_signed_mag(acc) else {
        return None;
    };
    if mag.hi == 0 && mag.lo == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
    }
    let Some(g1) = gcd_u256_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u256_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;
    let Some(g2) = gcd_u256_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u256_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let (pos, neg) = if is_neg {
        (U256 { hi: 0, lo: 0 }, m2)
    } else {
        (m2, U256 { hi: 0, lo: 0 })
    };
    let Some((num, d)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return None;
    };
    Some(RationalI128 { num, den: d })
}

#[allow(clippy::question_mark)]
fn scale_i128_by_ratio(value: i128, num: u128, den: u128) -> Option<RationalI128> {
    let zero = U256 { hi: 0, lo: 0 };
    if let Some(mag) = non_negative_i128_to_u128(value) {
        let prod = mul_u128_wide(mag, num);
        let Some((n, d)) = reduce_signed_u256_over_u128(prod, zero, den) else {
            return None;
        };
        Some(RationalI128 { num: n, den: d })
    } else {
        let Some(mag) = negative_i128_magnitude(value) else {
            return None;
        };
        let prod = mul_u128_wide(mag, num);
        let Some((n, d)) = reduce_signed_u256_over_u128(zero, prod, den) else {
            return None;
        };
        Some(RationalI128 { num: n, den: d })
    }
}

fn coverage_meets_threshold(cov: RationalI128, thresh_num: u128, thresh_den: u128) -> bool {
    match non_negative_i128_to_u128(cov.num) {
        Some(num_u128) => {
            cmp_u128_ratio(num_u128, cov.den, thresh_num, thresh_den) != RatioOrdering::Less
        }
        None => false,
    }
}

#[allow(clippy::question_mark)]
fn compute_parent_reported_outputs(
    input: KernelCircularDividendInput,
) -> Option<ParentReportedOutputs> {
    let Some(total_booked_sub_dividends) = input
        .cash_dividends_paid_by_sub
        .checked_add(input.unpaid_declared_dividends_booked)
    else {
        return None;
    };
    let round_trip_laundered_component =
        if input.parent_surplus_donation_to_sub <= input.cash_dividends_paid_by_sub {
            input.parent_surplus_donation_to_sub
        } else {
            input.cash_dividends_paid_by_sub
        };
    let net_cash_dividends_ex_round_trip =
        input.cash_dividends_paid_by_sub - round_trip_laundered_component;

    let zero = U256 { hi: 0, lo: 0 };
    let Some(ebit_acc) = acc_add_i128(
        SignedAcc256 {
            pos: zero,
            neg: zero,
        },
        input.parent_standalone_ebit,
    ) else {
        return None;
    };
    let Some(ebit_acc) = acc_add_u128_pos(ebit_acc, total_booked_sub_dividends) else {
        return None;
    };
    let Some(parent_reported_ebit) = acc_to_i128(ebit_acc) else {
        return None;
    };

    let Some(com_acc) = acc_add_u128_neg(ebit_acc, input.parent_fixed_charges) else {
        return None;
    };
    let Some(com_acc) = acc_add_u128_neg(com_acc, input.parent_preferred_dividends) else {
        return None;
    };
    let Some(parent_reported_common_earnings) = acc_to_i128(com_acc) else {
        return None;
    };

    Some(ParentReportedOutputs {
        total_booked_sub_dividends,
        round_trip_laundered_component,
        net_cash_dividends_ex_round_trip,
        parent_reported_ebit,
        parent_reported_common_earnings,
    })
}

#[allow(clippy::question_mark)]
fn compute_prior_surplus_and_loss_components(
    input: KernelCircularDividendInput,
    net_cash_dividends_ex_round_trip: u128,
) -> Option<(RationalI128, RationalI128)> {
    let zero = U256 { hi: 0, lo: 0 };
    let empty = SignedAcc256 {
        pos: zero,
        neg: zero,
    };
    if let Some(pos_sub) = non_negative_i128_to_u128(input.subsidiary_current_earnings) {
        let Some(draw_acc) =
            acc_add_scaled_u128(empty, net_cash_dividends_ex_round_trip, input.ownership_den)
        else {
            return None;
        };
        let Some(draw_acc) = acc_sub_scaled_u128(draw_acc, pos_sub, input.ownership_num) else {
            return None;
        };
        let Some(draw) = reduce_acc_over_u128(draw_acc, input.ownership_den) else {
            return None;
        };
        Some((draw, RationalI128 { num: 0, den: 1 }))
    } else {
        let Some((draw_n, draw_d)) = reduce_signed_u256_over_u128(
            U256 {
                hi: 0,
                lo: net_cash_dividends_ex_round_trip,
            },
            zero,
            1,
        ) else {
            return None;
        };
        let Some(loss_mag) = negative_i128_magnitude(input.subsidiary_current_earnings) else {
            return None;
        };
        let loss_prod = mul_u128_wide(loss_mag, input.ownership_num);
        let Some((loss_n, loss_d)) =
            reduce_signed_u256_over_u128(loss_prod, zero, input.ownership_den)
        else {
            return None;
        };
        Some((
            RationalI128 {
                num: draw_n,
                den: draw_d,
            },
            RationalI128 {
                num: loss_n,
                den: loss_d,
            },
        ))
    }
}

#[allow(clippy::question_mark)]
fn compute_consolidated_outputs(
    input: KernelCircularDividendInput,
    parent: ParentReportedOutputs,
) -> Option<ConsolidatedOutputs> {
    let Some(parent_share_of_sub_current_earnings) = scale_i128_by_ratio(
        input.subsidiary_current_earnings,
        input.ownership_num,
        input.ownership_den,
    ) else {
        return None;
    };

    let zero = U256 { hi: 0, lo: 0 };
    let empty = SignedAcc256 {
        pos: zero,
        neg: zero,
    };

    let Some((prior_surplus_draw_component, concealed_sub_loss_component)) =
        compute_prior_surplus_and_loss_components(input, parent.net_cash_dividends_ex_round_trip)
    else {
        return None;
    };

    let Some(true_ebit_acc) =
        acc_add_scaled_i128(empty, input.parent_standalone_ebit, input.ownership_den)
    else {
        return None;
    };
    let Some(true_ebit_acc) = acc_add_scaled_i128(
        true_ebit_acc,
        input.subsidiary_current_earnings,
        input.ownership_num,
    ) else {
        return None;
    };
    let Some(consolidated_true_ebit) = reduce_acc_over_u128(true_ebit_acc, input.ownership_den)
    else {
        return None;
    };

    let Some(true_common_acc) = acc_sub_scaled_u128(
        true_ebit_acc,
        input.parent_fixed_charges,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(true_common_acc) = acc_sub_scaled_u128(
        true_common_acc,
        input.parent_preferred_dividends,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(consolidated_true_common_earnings) =
        reduce_acc_over_u128(true_common_acc, input.ownership_den)
    else {
        return None;
    };

    let Some(overstatement_acc) = acc_add_scaled_u128(
        empty,
        parent.total_booked_sub_dividends,
        input.ownership_den,
    ) else {
        return None;
    };
    let Some(overstatement_acc) = acc_sub_scaled_i128(
        overstatement_acc,
        input.subsidiary_current_earnings,
        input.ownership_num,
    ) else {
        return None;
    };
    let Some(total_earnings_overstatement) =
        reduce_acc_over_u128(overstatement_acc, input.ownership_den)
    else {
        return None;
    };

    Some(ConsolidatedOutputs {
        parent_share_of_sub_current_earnings,
        prior_surplus_draw_component,
        concealed_sub_loss_component,
        consolidated_true_ebit,
        consolidated_true_common_earnings,
        total_earnings_overstatement,
        true_ebit_acc,
        true_common_acc,
        overstatement_acc,
    })
}

#[allow(clippy::question_mark)]
fn compute_ratios_and_coverage(
    input: KernelCircularDividendInput,
    parent: ParentReportedOutputs,
    cons: &ConsolidatedOutputs,
) -> Option<RatiosAndCoverageOutputs> {
    let Ok(reported_eps) = reduce_rational_i128(
        parent.parent_reported_common_earnings,
        input.parent_common_shares,
    ) else {
        return None;
    };
    let Some(consolidated_true_eps) = reduce_acc_over_product(
        cons.true_common_acc,
        input.ownership_den,
        input.parent_common_shares,
    ) else {
        return None;
    };
    let Some(overstatement_per_share) = reduce_acc_over_product(
        cons.overstatement_acc,
        input.ownership_den,
        input.parent_common_shares,
    ) else {
        return None;
    };

    if input.parent_fixed_charges == 0 {
        let reported_passes_legal_threshold = parent.parent_reported_ebit >= 0;
        let true_passes_legal_threshold = cons.consolidated_true_ebit.num >= 0;
        return Some(RatiosAndCoverageOutputs {
            reported_eps,
            consolidated_true_eps,
            overstatement_per_share,
            reported_fixed_charge_coverage: None,
            true_fixed_charge_coverage: None,
            reported_passes_legal_threshold,
            true_passes_legal_threshold,
        });
    }

    let Ok(rcov) = reduce_rational_i128(parent.parent_reported_ebit, input.parent_fixed_charges)
    else {
        return None;
    };
    let Some(tcov) = reduce_acc_over_product(
        cons.true_ebit_acc,
        input.ownership_den,
        input.parent_fixed_charges,
    ) else {
        return None;
    };
    let reported_passes_legal_threshold = coverage_meets_threshold(
        rcov,
        input.coverage_threshold_num,
        input.coverage_threshold_den,
    );
    let true_passes_legal_threshold = coverage_meets_threshold(
        tcov,
        input.coverage_threshold_num,
        input.coverage_threshold_den,
    );

    Some(RatiosAndCoverageOutputs {
        reported_eps,
        consolidated_true_eps,
        overstatement_per_share,
        reported_fixed_charge_coverage: Some(rcov),
        true_fixed_charge_coverage: Some(tcov),
        reported_passes_legal_threshold,
        true_passes_legal_threshold,
    })
}

/// Evaluates Ch. 33 parent-subsidiary circular surplus-to-dividend laundering,
/// special-dividend surplus stripping, unpaid declared-dividend booking, and
/// legal-list fixed-charge coverage manufacture.
pub fn evaluate_circular_dividend_artifice(
    input: KernelCircularDividendInput,
) -> Result<KernelCircularDividendAudit, CircularDividendKernelError> {
    if input.parent_common_shares == 0 {
        return Err(CircularDividendKernelError::ZeroCommonShares);
    }
    if input.ownership_den == 0
        || input.ownership_num == 0
        || input.ownership_num > input.ownership_den
    {
        return Err(CircularDividendKernelError::InvalidOwnershipFraction);
    }
    if input.coverage_threshold_den == 0
        || input.coverage_threshold_num < input.coverage_threshold_den
    {
        return Err(CircularDividendKernelError::InvalidCoverageThreshold);
    }

    let Some(parent) = compute_parent_reported_outputs(input) else {
        return Err(CircularDividendKernelError::Overflow);
    };
    let Some(cons) = compute_consolidated_outputs(input, parent) else {
        return Err(CircularDividendKernelError::Overflow);
    };
    let Some(ratios) = compute_ratios_and_coverage(input, parent, &cons) else {
        return Err(CircularDividendKernelError::Overflow);
    };

    let round_trip_laundering_detected = parent.round_trip_laundered_component > 0;
    let unpaid_dividend_booking_detected = input.unpaid_declared_dividends_booked > 0;
    let prior_surplus_stripping_detected = cons.prior_surplus_draw_component.num > 0;
    let concealed_sub_loss_detected = cons.concealed_sub_loss_component.num > 0;
    let parent_overstates_current_earnings = cons.total_earnings_overstatement.num > 0;
    let coverage_threshold_manufactured = input.parent_fixed_charges > 0
        && ratios.reported_passes_legal_threshold
        && !ratios.true_passes_legal_threshold;
    let masked_consolidated_deficit = parent.parent_reported_common_earnings >= 0
        && cons.consolidated_true_common_earnings.num < 0;

    Ok(KernelCircularDividendAudit {
        total_booked_sub_dividends: parent.total_booked_sub_dividends,
        round_trip_laundered_component: parent.round_trip_laundered_component,
        net_cash_dividends_ex_round_trip: parent.net_cash_dividends_ex_round_trip,
        parent_share_of_sub_current_earnings: cons.parent_share_of_sub_current_earnings,
        prior_surplus_draw_component: cons.prior_surplus_draw_component,
        concealed_sub_loss_component: cons.concealed_sub_loss_component,
        parent_reported_ebit: parent.parent_reported_ebit,
        parent_reported_common_earnings: parent.parent_reported_common_earnings,
        consolidated_true_ebit: cons.consolidated_true_ebit,
        consolidated_true_common_earnings: cons.consolidated_true_common_earnings,
        total_earnings_overstatement: cons.total_earnings_overstatement,
        reported_eps: ratios.reported_eps,
        consolidated_true_eps: ratios.consolidated_true_eps,
        overstatement_per_share: ratios.overstatement_per_share,
        reported_fixed_charge_coverage: ratios.reported_fixed_charge_coverage,
        true_fixed_charge_coverage: ratios.true_fixed_charge_coverage,
        round_trip_laundering_detected,
        unpaid_dividend_booking_detected,
        prior_surplus_stripping_detected,
        concealed_sub_loss_detected,
        parent_overstates_current_earnings,
        reported_passes_legal_threshold: ratios.reported_passes_legal_threshold,
        true_passes_legal_threshold: ratios.true_passes_legal_threshold,
        coverage_threshold_manufactured,
        masked_consolidated_deficit,
    })
}

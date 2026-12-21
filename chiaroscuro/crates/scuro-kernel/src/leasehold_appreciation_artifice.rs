//! Leasehold appreciation income-padding artifice, reverse appraisal
//! amortization paradox, and par stock-dividend absorption audit (Graham and
//! Dodd, *Security Analysis*, Ch. 33, pp. 438-441: United Cigar Stores Co. of
//! America, 1924-1927).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, U256, abs_i128_to_u128, add_u256_u128, checked_sub_i128_u128,
    checked_sub_u128_to_i128, cmp_u256, mul_u128_wide, reduce_signed_u256_over_u128,
    reduce_u256_over_u128, sub_u256,
};

/// Single-period leasehold appreciation and appraisal-amortization audit input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLeaseholdAppreciationInput {
    /// Common shares outstanding prior to the stock dividend (`> 0`).
    pub opening_common_shares: u128,
    /// Common shares issued as a stock dividend absorbing leasehold appraisal
    /// surplus.
    pub stock_dividend_shares: u128,
    /// Net earnings reported to common stockholders (including credited
    /// leasehold appreciation).
    pub reported_earnings: i128,
    /// Portion of leasehold appraisal appreciation credited directly to
    /// current reported earnings.
    pub leasehold_appreciation_credited_to_income: u128,
    /// Aggregate par value of common stock issued as stock dividends to
    /// capitalize the leasehold surplus.
    pub stock_dividend_par_capitalized: u128,
    /// Original historical cost basis of the leaseholds.
    pub historical_leasehold_cost: u128,
    /// Appraised leasehold valuation (`>= historical_leasehold_cost`).
    pub appraised_leasehold_value: u128,
    /// Cumulative leasehold appreciation already booked in prior periods
    /// (`prior_booked_appreciation + leasehold_appreciation_credited_to_income <= appraised_leasehold_value - historical_leasehold_cost`).
    pub prior_booked_appreciation: u128,
    /// Actual leasehold amortization charged against current operating income
    /// (typically based on historical cost; near zero in United Cigar Stores).
    pub actual_leasehold_amortization_charged: u128,
    /// Remaining contractual lease life in years (`> 0`).
    pub remaining_lease_years: u128,
}

/// Evaluated leasehold appreciation artifice audit across the three-tier
/// earnings ladder: `appraisal_amortized <= cost_basis_corrected <= reported`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct KernelLeaseholdAppreciationAudit {
    /// Ending common shares outstanding (`opening_common_shares + stock_dividend_shares`).
    pub ending_common_shares: u128,
    /// Total appraisal write-up above historical cost
    /// (`appraised_leasehold_value - historical_leasehold_cost`).
    pub appraisal_writeup_above_cost: u128,
    /// Unbooked leasehold appraisal write-up reserve remaining after this period's booking
    /// (`(appraised_leasehold_value - historical_leasehold_cost) - prior_booked_appreciation - leasehold_appreciation_credited_to_income`).
    pub unbooked_appraisal_balance: u128,
    /// Signed discrepancy between stock-dividend par capitalized and credited
    /// leasehold appreciation (`stock_dividend_par_capitalized - leasehold_appreciation_credited_to_income`),
    /// capturing Graham and Dodd's 1925 United Cigar Stores footnote.
    pub appraisal_absorption_discrepancy: i128,
    /// Straight-line annual amortization required if the appraised leasehold
    /// value is recognized (`appraised_leasehold_value / remaining_lease_years`).
    pub required_appraisal_amortization: RationalU128,
    /// Annual appraisal amortization omitted from the income account
    /// (`max(0, appraised_leasehold_value / remaining_lease_years - actual_leasehold_amortization_charged)`).
    pub omitted_appraisal_amortization: RationalU128,
    /// Tier 2 earnings: cost-basis earnings excluding credited leasehold
    /// appreciation (`reported_earnings - leasehold_appreciation_credited_to_income`).
    pub cost_basis_corrected_earnings: i128,
    /// Tier 3 earnings: appraisal-consistent earnings after also deducting
    /// `omitted_appraisal_amortization` (`cost_basis_corrected_earnings - omitted_appraisal_amortization`).
    pub appraisal_amortized_earnings: RationalI128,
    /// Combined two-layer earnings overstatement under appraisal recognition
    /// (`leasehold_appreciation_credited_to_income + omitted_appraisal_amortization`).
    pub total_appraisal_consistent_overstatement: RationalU128,
    /// Reported EPS on ending common shares (`reported_earnings / ending_common_shares`).
    pub reported_eps: RationalI128,
    /// Cost-basis corrected EPS on ending common shares
    /// (`cost_basis_corrected_earnings / ending_common_shares`).
    pub cost_basis_eps: RationalI128,
    /// Cost-basis corrected EPS on pre-dividend opening common shares
    /// (`cost_basis_corrected_earnings / opening_common_shares`).
    pub pre_dividend_cost_basis_eps: RationalI128,
    /// Appraisal-amortized EPS on ending common shares
    /// (`appraisal_amortized_earnings / ending_common_shares`).
    pub appraisal_amortized_eps: RationalI128,
    /// Combined two-layer overstatement per ending share
    /// (`total_appraisal_consistent_overstatement / ending_common_shares`).
    pub total_overstatement_per_share: RationalU128,
    /// True iff `leasehold_appreciation_credited_to_income > 0`.
    pub leasehold_appreciation_padded: bool,
    /// True iff `omitted_appraisal_amortization > 0`.
    pub appraisal_amortization_undercharged: bool,
    /// True iff both layers of Graham and Dodd's Point 6 reversal are active
    /// (leasehold appreciation was credited to income while appraisal
    /// amortization was undercharged).
    pub reverse_sign_paradox_active: bool,
    /// True iff `stock_dividend_par_capitalized != leasehold_appreciation_credited_to_income`.
    pub unexplained_stock_dividend_gap_detected: bool,
    /// True iff `reported_earnings >= 0` while `cost_basis_corrected_earnings < 0`.
    pub masked_cost_basis_loss: bool,
    /// True iff `reported_earnings >= 0` while `appraisal_amortized_earnings < 0`.
    pub masked_appraisal_basis_loss: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_leasehold_appreciation_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeaseholdAppreciationKernelError {
    /// Opening common shares were zero.
    ZeroOpeningCommonShares,
    /// Remaining lease life was zero.
    ZeroRemainingLeaseYears,
    /// Appraised leasehold value was below historical leasehold cost.
    AppraisedValueBelowCost,
    /// Cumulative booked appreciation (`prior + current`) exceeded the appraisal
    /// write-up above historical cost (`appraised_leasehold_value - historical_leasehold_cost`).
    BookedExceedsAppraisalWriteup,
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

fn u256_zero() -> U256 {
    U256 { hi: 0, lo: 0 }
}

fn u256_of_u128(value: u128) -> U256 {
    U256 { hi: 0, lo: value }
}

fn reduce_i128_over_u128(
    value: i128,
    den: u128,
) -> Result<RationalI128, LeaseholdAppreciationKernelError> {
    let mag = abs_i128_to_u128(value);
    let (pos, neg) = if value < 0 {
        (u256_zero(), u256_of_u128(mag))
    } else {
        (u256_of_u128(mag), u256_zero())
    };
    let Some((num, rden)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    Ok(RationalI128 { num, den: rden })
}

fn compute_omitted_amortization_numerator(
    appraised_value: u128,
    actual_amort: u128,
    remaining_years: u128,
) -> Result<u128, LeaseholdAppreciationKernelError> {
    let app_u256 = u256_of_u128(appraised_value);
    let charged_total = mul_u128_wide(actual_amort, remaining_years);
    match cmp_u256(app_u256, charged_total) {
        RatioOrdering::Greater => {
            let Some(diff) = sub_u256(app_u256, charged_total) else {
                return Err(LeaseholdAppreciationKernelError::Overflow);
            };
            Ok(diff.lo)
        }
        RatioOrdering::Less | RatioOrdering::Equal => Ok(0),
    }
}

fn compute_appraisal_earnings_pos_neg(
    cost_basis_corrected_earnings: i128,
    remaining_years: u128,
    omitted_num: u128,
) -> Result<(U256, U256), LeaseholdAppreciationKernelError> {
    let cost_mag = abs_i128_to_u128(cost_basis_corrected_earnings);
    let scaled_cost = mul_u128_wide(cost_mag, remaining_years);
    if cost_basis_corrected_earnings < 0 {
        let Some(neg) = add_u256_u128(scaled_cost, omitted_num) else {
            return Err(LeaseholdAppreciationKernelError::Overflow);
        };
        Ok((u256_zero(), neg))
    } else {
        Ok((scaled_cost, u256_of_u128(omitted_num)))
    }
}

/// Evaluate Graham and Dodd's Ch. 33 United Cigar Stores leasehold
/// appreciation artifice and reverse appraisal-amortization audit.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_leasehold_appreciation_artifice(
    input: KernelLeaseholdAppreciationInput,
) -> Result<KernelLeaseholdAppreciationAudit, LeaseholdAppreciationKernelError> {
    if input.opening_common_shares == 0 {
        return Err(LeaseholdAppreciationKernelError::ZeroOpeningCommonShares);
    }
    if input.remaining_lease_years == 0 {
        return Err(LeaseholdAppreciationKernelError::ZeroRemainingLeaseYears);
    }
    if input.appraised_leasehold_value < input.historical_leasehold_cost {
        return Err(LeaseholdAppreciationKernelError::AppraisedValueBelowCost);
    }

    let appraisal_writeup_above_cost =
        input.appraised_leasehold_value - input.historical_leasehold_cost;
    let Some(total_booked_u256) = add_u256_u128(
        u256_of_u128(input.prior_booked_appreciation),
        input.leasehold_appreciation_credited_to_income,
    ) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let writeup_u256 = u256_of_u128(appraisal_writeup_above_cost);
    match cmp_u256(total_booked_u256, writeup_u256) {
        RatioOrdering::Greater => {
            return Err(LeaseholdAppreciationKernelError::BookedExceedsAppraisalWriteup);
        }
        RatioOrdering::Less | RatioOrdering::Equal => {}
    }

    let Some(ending_common_shares) = input
        .opening_common_shares
        .checked_add(input.stock_dividend_shares)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };

    let appraised_u256 = u256_of_u128(input.appraised_leasehold_value);
    let unbooked_appraisal_balance = appraisal_writeup_above_cost - total_booked_u256.lo;

    let Some(appraisal_absorption_discrepancy) = checked_sub_u128_to_i128(
        input.stock_dividend_par_capitalized,
        input.leasehold_appreciation_credited_to_income,
    ) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };

    let Some(cost_basis_corrected_earnings) = checked_sub_i128_u128(
        input.reported_earnings,
        input.leasehold_appreciation_credited_to_income,
    ) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };

    let Some((req_num, req_den)) =
        reduce_u256_over_u128(appraised_u256, input.remaining_lease_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let required_appraisal_amortization = RationalU128 {
        num: req_num,
        den: req_den,
    };

    let omitted_num = match compute_omitted_amortization_numerator(
        input.appraised_leasehold_value,
        input.actual_leasehold_amortization_charged,
        input.remaining_lease_years,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some((om_num, om_den)) =
        reduce_u256_over_u128(u256_of_u128(omitted_num), input.remaining_lease_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let omitted_appraisal_amortization = RationalU128 {
        num: om_num,
        den: om_den,
    };

    let (app_pos, app_neg) = match compute_appraisal_earnings_pos_neg(
        cost_basis_corrected_earnings,
        input.remaining_lease_years,
        omitted_num,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let Some((ae_num, ae_den)) =
        reduce_signed_u256_over_u128(app_pos, app_neg, input.remaining_lease_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let appraisal_amortized_earnings = RationalI128 {
        num: ae_num,
        den: ae_den,
    };

    let app_income_scaled = mul_u128_wide(
        input.leasehold_appreciation_credited_to_income,
        input.remaining_lease_years,
    );
    let Some(tot_over_num) = add_u256_u128(app_income_scaled, omitted_num) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let Some((to_num, to_den)) = reduce_u256_over_u128(tot_over_num, input.remaining_lease_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let total_appraisal_consistent_overstatement = RationalU128 {
        num: to_num,
        den: to_den,
    };

    let reported_eps = match reduce_i128_over_u128(input.reported_earnings, ending_common_shares) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let cost_basis_eps =
        match reduce_i128_over_u128(cost_basis_corrected_earnings, ending_common_shares) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let pre_dividend_cost_basis_eps =
        match reduce_i128_over_u128(cost_basis_corrected_earnings, input.opening_common_shares) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let Some(shares_times_years) = ending_common_shares.checked_mul(input.remaining_lease_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let Some((aeps_num, aeps_den)) =
        reduce_signed_u256_over_u128(app_pos, app_neg, shares_times_years)
    else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let appraisal_amortized_eps = RationalI128 {
        num: aeps_num,
        den: aeps_den,
    };

    let Some((tops_num, tops_den)) = reduce_u256_over_u128(tot_over_num, shares_times_years) else {
        return Err(LeaseholdAppreciationKernelError::Overflow);
    };
    let total_overstatement_per_share = RationalU128 {
        num: tops_num,
        den: tops_den,
    };

    let leasehold_appreciation_padded = input.leasehold_appreciation_credited_to_income > 0;
    let appraisal_amortization_undercharged = omitted_num > 0;
    let reverse_sign_paradox_active =
        leasehold_appreciation_padded && appraisal_amortization_undercharged;
    let unexplained_stock_dividend_gap_detected =
        input.stock_dividend_par_capitalized != input.leasehold_appreciation_credited_to_income;
    let masked_cost_basis_loss = input.reported_earnings >= 0 && cost_basis_corrected_earnings < 0;
    let masked_appraisal_basis_loss =
        input.reported_earnings >= 0 && appraisal_amortized_earnings.num < 0;

    Ok(KernelLeaseholdAppreciationAudit {
        ending_common_shares,
        appraisal_writeup_above_cost,
        unbooked_appraisal_balance,
        appraisal_absorption_discrepancy,
        required_appraisal_amortization,
        omitted_appraisal_amortization,
        cost_basis_corrected_earnings,
        appraisal_amortized_earnings,
        total_appraisal_consistent_overstatement,
        reported_eps,
        cost_basis_eps,
        pre_dividend_cost_basis_eps,
        appraisal_amortized_eps,
        total_overstatement_per_share,
        leasehold_appreciation_padded,
        appraisal_amortization_undercharged,
        reverse_sign_paradox_active,
        unexplained_stock_dividend_gap_detected,
        masked_cost_basis_loss,
        masked_appraisal_basis_loss,
    })
}

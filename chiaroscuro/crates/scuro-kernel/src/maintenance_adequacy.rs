//! Railroad (Form I) and public-utility (Form II) maintenance and depreciation
//! adequacy normalization against a caller-supplied gross-revenue standard
//! (Graham and Dodd, *Security Analysis*, Ch. 49, pp. 654-661).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, add_u256, checked_sub_i128_u128, cmp_u256,
    mul_u128_wide, reduce_signed_u256_over_u128, reduce_u256_over_u128,
};

/// Single-period maintenance and depreciation adequacy audit input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelMaintenanceAdequacyInput {
    /// Gross operating revenues (`> 0`).
    pub gross_revenues: u128,
    /// Primary maintenance expenditure (e.g., maintenance of way and structures
    /// for railroads, or plant maintenance for utilities).
    pub maintenance_primary: u128,
    /// Secondary maintenance expenditure (e.g., maintenance of equipment for
    /// railroads, or distribution maintenance).
    pub maintenance_secondary: u128,
    /// Annual depreciation or retirement-reserve charge included in operating
    /// expenses.
    pub depreciation_charge: u128,
    /// Reported railway or utility operating income (net after taxes and
    /// reported upkeep charges).
    pub reported_operating_income: i128,
    /// Annual fixed charges (bond interest, lease rentals, and subsidiary
    /// preferred dividends per Form I / Form II).
    pub fixed_charges: u128,
    /// Annual parent preferred dividend requirements.
    pub preferred_dividends: u128,
    /// Common shares outstanding (`> 0`).
    pub common_shares: u128,
    /// Caller-supplied standard upkeep-to-gross numerator (`<= standard_ratio_den`).
    pub standard_ratio_num: u128,
    /// Caller-supplied standard upkeep-to-gross denominator (`> 0`).
    pub standard_ratio_den: u128,
}

/// Evaluated Form I / Form II maintenance and depreciation adequacy audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct KernelMaintenanceAdequacyAudit {
    /// Combined reported upkeep (`maintenance_primary + maintenance_secondary + depreciation_charge`).
    pub actual_total_upkeep: u128,
    /// Actual combined upkeep ratio (`actual_total_upkeep / gross_revenues`).
    pub actual_upkeep_to_gross: RationalU128,
    /// Reported operating margin (`reported_operating_income / gross_revenues`).
    pub actual_operating_margin: RationalI128,
    /// Required upkeep at the standard gross-revenue ratio
    /// (`gross_revenues * standard_ratio_num / standard_ratio_den`).
    pub standard_upkeep_required: RationalU128,
    /// Signed upkeep variance (`actual_total_upkeep - standard_upkeep_required`);
    /// negative indicates under-maintenance (deferred maintenance), positive
    /// indicates over-maintenance (conservative reserve).
    pub maintenance_variance: RationalI128,
    /// Operating income normalized to standard upkeep
    /// (`reported_operating_income + maintenance_variance`).
    pub normalized_operating_income: RationalI128,
    /// Normalized operating margin (`normalized_operating_income / gross_revenues`).
    pub normalized_operating_margin: RationalI128,
    /// Reported balance for common (`reported_operating_income - fixed_charges - preferred_dividends`).
    pub reported_balance_for_common: i128,
    /// Normalized balance for common (`normalized_operating_income - fixed_charges - preferred_dividends`).
    pub normalized_balance_for_common: RationalI128,
    /// Reported earnings per common share (`reported_balance_for_common / common_shares`).
    pub reported_common_eps: RationalI128,
    /// Normalized earnings per common share (`normalized_balance_for_common / common_shares`).
    pub normalized_common_eps: RationalI128,
    /// Reported fixed-charge coverage (`reported_operating_income / fixed_charges`),
    /// or `None` when `fixed_charges == 0`.
    pub reported_fixed_charge_coverage: Option<RationalI128>,
    /// Normalized fixed-charge coverage (`normalized_operating_income / fixed_charges`),
    /// or `None` when `fixed_charges == 0`.
    pub normalized_fixed_charge_coverage: Option<RationalI128>,
    /// Reported overall coverage (`reported_operating_income / (fixed_charges + preferred_dividends)`),
    /// or `None` when `fixed_charges + preferred_dividends == 0`.
    pub reported_overall_coverage: Option<RationalI128>,
    /// Normalized overall coverage (`normalized_operating_income / (fixed_charges + preferred_dividends)`),
    /// or `None` when `fixed_charges + preferred_dividends == 0`.
    pub normalized_overall_coverage: Option<RationalI128>,
    /// True iff `actual_total_upkeep < standard_upkeep_required` (deferred maintenance).
    pub under_maintained: bool,
    /// True iff `actual_total_upkeep > standard_upkeep_required` (conservative upkeep).
    pub over_maintained: bool,
    /// True iff `reported_operating_income >= 0` while `normalized_operating_income < 0`.
    pub deferred_maintenance_masks_operating_deficit: bool,
    /// True iff `reported_balance_for_common >= 0` while `normalized_balance_for_common < 0`.
    pub deferred_maintenance_masks_common_deficit: bool,
    /// True iff `fixed_charges > 0`, reported operating income covers `fixed_charges`,
    /// and normalized operating income falls strictly below `fixed_charges`.
    pub deferred_maintenance_manufactures_fixed_coverage: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_maintenance_adequacy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MaintenanceAdequacyKernelError {
    /// Gross revenues were zero.
    ZeroGrossRevenues,
    /// Standard ratio denominator was zero.
    ZeroStandardRatioDen,
    /// Standard ratio numerator exceeded its denominator (`> 1`).
    StandardRatioExceedsOne,
    /// Common share count was zero.
    ZeroCommonShares,
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

struct CoverageOutputs {
    reported_fixed: Option<RationalI128>,
    normalized_fixed: Option<RationalI128>,
    reported_overall: Option<RationalI128>,
    normalized_overall: Option<RationalI128>,
    manufactures_fixed_coverage: bool,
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
) -> Result<RationalI128, MaintenanceAdequacyKernelError> {
    let mag = abs_i128_to_u128(value);
    let (pos, neg) = if value < 0 {
        (u256_zero(), u256_of_u128(mag))
    } else {
        (u256_of_u128(mag), u256_zero())
    };
    let Some((num, rden)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    Ok(RationalI128 { num, den: rden })
}

fn scale_i128_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    let prod = mul_u128_wide(mag, factor);
    if value < 0 {
        SignedAcc256 {
            pos: u256_zero(),
            neg: prod,
        }
    } else {
        SignedAcc256 {
            pos: prod,
            neg: u256_zero(),
        }
    }
}

#[allow(clippy::question_mark)]
fn acc_add_pos_sub_neg(base: SignedAcc256, add_pos: U256, add_neg: U256) -> Option<SignedAcc256> {
    let Some(pos) = add_u256(base.pos, add_pos) else {
        return None;
    };
    let Some(neg) = add_u256(base.neg, add_neg) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

#[allow(clippy::question_mark)]
fn compute_coverage_outputs(
    reported_op: i128,
    norm_op_acc: SignedAcc256,
    standard_ratio_den: u128,
    fixed_charges: u128,
    total_prior: u128,
) -> Result<CoverageOutputs, MaintenanceAdequacyKernelError> {
    let (reported_fixed, normalized_fixed, manufactures_fixed_coverage) = if fixed_charges == 0 {
        (None, None, false)
    } else {
        let rep_f = match reduce_i128_over_u128(reported_op, fixed_charges) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let Some(fden) = fixed_charges.checked_mul(standard_ratio_den) else {
            return Err(MaintenanceAdequacyKernelError::Overflow);
        };
        let Some((nf_num, nf_den)) =
            reduce_signed_u256_over_u128(norm_op_acc.pos, norm_op_acc.neg, fden)
        else {
            return Err(MaintenanceAdequacyKernelError::Overflow);
        };
        let rep_covers = reported_op >= 0 && abs_i128_to_u128(reported_op) >= fixed_charges;
        let fixed_scaled = mul_u128_wide(fixed_charges, standard_ratio_den);
        let Some(neg_plus_fixed) = add_u256(norm_op_acc.neg, fixed_scaled) else {
            return Err(MaintenanceAdequacyKernelError::Overflow);
        };
        let norm_below_fixed = match cmp_u256(norm_op_acc.pos, neg_plus_fixed) {
            RatioOrdering::Less => true,
            RatioOrdering::Equal | RatioOrdering::Greater => false,
        };
        (
            Some(rep_f),
            Some(RationalI128 {
                num: nf_num,
                den: nf_den,
            }),
            rep_covers && norm_below_fixed,
        )
    };

    let (reported_overall, normalized_overall) = if total_prior == 0 {
        (None, None)
    } else {
        let rep_o = match reduce_i128_over_u128(reported_op, total_prior) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let Some(oden) = total_prior.checked_mul(standard_ratio_den) else {
            return Err(MaintenanceAdequacyKernelError::Overflow);
        };
        let Some((no_num, no_den)) =
            reduce_signed_u256_over_u128(norm_op_acc.pos, norm_op_acc.neg, oden)
        else {
            return Err(MaintenanceAdequacyKernelError::Overflow);
        };
        (
            Some(rep_o),
            Some(RationalI128 {
                num: no_num,
                den: no_den,
            }),
        )
    };

    Ok(CoverageOutputs {
        reported_fixed,
        normalized_fixed,
        reported_overall,
        normalized_overall,
        manufactures_fixed_coverage,
    })
}

/// Evaluates Graham and Dodd's Ch. 49 Form I / Form II maintenance and
/// depreciation adequacy audit and normalizes operating income, coverage, and
/// common EPS.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_maintenance_adequacy(
    input: KernelMaintenanceAdequacyInput,
) -> Result<KernelMaintenanceAdequacyAudit, MaintenanceAdequacyKernelError> {
    if input.gross_revenues == 0 {
        return Err(MaintenanceAdequacyKernelError::ZeroGrossRevenues);
    }
    if input.standard_ratio_den == 0 {
        return Err(MaintenanceAdequacyKernelError::ZeroStandardRatioDen);
    }
    if input.standard_ratio_num > input.standard_ratio_den {
        return Err(MaintenanceAdequacyKernelError::StandardRatioExceedsOne);
    }
    if input.common_shares == 0 {
        return Err(MaintenanceAdequacyKernelError::ZeroCommonShares);
    }

    let Some(maint_sum) = input
        .maintenance_primary
        .checked_add(input.maintenance_secondary)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let Some(actual_total_upkeep) = maint_sum.checked_add(input.depreciation_charge) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };

    let Some((aug_num, aug_den)) =
        reduce_u256_over_u128(u256_of_u128(actual_total_upkeep), input.gross_revenues)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let actual_upkeep_to_gross = RationalU128 {
        num: aug_num,
        den: aug_den,
    };

    let actual_operating_margin =
        match reduce_i128_over_u128(input.reported_operating_income, input.gross_revenues) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let std_num_wide = mul_u128_wide(input.gross_revenues, input.standard_ratio_num);
    let Some((su_num, su_den)) = reduce_u256_over_u128(std_num_wide, input.standard_ratio_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let standard_upkeep_required = RationalU128 {
        num: su_num,
        den: su_den,
    };

    let actual_scaled = mul_u128_wide(actual_total_upkeep, input.standard_ratio_den);
    let Some((mv_num, mv_den)) =
        reduce_signed_u256_over_u128(actual_scaled, std_num_wide, input.standard_ratio_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let maintenance_variance = RationalI128 {
        num: mv_num,
        den: mv_den,
    };

    let rep_scaled = scale_i128_acc(input.reported_operating_income, input.standard_ratio_den);
    let Some(norm_op_acc) = acc_add_pos_sub_neg(rep_scaled, actual_scaled, std_num_wide) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let Some((norm_op_num, norm_op_den)) =
        reduce_signed_u256_over_u128(norm_op_acc.pos, norm_op_acc.neg, input.standard_ratio_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let normalized_operating_income = RationalI128 {
        num: norm_op_num,
        den: norm_op_den,
    };

    let Some(margin_den) = input.gross_revenues.checked_mul(input.standard_ratio_den) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let Some((norm_margin_num, norm_margin_den)) =
        reduce_signed_u256_over_u128(norm_op_acc.pos, norm_op_acc.neg, margin_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let normalized_operating_margin = RationalI128 {
        num: norm_margin_num,
        den: norm_margin_den,
    };

    let Some(total_prior) = input.fixed_charges.checked_add(input.preferred_dividends) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let Some(reported_balance_for_common) =
        checked_sub_i128_u128(input.reported_operating_income, total_prior)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };

    let prior_scaled = mul_u128_wide(total_prior, input.standard_ratio_den);
    let Some(norm_com_neg) = add_u256(norm_op_acc.neg, prior_scaled) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let norm_com_acc = SignedAcc256 {
        pos: norm_op_acc.pos,
        neg: norm_com_neg,
    };
    let Some((norm_common_num, norm_common_den)) =
        reduce_signed_u256_over_u128(norm_com_acc.pos, norm_com_acc.neg, input.standard_ratio_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let normalized_balance_for_common = RationalI128 {
        num: norm_common_num,
        den: norm_common_den,
    };

    let reported_common_eps =
        match reduce_i128_over_u128(reported_balance_for_common, input.common_shares) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let Some(eps_den) = input.common_shares.checked_mul(input.standard_ratio_den) else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let Some((neps_num, neps_den)) =
        reduce_signed_u256_over_u128(norm_com_acc.pos, norm_com_acc.neg, eps_den)
    else {
        return Err(MaintenanceAdequacyKernelError::Overflow);
    };
    let normalized_common_eps = RationalI128 {
        num: neps_num,
        den: neps_den,
    };

    let cov = match compute_coverage_outputs(
        input.reported_operating_income,
        norm_op_acc,
        input.standard_ratio_den,
        input.fixed_charges,
        total_prior,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let under_maintained = maintenance_variance.num < 0;
    let over_maintained = maintenance_variance.num > 0;
    let deferred_maintenance_masks_operating_deficit =
        input.reported_operating_income >= 0 && normalized_operating_income.num < 0;
    let deferred_maintenance_masks_common_deficit =
        reported_balance_for_common >= 0 && normalized_balance_for_common.num < 0;

    Ok(KernelMaintenanceAdequacyAudit {
        actual_total_upkeep,
        actual_upkeep_to_gross,
        actual_operating_margin,
        standard_upkeep_required,
        maintenance_variance,
        normalized_operating_income,
        normalized_operating_margin,
        reported_balance_for_common,
        normalized_balance_for_common,
        reported_common_eps,
        normalized_common_eps,
        reported_fixed_charge_coverage: cov.reported_fixed,
        normalized_fixed_charge_coverage: cov.normalized_fixed,
        reported_overall_coverage: cov.reported_overall,
        normalized_overall_coverage: cov.normalized_overall,
        under_maintained,
        over_maintained,
        deferred_maintenance_masks_operating_deficit,
        deferred_maintenance_masks_common_deficit,
        deferred_maintenance_manufactures_fixed_coverage: cov.manufactures_fixed_coverage,
    })
}

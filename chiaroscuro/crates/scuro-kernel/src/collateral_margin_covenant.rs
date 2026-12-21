//! Ch. 19 (pp. 247-248): Investment-trust and collateralized-portfolio
//! asset-margin maintenance covenants, forced-liquidation debt-retirement
//! amplification (`1 / (m - 1)`), insolvency liquidation impossibility
//! (Reynolds Investing / Guardian Investors, fn. 6), and dual dividend /
//! new-debt issuance ceilings (Affiliated Fund, General Public Service,
//! American European Securities, General American Investors, Niagara Shares,
//! Domestic and Foreign Investors, Central States Electric).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::wide::{
    RatioOrdering, checked_sub_u128_to_i128, cmp_u256, mul_u128_wide, reduce_u256_over_u128,
    sub_u256,
};

/// Strictly price-free balance-sheet and indenture inputs for
/// [`evaluate_collateral_margin_covenant`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCollateralMarginInput {
    /// Appraised or reported portfolio asset value `A`.
    pub portfolio_asset_value: u128,
    /// Aggregate outstanding funded debt `D`.
    pub funded_debt: u128,
    /// Maintenance asset-to-debt coverage numerator (`maintenance_ratio > 1`).
    pub maintenance_ratio_num: u128,
    /// Maintenance asset-to-debt coverage denominator (`> 0`).
    pub maintenance_ratio_den: u128,
    /// Dividend-gating asset-to-debt coverage numerator (`dividend_ratio >= maintenance_ratio`).
    pub dividend_ratio_num: u128,
    /// Dividend-gating asset-to-debt coverage denominator (`> 0`).
    pub dividend_ratio_den: u128,
    /// Additional-debt issuance coverage numerator (`issuance_ratio >= maintenance_ratio`).
    pub issuance_ratio_num: u128,
    /// Additional-debt issuance coverage denominator (`> 0`).
    pub issuance_ratio_den: u128,
}

/// Verified outputs from [`evaluate_collateral_margin_covenant`].
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCollateralMarginAudit {
    /// Net portfolio equity (`portfolio_asset_value - funded_debt`).
    pub net_asset_equity: i128,
    /// Current asset-to-debt coverage (`None` iff `funded_debt == 0`).
    pub current_asset_coverage: Option<RationalU128>,
    /// Minimum fresh equity injection `max(0, m_maint * D - A)` to satisfy maintenance.
    pub maintenance_shortfall_equity_cure: RationalU128,
    /// Minimum par asset liquidation and debt retirement `max(0, (m_maint * D - A) / (m_maint - 1))`
    /// (`None` iff `funded_debt > 0` and `portfolio_asset_value <= funded_debt`).
    pub required_liquidation_debt_retirement: Option<RationalU128>,
    /// Post-liquidation portfolio assets `A - S_min` (`None` iff liquidation cure is infeasible).
    pub post_liquidation_assets: Option<RationalU128>,
    /// Post-liquidation funded debt `D - S_min` (`None` iff liquidation cure is infeasible).
    pub post_liquidation_debt: Option<RationalU128>,
    /// Maximum cash dividend preserving `dividend_ratio`: `max(0, A - m_div * D)`.
    pub max_safe_dividend: RationalU128,
    /// Maximum new par debt preserving `issuance_ratio` when proceeds stay in the portfolio:
    /// `max(0, (A - m_iss * D) / (m_iss - 1))`.
    pub max_new_debt_issuance: RationalU128,
    /// True iff `A < m_maint * D`.
    pub maintenance_breached: bool,
    /// True iff `A < D` (underwater / insolvent collateral pool).
    pub underwater_insolvent: bool,
    /// True iff par asset liquidation can restore or maintain `m_maint` (`D == 0 || A > D`).
    pub liquidation_cure_feasible: bool,
    /// True iff `max_safe_dividend == 0` (no positive cash dividend is permitted).
    pub dividend_distribution_blocked: bool,
    /// True iff `max_new_debt_issuance == 0` (no positive new debt issue is permitted).
    pub new_debt_issuance_blocked: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_collateral_margin_covenant`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollateralMarginKernelError {
    /// Maintenance ratio must be strictly greater than `1` (`den > 0 && num > den`).
    InvalidMaintenanceRatio,
    /// Dividend-gating ratio must have positive denominator and be `>= maintenance_ratio`.
    InvalidDividendRatio,
    /// New-debt issuance ratio must have positive denominator and be `>= maintenance_ratio`.
    InvalidIssuanceRatio,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

struct CureOutputs {
    shortfall: RationalU128,
    required_liquidation: Option<RationalU128>,
    post_assets: Option<RationalU128>,
    post_debt: Option<RationalU128>,
    maintenance_breached: bool,
}

struct HeadroomOutputs {
    max_safe_dividend: RationalU128,
    max_new_debt_issuance: RationalU128,
}

#[allow(clippy::question_mark)]
fn ratio_lt(a_num: u128, a_den: u128, b_num: u128, b_den: u128) -> bool {
    let lhs = mul_u128_wide(a_num, b_den);
    let rhs = mul_u128_wide(b_num, a_den);
    cmp_u256(lhs, rhs) == RatioOrdering::Less
}

#[allow(clippy::question_mark)]
fn compute_cure_outputs(input: KernelCollateralMarginInput) -> Option<CureOutputs> {
    let asset_scaled = mul_u128_wide(input.portfolio_asset_value, input.maintenance_ratio_den);
    let req_scaled = mul_u128_wide(input.funded_debt, input.maintenance_ratio_num);
    let breached = cmp_u256(asset_scaled, req_scaled) == RatioOrdering::Less;
    if !breached {
        return Some(CureOutputs {
            shortfall: RationalU128 { num: 0, den: 1 },
            required_liquidation: Some(RationalU128 { num: 0, den: 1 }),
            post_assets: Some(RationalU128 {
                num: input.portfolio_asset_value,
                den: 1,
            }),
            post_debt: Some(RationalU128 {
                num: input.funded_debt,
                den: 1,
            }),
            maintenance_breached: false,
        });
    }

    let Some(shortfall_w) = sub_u256(req_scaled, asset_scaled) else {
        return None;
    };
    let Some((sf_num, sf_den)) = reduce_u256_over_u128(shortfall_w, input.maintenance_ratio_den)
    else {
        return None;
    };
    let shortfall = RationalU128 {
        num: sf_num,
        den: sf_den,
    };

    if input.portfolio_asset_value <= input.funded_debt {
        return Some(CureOutputs {
            shortfall,
            required_liquidation: None,
            post_assets: None,
            post_debt: None,
            maintenance_breached: true,
        });
    }

    let margin_excess_den = input.maintenance_ratio_num - input.maintenance_ratio_den;
    let Some((liq_num, liq_den)) = reduce_u256_over_u128(shortfall_w, margin_excess_den) else {
        return None;
    };
    let equity_u128 = input.portfolio_asset_value - input.funded_debt;
    let post_assets_w = mul_u128_wide(equity_u128, input.maintenance_ratio_num);
    let Some((assets_num, assets_den)) = reduce_u256_over_u128(post_assets_w, margin_excess_den)
    else {
        return None;
    };
    let post_debt_w = mul_u128_wide(equity_u128, input.maintenance_ratio_den);
    let Some((debt_num, debt_den)) = reduce_u256_over_u128(post_debt_w, margin_excess_den) else {
        return None;
    };

    Some(CureOutputs {
        shortfall,
        required_liquidation: Some(RationalU128 {
            num: liq_num,
            den: liq_den,
        }),
        post_assets: Some(RationalU128 {
            num: assets_num,
            den: assets_den,
        }),
        post_debt: Some(RationalU128 {
            num: debt_num,
            den: debt_den,
        }),
        maintenance_breached: true,
    })
}

#[allow(clippy::question_mark)]
fn compute_headroom_outputs(input: KernelCollateralMarginInput) -> Option<HeadroomOutputs> {
    let div_asset_w = mul_u128_wide(input.portfolio_asset_value, input.dividend_ratio_den);
    let div_req_w = mul_u128_wide(input.funded_debt, input.dividend_ratio_num);
    let max_safe_dividend = if cmp_u256(div_req_w, div_asset_w) == RatioOrdering::Less {
        let Some(excess_w) = sub_u256(div_asset_w, div_req_w) else {
            return None;
        };
        let Some((num, den)) = reduce_u256_over_u128(excess_w, input.dividend_ratio_den) else {
            return None;
        };
        RationalU128 { num, den }
    } else {
        RationalU128 { num: 0, den: 1 }
    };

    let iss_asset_w = mul_u128_wide(input.portfolio_asset_value, input.issuance_ratio_den);
    let iss_req_w = mul_u128_wide(input.funded_debt, input.issuance_ratio_num);
    let max_new_debt_issuance = if cmp_u256(iss_req_w, iss_asset_w) == RatioOrdering::Less {
        let Some(excess_w) = sub_u256(iss_asset_w, iss_req_w) else {
            return None;
        };
        let iss_excess_den = input.issuance_ratio_num - input.issuance_ratio_den;
        let Some((num, den)) = reduce_u256_over_u128(excess_w, iss_excess_den) else {
            return None;
        };
        RationalU128 { num, den }
    } else {
        RationalU128 { num: 0, den: 1 }
    };

    Some(HeadroomOutputs {
        max_safe_dividend,
        max_new_debt_issuance,
    })
}

/// Evaluates Ch. 19 collateralized-portfolio asset-margin maintenance,
/// forced-liquidation cure, dividend-gating headroom, and additional-debt
/// issuance capacity using exact 256-bit rational arithmetic.
pub fn evaluate_collateral_margin_covenant(
    input: KernelCollateralMarginInput,
) -> Result<KernelCollateralMarginAudit, CollateralMarginKernelError> {
    if input.maintenance_ratio_den == 0
        || input.maintenance_ratio_num <= input.maintenance_ratio_den
    {
        return Err(CollateralMarginKernelError::InvalidMaintenanceRatio);
    }
    if input.dividend_ratio_den == 0
        || ratio_lt(
            input.dividend_ratio_num,
            input.dividend_ratio_den,
            input.maintenance_ratio_num,
            input.maintenance_ratio_den,
        )
    {
        return Err(CollateralMarginKernelError::InvalidDividendRatio);
    }
    if input.issuance_ratio_den == 0
        || ratio_lt(
            input.issuance_ratio_num,
            input.issuance_ratio_den,
            input.maintenance_ratio_num,
            input.maintenance_ratio_den,
        )
    {
        return Err(CollateralMarginKernelError::InvalidIssuanceRatio);
    }

    let Some(net_asset_equity) =
        checked_sub_u128_to_i128(input.portfolio_asset_value, input.funded_debt)
    else {
        return Err(CollateralMarginKernelError::Overflow);
    };

    let current_asset_coverage = if input.funded_debt == 0 {
        None
    } else {
        let Ok(cov) = reduce_rational_u128(input.portfolio_asset_value, input.funded_debt) else {
            return Err(CollateralMarginKernelError::Overflow);
        };
        Some(cov)
    };

    let Some(cure) = compute_cure_outputs(input) else {
        return Err(CollateralMarginKernelError::Overflow);
    };
    let Some(headroom) = compute_headroom_outputs(input) else {
        return Err(CollateralMarginKernelError::Overflow);
    };

    let underwater_insolvent = input.portfolio_asset_value < input.funded_debt;
    let liquidation_cure_feasible = cure.required_liquidation.is_some();
    let dividend_distribution_blocked = headroom.max_safe_dividend.num == 0;
    let new_debt_issuance_blocked = headroom.max_new_debt_issuance.num == 0;

    Ok(KernelCollateralMarginAudit {
        net_asset_equity,
        current_asset_coverage,
        maintenance_shortfall_equity_cure: cure.shortfall,
        required_liquidation_debt_retirement: cure.required_liquidation,
        post_liquidation_assets: cure.post_assets,
        post_liquidation_debt: cure.post_debt,
        max_safe_dividend: headroom.max_safe_dividend,
        max_new_debt_issuance: headroom.max_new_debt_issuance,
        maintenance_breached: cure.maintenance_breached,
        underwater_insolvent,
        liquidation_cure_feasible,
        dividend_distribution_blocked,
        new_debt_issuance_blocked,
    })
}

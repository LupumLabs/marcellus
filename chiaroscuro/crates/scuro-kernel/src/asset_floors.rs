//! Three-tier tangible asset floors and scaled liquidating-value bounds
//! (Graham and Dodd, *Security Analysis*, Ch. 42-43, pp. 548-561).

use crate::wide::checked_sub_u128_to_i128;

/// Common-scale non-negative balance-sheet inputs for deriving asset floors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelAssetFloorsInput {
    pub cash_assets: u128,
    pub receivables: u128,
    pub inventories: u128,
    pub other_current_assets: u128,
    pub net_fixed_and_misc_tangible_assets: u128,
    pub intangible_assets: u128,
    pub trade_and_accrued_current_liabilities: u128,
    pub short_term_debt: u128,
    pub non_current_liabilities: u128,
    pub prior_equity_claims: u128,
}

/// Derived Graham and Dodd asset-floor ladder on common-scale integers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelAssetFloors {
    pub cash_assets: u128,
    pub receivables: u128,
    pub inventories: u128,
    pub other_current_assets: u128,
    pub net_fixed_and_misc_tangible_assets: u128,
    pub intangible_assets: u128,
    pub trade_and_accrued_current_liabilities: u128,
    pub short_term_debt: u128,
    pub non_current_liabilities: u128,
    pub prior_equity_claims: u128,
    pub total_current_assets: u128,
    pub total_tangible_assets: u128,
    pub total_assets: u128,
    pub total_current_liabilities: u128,
    pub total_liabilities: u128,
    pub total_prior_claims: u128,
    pub net_working_capital: i128,
    pub quick_working_capital: i128,
    pub cash_asset_value: i128,
    pub net_current_asset_value: i128,
    pub net_tangible_asset_value: i128,
    pub common_book_equity: i128,
}

/// Caller-supplied realization weights scaled by `scale` (`0 <= weight <= scale`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRealizationWeights {
    pub scale: u128,
    pub cash_assets: u128,
    pub receivables: u128,
    pub inventories: u128,
    pub other_current_assets: u128,
    pub net_fixed_and_misc_tangible_assets: u128,
    pub intangible_assets: u128,
}

/// Why asset-floor or liquidating-value computation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssetFloorsKernelError {
    InvalidRealizationWeights,
    Overflow,
}

fn sub_u128_or_overflow(lhs: u128, rhs: u128) -> Result<i128, AssetFloorsKernelError> {
    let Some(diff) = checked_sub_u128_to_i128(lhs, rhs) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    Ok(diff)
}

/// Derive all Graham and Dodd asset-floor and working-capital rungs exactly.
pub fn compute_asset_floors(
    input: &KernelAssetFloorsInput,
) -> Result<KernelAssetFloors, AssetFloorsKernelError> {
    let Some(cash_and_recv) = input.cash_assets.checked_add(input.receivables) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(curr_with_inv) = cash_and_recv.checked_add(input.inventories) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(total_current_assets) = curr_with_inv.checked_add(input.other_current_assets) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(total_tangible_assets) =
        total_current_assets.checked_add(input.net_fixed_and_misc_tangible_assets)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(total_assets) = total_tangible_assets.checked_add(input.intangible_assets) else {
        return Err(AssetFloorsKernelError::Overflow);
    };

    let Some(total_current_liabilities) = input
        .trade_and_accrued_current_liabilities
        .checked_add(input.short_term_debt)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(total_liabilities) =
        total_current_liabilities.checked_add(input.non_current_liabilities)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(total_prior_claims) = total_liabilities.checked_add(input.prior_equity_claims) else {
        return Err(AssetFloorsKernelError::Overflow);
    };

    let net_working_capital =
        sub_u128_or_overflow(total_current_assets, total_current_liabilities)?;
    let quick_working_capital = sub_u128_or_overflow(cash_and_recv, total_current_liabilities)?;
    let cash_asset_value = sub_u128_or_overflow(input.cash_assets, total_prior_claims)?;
    let net_current_asset_value = sub_u128_or_overflow(total_current_assets, total_prior_claims)?;
    let net_tangible_asset_value = sub_u128_or_overflow(total_tangible_assets, total_prior_claims)?;
    let common_book_equity = sub_u128_or_overflow(total_assets, total_prior_claims)?;

    Ok(KernelAssetFloors {
        cash_assets: input.cash_assets,
        receivables: input.receivables,
        inventories: input.inventories,
        other_current_assets: input.other_current_assets,
        net_fixed_and_misc_tangible_assets: input.net_fixed_and_misc_tangible_assets,
        intangible_assets: input.intangible_assets,
        trade_and_accrued_current_liabilities: input.trade_and_accrued_current_liabilities,
        short_term_debt: input.short_term_debt,
        non_current_liabilities: input.non_current_liabilities,
        prior_equity_claims: input.prior_equity_claims,
        total_current_assets,
        total_tangible_assets,
        total_assets,
        total_current_liabilities,
        total_liabilities,
        total_prior_claims,
        net_working_capital,
        quick_working_capital,
        cash_asset_value,
        net_current_asset_value,
        net_tangible_asset_value,
        common_book_equity,
    })
}

/// Validate realization weights and compute exact scaled liquidating value:
/// `sum(asset_i * weight_i) - total_prior_claims * scale`.
pub fn compute_scaled_liquidating_value(
    floors: &KernelAssetFloors,
    weights: &KernelRealizationWeights,
) -> Result<i128, AssetFloorsKernelError> {
    if weights.scale == 0
        || weights.cash_assets > weights.scale
        || weights.receivables > weights.scale
        || weights.inventories > weights.scale
        || weights.other_current_assets > weights.scale
        || weights.net_fixed_and_misc_tangible_assets > weights.scale
        || weights.intangible_assets > weights.scale
    {
        return Err(AssetFloorsKernelError::InvalidRealizationWeights);
    }

    let Some(w_cash) = floors.cash_assets.checked_mul(weights.cash_assets) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(w_recv) = floors.receivables.checked_mul(weights.receivables) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(w_inv) = floors.inventories.checked_mul(weights.inventories) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(w_other) = floors
        .other_current_assets
        .checked_mul(weights.other_current_assets)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(w_fixed) = floors
        .net_fixed_and_misc_tangible_assets
        .checked_mul(weights.net_fixed_and_misc_tangible_assets)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(w_intang) = floors
        .intangible_assets
        .checked_mul(weights.intangible_assets)
    else {
        return Err(AssetFloorsKernelError::Overflow);
    };

    let Some(s1) = w_cash.checked_add(w_recv) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(s2) = s1.checked_add(w_inv) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(s3) = s2.checked_add(w_other) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(s4) = s3.checked_add(w_fixed) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(weighted_assets) = s4.checked_add(w_intang) else {
        return Err(AssetFloorsKernelError::Overflow);
    };
    let Some(scaled_claims) = floors.total_prior_claims.checked_mul(weights.scale) else {
        return Err(AssetFloorsKernelError::Overflow);
    };

    sub_u128_or_overflow(weighted_assets, scaled_claims)
}

//! Contractual earnings ceilings, holding-company leverage cliffs, and
//! exhausting temporary preferential accruals (Graham and Dodd,
//! *Security Analysis*, Ch. 38, pp. 492-495: Interborough Rapid Transit Co.
//! and Interborough Consolidated Corp., 1917 and 1928).

use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    SignedAcc256, U256, abs_i128_to_u128, acc_abs_u128, acc_add_i128, add_u256,
    checked_sub_i128_u128, mul_u128_wide, reduce_signed_u256_over_u128,
};

/// Single-period contractual earnings ceiling and holding-company waterfall
/// input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelContractualCeilingInput {
    /// Reported operating-company earnings available for its stock before
    /// applying the contractual ceiling (includes any temporary preferentials).
    pub operating_earnings: i128,
    /// Temporary, exhausting preferential or back-accrual revenue embedded in
    /// `operating_earnings` (e.g., Interborough 1928 back preferentials).
    pub temporary_preferential_accruals: u128,
    /// Contractual maximum earnings allowed to the operating company under its
    /// franchise or profit-sharing agreement (e.g., Interborough 1917 `$5.2M`).
    pub contractual_operating_ceiling: i128,
    /// Holding-company ownership fraction numerator (`0 < ownership_num <= ownership_den`).
    pub ownership_num: u128,
    /// Holding-company ownership fraction denominator (`> 0`).
    pub ownership_den: u128,
    /// Annual fixed bond interest owed by the holding company.
    pub holding_bond_interest: u128,
    /// Annual preferred dividend requirement of the holding company.
    pub holding_preferred_dividends: u128,
    /// Holding-company preferred shares outstanding (`> 0`).
    pub holding_preferred_shares: u128,
    /// Holding-company common shares outstanding (`> 0`).
    pub holding_common_shares: u128,
}

/// Evaluated contractual earnings ceiling and holding-company leverage audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct KernelContractualCeilingAudit {
    /// Recurring operating earnings after stripping temporary exhausting
    /// preferentials (`operating_earnings - temporary_preferential_accruals`).
    pub recurring_operating_earnings: i128,
    /// Actual operating earnings capped at `contractual_operating_ceiling`.
    pub capped_operating_earnings: i128,
    /// Recurring operating earnings capped at `contractual_operating_ceiling`.
    pub capped_recurring_operating_earnings: i128,
    /// Operating earnings haircut imposed by the contractual ceiling
    /// (`max(0, operating_earnings - contractual_operating_ceiling)`).
    pub ceiling_haircut_amount: u128,
    /// Holding company's ownership share of actual `operating_earnings`.
    pub actual_holding_share: RationalI128,
    /// Actual holding-company balance for preferred stock
    /// (`actual_holding_share - holding_bond_interest`).
    pub actual_balance_for_preferred: RationalI128,
    /// Actual holding-company balance for common stock
    /// (`actual_balance_for_preferred - holding_preferred_dividends`).
    pub actual_balance_for_common: RationalI128,
    /// Actual holding-company earnings per preferred share.
    pub actual_preferred_eps: RationalI128,
    /// Actual holding-company earnings per common share.
    pub actual_common_eps: RationalI128,
    /// Maximum holding-company share permitted under `contractual_operating_ceiling`.
    pub ceiling_max_holding_share: RationalI128,
    /// Maximum holding-company balance for preferred stock under the ceiling.
    pub ceiling_max_balance_for_preferred: RationalI128,
    /// Maximum holding-company balance for common stock under the ceiling.
    pub ceiling_max_balance_for_common: RationalI128,
    /// Maximum holding-company earnings per preferred share under the ceiling.
    pub ceiling_max_preferred_eps: RationalI128,
    /// Maximum holding-company earnings per common share under the ceiling.
    pub ceiling_max_common_eps: RationalI128,
    /// Holding-company share of `capped_recurring_operating_earnings`.
    pub capped_recurring_holding_share: RationalI128,
    /// Holding-company balance for preferred under capped recurring earnings.
    pub capped_recurring_balance_for_preferred: RationalI128,
    /// Holding-company balance for common under capped recurring earnings.
    pub capped_recurring_balance_for_common: RationalI128,
    /// Holding-company earnings per preferred share under capped recurring earnings.
    pub capped_recurring_preferred_eps: RationalI128,
    /// Holding-company earnings per common share under capped recurring earnings.
    pub capped_recurring_common_eps: RationalI128,
    /// True iff `operating_earnings > contractual_operating_ceiling`.
    pub ceiling_binding_on_actual: bool,
    /// True iff even at the contractual ceiling, balance for holding common is `<= 0`.
    pub ceiling_extinguishes_common_earnings: bool,
    /// True iff even at the contractual ceiling, balance for holding preferred is
    /// strictly below `holding_preferred_dividends` (i.e., `ceiling_max_balance_for_common < 0`).
    pub ceiling_impairs_preferred_dividend: bool,
    /// True iff even at the contractual ceiling, holding share fails to cover
    /// `holding_bond_interest` (i.e., `ceiling_max_balance_for_preferred < 0`).
    pub ceiling_defaults_holding_bonds: bool,
    /// True iff actual holding common earnings are strictly positive while
    /// contractual ceiling maximum common earnings are `<= 0` (Interborough 1917).
    pub illusion_of_positive_actual_common: bool,
    /// True iff reported operating earnings are `>= 0` while recurring operating
    /// earnings ex temporary preferentials are `< 0` (Interborough 1928).
    pub preferential_exhaustion_masks_operating_deficit: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_contractual_earnings_ceiling`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractualCeilingKernelError {
    /// Ownership denominator was zero.
    ZeroOwnershipDen,
    /// Ownership numerator was zero.
    ZeroOwnershipNum,
    /// Ownership numerator exceeded ownership denominator.
    OwnershipExceedsOne,
    /// Holding-company preferred share count was zero.
    ZeroPreferredShares,
    /// Holding-company common share count was zero.
    ZeroCommonShares,
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

struct RegimeOutputs {
    holding_share: RationalI128,
    balance_for_preferred: RationalI128,
    balance_for_common: RationalI128,
    preferred_eps: RationalI128,
    common_eps: RationalI128,
}

fn u256_zero() -> U256 {
    U256 { hi: 0, lo: 0 }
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
fn acc_sub_u256(acc: SignedAcc256, rhs: U256) -> Option<SignedAcc256> {
    let Some(neg) = add_u256(acc.neg, rhs) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

fn compute_ceiling_haircut(
    operating_earnings: i128,
    ceiling: i128,
) -> Result<u128, ContractualCeilingKernelError> {
    if operating_earnings <= ceiling {
        return Ok(0);
    }
    let Some(a0) = acc_add_i128(SignedAcc256::ZERO, operating_earnings) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    let ceil_mag = abs_i128_to_u128(ceiling);
    let ceil_u256 = U256 {
        hi: 0,
        lo: ceil_mag,
    };
    let a1 = if ceiling < 0 {
        let Some(pos) = add_u256(a0.pos, ceil_u256) else {
            return Err(ContractualCeilingKernelError::Overflow);
        };
        SignedAcc256 { pos, neg: a0.neg }
    } else {
        let Some(neg) = add_u256(a0.neg, ceil_u256) else {
            return Err(ContractualCeilingKernelError::Overflow);
        };
        SignedAcc256 { pos: a0.pos, neg }
    };
    let Some(diff) = acc_abs_u128(a1) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    Ok(diff)
}

fn compute_regime_waterfall(
    op_earnings: i128,
    ownership_num: u128,
    ownership_den: u128,
    bond_interest: u128,
    preferred_dividends: u128,
    preferred_shares: u128,
    common_shares: u128,
) -> Result<RegimeOutputs, ContractualCeilingKernelError> {
    let share_acc = scale_i128_acc(op_earnings, ownership_num);
    let Some((share_num, share_den)) =
        reduce_signed_u256_over_u128(share_acc.pos, share_acc.neg, ownership_den)
    else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    let bond_scaled = mul_u128_wide(bond_interest, ownership_den);
    let Some(pref_acc) = acc_sub_u256(share_acc, bond_scaled) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    let Some((pref_num, pref_den)) =
        reduce_signed_u256_over_u128(pref_acc.pos, pref_acc.neg, ownership_den)
    else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    let pref_div_scaled = mul_u128_wide(preferred_dividends, ownership_den);
    let Some(com_acc) = acc_sub_u256(pref_acc, pref_div_scaled) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    let Some((com_num, com_den)) =
        reduce_signed_u256_over_u128(com_acc.pos, com_acc.neg, ownership_den)
    else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    let Some(pref_eps_den) = ownership_den.checked_mul(preferred_shares) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    let Some((peps_num, peps_den)) =
        reduce_signed_u256_over_u128(pref_acc.pos, pref_acc.neg, pref_eps_den)
    else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    let Some(com_eps_den) = ownership_den.checked_mul(common_shares) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };
    let Some((ceps_num, ceps_den)) =
        reduce_signed_u256_over_u128(com_acc.pos, com_acc.neg, com_eps_den)
    else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    Ok(RegimeOutputs {
        holding_share: RationalI128 {
            num: share_num,
            den: share_den,
        },
        balance_for_preferred: RationalI128 {
            num: pref_num,
            den: pref_den,
        },
        balance_for_common: RationalI128 {
            num: com_num,
            den: com_den,
        },
        preferred_eps: RationalI128 {
            num: peps_num,
            den: peps_den,
        },
        common_eps: RationalI128 {
            num: ceps_num,
            den: ceps_den,
        },
    })
}

/// Evaluates Graham and Dodd's Ch. 38 contractual earnings ceiling,
/// holding-company leverage cliff, and back-preferential exhaustion audit.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_contractual_earnings_ceiling(
    input: KernelContractualCeilingInput,
) -> Result<KernelContractualCeilingAudit, ContractualCeilingKernelError> {
    if input.ownership_den == 0 {
        return Err(ContractualCeilingKernelError::ZeroOwnershipDen);
    }
    if input.ownership_num == 0 {
        return Err(ContractualCeilingKernelError::ZeroOwnershipNum);
    }
    if input.ownership_num > input.ownership_den {
        return Err(ContractualCeilingKernelError::OwnershipExceedsOne);
    }
    if input.holding_preferred_shares == 0 {
        return Err(ContractualCeilingKernelError::ZeroPreferredShares);
    }
    if input.holding_common_shares == 0 {
        return Err(ContractualCeilingKernelError::ZeroCommonShares);
    }

    let Some(recurring_operating_earnings) = checked_sub_i128_u128(
        input.operating_earnings,
        input.temporary_preferential_accruals,
    ) else {
        return Err(ContractualCeilingKernelError::Overflow);
    };

    let ceiling_binding_on_actual = input.operating_earnings > input.contractual_operating_ceiling;
    let capped_operating_earnings = if ceiling_binding_on_actual {
        input.contractual_operating_ceiling
    } else {
        input.operating_earnings
    };
    let capped_recurring_operating_earnings =
        if recurring_operating_earnings > input.contractual_operating_ceiling {
            input.contractual_operating_ceiling
        } else {
            recurring_operating_earnings
        };

    let ceiling_haircut_amount = match compute_ceiling_haircut(
        input.operating_earnings,
        input.contractual_operating_ceiling,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let actual = match compute_regime_waterfall(
        input.operating_earnings,
        input.ownership_num,
        input.ownership_den,
        input.holding_bond_interest,
        input.holding_preferred_dividends,
        input.holding_preferred_shares,
        input.holding_common_shares,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let ceiling_max = match compute_regime_waterfall(
        input.contractual_operating_ceiling,
        input.ownership_num,
        input.ownership_den,
        input.holding_bond_interest,
        input.holding_preferred_dividends,
        input.holding_preferred_shares,
        input.holding_common_shares,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let capped_rec = match compute_regime_waterfall(
        capped_recurring_operating_earnings,
        input.ownership_num,
        input.ownership_den,
        input.holding_bond_interest,
        input.holding_preferred_dividends,
        input.holding_preferred_shares,
        input.holding_common_shares,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let ceiling_extinguishes_common_earnings = ceiling_max.balance_for_common.num <= 0;
    let ceiling_impairs_preferred_dividend = ceiling_max.balance_for_common.num < 0;
    let ceiling_defaults_holding_bonds = ceiling_max.balance_for_preferred.num < 0;
    let illusion_of_positive_actual_common =
        actual.balance_for_common.num > 0 && ceiling_extinguishes_common_earnings;
    let preferential_exhaustion_masks_operating_deficit =
        input.operating_earnings >= 0 && recurring_operating_earnings < 0;

    Ok(KernelContractualCeilingAudit {
        recurring_operating_earnings,
        capped_operating_earnings,
        capped_recurring_operating_earnings,
        ceiling_haircut_amount,
        actual_holding_share: actual.holding_share,
        actual_balance_for_preferred: actual.balance_for_preferred,
        actual_balance_for_common: actual.balance_for_common,
        actual_preferred_eps: actual.preferred_eps,
        actual_common_eps: actual.common_eps,
        ceiling_max_holding_share: ceiling_max.holding_share,
        ceiling_max_balance_for_preferred: ceiling_max.balance_for_preferred,
        ceiling_max_balance_for_common: ceiling_max.balance_for_common,
        ceiling_max_preferred_eps: ceiling_max.preferred_eps,
        ceiling_max_common_eps: ceiling_max.common_eps,
        capped_recurring_holding_share: capped_rec.holding_share,
        capped_recurring_balance_for_preferred: capped_rec.balance_for_preferred,
        capped_recurring_balance_for_common: capped_rec.balance_for_common,
        capped_recurring_preferred_eps: capped_rec.preferred_eps,
        capped_recurring_common_eps: capped_rec.common_eps,
        ceiling_binding_on_actual,
        ceiling_extinguishes_common_earnings,
        ceiling_impairs_preferred_dividend,
        ceiling_defaults_holding_bonds,
        illusion_of_positive_actual_common,
        preferential_exhaustion_masks_operating_deficit,
    })
}

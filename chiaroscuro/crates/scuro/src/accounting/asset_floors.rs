use std::borrow::Cow;

use rust_decimal::Decimal;
use scuro_kernel::asset_floors::{
    KernelAssetFloorsInput, compute_asset_floors as kernel_compute_asset_floors,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use super::kernel_bridge::{
    decimal_add_sub_scale, decimal_to_scaled_u128, scaled_i128_to_decimal_at_scale,
    scaled_i128_to_normalized_decimal, scaled_u128_to_normalized_decimal,
};
use crate::{
    BalanceSheetEquation, Currency, Money, MoneyError, MoneyProductError, NonNegativeMoney,
};

/// A validated exact realization weight in `0..=1`.
///
/// Used to discount carrying amounts of asset classes when estimating
/// liquidating value without embedding ambient default haircuts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct RealizationFactor(#[serde(with = "rust_decimal::serde::str")] Decimal);

impl RealizationFactor {
    pub const ZERO: Self = Self(Decimal::ZERO);
    pub const ONE: Self = Self(Decimal::ONE);

    /// Construct a realization weight inside `[0, 1]`.
    ///
    /// # Errors
    /// Returns [`InvalidRealizationFactor`] when `weight` is negative or above one.
    pub fn try_new(weight: Decimal) -> Result<Self, InvalidRealizationFactor> {
        if weight < Decimal::ZERO || weight > Decimal::ONE {
            Err(InvalidRealizationFactor)
        } else {
            Ok(Self(weight))
        }
    }

    #[must_use]
    pub const fn get(self) -> Decimal {
        self.0
    }
}

impl<'de> Deserialize<'de> for RealizationFactor {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let text = Cow::<'de, str>::deserialize(deserializer)?;
        let value = Decimal::from_str_exact(text.as_ref()).map_err(D::Error::custom)?;
        Self::try_new(value).map_err(D::Error::custom)
    }
}

/// A realization factor fell outside `[0, 1]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("realization factor must lie in 0..=1")]
pub struct InvalidRealizationFactor;

/// Explicit caller-supplied asset realization weights for liquidating value.
///
/// Liabilities and senior equity claims are always deducted at face or
/// effective value (100%). No default haircut schedule is hard-coded here.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiquidationRealizationSchedule {
    pub cash_assets: RealizationFactor,
    pub receivables: RealizationFactor,
    pub inventories: RealizationFactor,
    pub other_current_assets: RealizationFactor,
    pub net_fixed_and_misc_tangible_assets: RealizationFactor,
    pub intangible_assets: RealizationFactor,
}

/// Inputs for deriving Graham and Dodd balance-sheet asset floors.
///
/// All monetary stocks are non-negative and must share one currency. Prior
/// equity claims (preferred stock and minority interest) should be supplied at
/// effective or liquidation value rather than arbitrary nominal par.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct TangibleAssetFloorsInput {
    pub cash_assets: NonNegativeMoney,
    pub receivables: NonNegativeMoney,
    pub inventories: NonNegativeMoney,
    pub other_current_assets: NonNegativeMoney,
    pub net_fixed_and_misc_tangible_assets: NonNegativeMoney,
    pub intangible_assets: NonNegativeMoney,
    pub trade_and_accrued_current_liabilities: NonNegativeMoney,
    pub short_term_debt: NonNegativeMoney,
    pub non_current_liabilities: NonNegativeMoney,
    pub prior_equity_claims: NonNegativeMoney,
}

/// Price-free balance-sheet liquidity and tangible asset-floor ladder.
///
/// Because every asset class is non-negative and every liability and prior
/// equity claim is deducted at 100%, construction establishes the monotonic
/// ordering:
/// `cash_asset_value <= net_current_asset_value <= net_tangible_asset_value <= common_book_equity`
/// and `quick_working_capital <= net_working_capital`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TangibleAssetFloors {
    cash_assets: NonNegativeMoney,
    receivables: NonNegativeMoney,
    inventories: NonNegativeMoney,
    other_current_assets: NonNegativeMoney,
    net_fixed_and_misc_tangible_assets: NonNegativeMoney,
    intangible_assets: NonNegativeMoney,
    trade_and_accrued_current_liabilities: NonNegativeMoney,
    short_term_debt: NonNegativeMoney,
    non_current_liabilities: NonNegativeMoney,
    prior_equity_claims: NonNegativeMoney,
    total_current_assets: NonNegativeMoney,
    total_tangible_assets: NonNegativeMoney,
    total_assets: NonNegativeMoney,
    total_current_liabilities: NonNegativeMoney,
    total_liabilities: NonNegativeMoney,
    total_prior_claims: NonNegativeMoney,
    net_working_capital: Money,
    quick_working_capital: Money,
    cash_asset_value: Money,
    net_current_asset_value: Money,
    net_tangible_asset_value: Money,
    common_book_equity: Money,
}

impl TangibleAssetFloors {
    /// Validate currency coherence and derive all balance-sheet asset floors
    /// exactly.
    ///
    /// # Errors
    /// Returns [`MoneyError`] when inputs mix currencies or an exact derived
    /// total cannot be represented.
    pub fn try_new(input: TangibleAssetFloorsInput) -> Result<Self, MoneyError> {
        let currency = input.cash_assets.currency();
        for field in [
            input.receivables,
            input.inventories,
            input.other_current_assets,
            input.net_fixed_and_misc_tangible_assets,
            input.intangible_assets,
            input.trade_and_accrued_current_liabilities,
            input.short_term_debt,
            input.non_current_liabilities,
            input.prior_equity_claims,
        ] {
            let _ = Money::zero(currency).checked_cmp(field.money())?;
        }

        // Fast path: delegate directly to the Charon/Aeneas-verified kernel
        // when all balance-sheet stocks share a representable common scale.
        if let Some(floors) = try_asset_floors_via_kernel(input) {
            return Ok(floors);
        }

        let total_current_assets = checked_non_negative_sum(
            input.cash_assets,
            [
                input.receivables,
                input.inventories,
                input.other_current_assets,
            ],
        )?;
        let total_tangible_assets = checked_non_negative_sum(
            total_current_assets,
            [input.net_fixed_and_misc_tangible_assets],
        )?;
        let total_assets =
            checked_non_negative_sum(total_tangible_assets, [input.intangible_assets])?;

        let total_current_liabilities = checked_non_negative_sum(
            input.trade_and_accrued_current_liabilities,
            [input.short_term_debt],
        )?;
        let total_liabilities =
            checked_non_negative_sum(total_current_liabilities, [input.non_current_liabilities])?;
        let total_prior_claims =
            checked_non_negative_sum(total_liabilities, [input.prior_equity_claims])?;

        let net_working_capital = total_current_assets
            .money()
            .checked_sub(total_current_liabilities.money())?;
        let quick_working_capital = Money::checked_sum(
            input.cash_assets.money(),
            [
                input.receivables.money(),
                -total_current_liabilities.money(),
            ],
        )?;
        let cash_asset_value = input
            .cash_assets
            .money()
            .checked_sub(total_prior_claims.money())?;
        let net_current_asset_value = total_current_assets
            .money()
            .checked_sub(total_prior_claims.money())?;
        let net_tangible_asset_value = total_tangible_assets
            .money()
            .checked_sub(total_prior_claims.money())?;
        let common_book_equity = total_assets
            .money()
            .checked_sub(total_prior_claims.money())?;

        Ok(Self {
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

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.cash_assets.currency()
    }

    #[must_use]
    pub const fn cash_assets(&self) -> NonNegativeMoney {
        self.cash_assets
    }

    #[must_use]
    pub const fn receivables(&self) -> NonNegativeMoney {
        self.receivables
    }

    #[must_use]
    pub const fn inventories(&self) -> NonNegativeMoney {
        self.inventories
    }

    #[must_use]
    pub const fn other_current_assets(&self) -> NonNegativeMoney {
        self.other_current_assets
    }

    #[must_use]
    pub const fn net_fixed_and_misc_tangible_assets(&self) -> NonNegativeMoney {
        self.net_fixed_and_misc_tangible_assets
    }

    #[must_use]
    pub const fn intangible_assets(&self) -> NonNegativeMoney {
        self.intangible_assets
    }

    #[must_use]
    pub const fn trade_and_accrued_current_liabilities(&self) -> NonNegativeMoney {
        self.trade_and_accrued_current_liabilities
    }

    #[must_use]
    pub const fn short_term_debt(&self) -> NonNegativeMoney {
        self.short_term_debt
    }

    #[must_use]
    pub const fn non_current_liabilities(&self) -> NonNegativeMoney {
        self.non_current_liabilities
    }

    #[must_use]
    pub const fn prior_equity_claims(&self) -> NonNegativeMoney {
        self.prior_equity_claims
    }

    #[must_use]
    pub const fn total_current_assets(&self) -> NonNegativeMoney {
        self.total_current_assets
    }

    #[must_use]
    pub const fn total_tangible_assets(&self) -> NonNegativeMoney {
        self.total_tangible_assets
    }

    #[must_use]
    pub const fn total_assets(&self) -> NonNegativeMoney {
        self.total_assets
    }

    #[must_use]
    pub const fn total_current_liabilities(&self) -> NonNegativeMoney {
        self.total_current_liabilities
    }

    #[must_use]
    pub const fn total_liabilities(&self) -> NonNegativeMoney {
        self.total_liabilities
    }

    #[must_use]
    pub const fn total_prior_claims(&self) -> NonNegativeMoney {
        self.total_prior_claims
    }

    #[must_use]
    pub const fn net_working_capital(&self) -> Money {
        self.net_working_capital
    }

    #[must_use]
    pub const fn quick_working_capital(&self) -> Money {
        self.quick_working_capital
    }

    #[must_use]
    pub const fn cash_asset_value(&self) -> Money {
        self.cash_asset_value
    }

    #[must_use]
    pub const fn net_current_asset_value(&self) -> Money {
        self.net_current_asset_value
    }

    #[must_use]
    pub const fn net_tangible_asset_value(&self) -> Money {
        self.net_tangible_asset_value
    }

    #[must_use]
    pub const fn common_book_equity(&self) -> Money {
        self.common_book_equity
    }

    /// Derive the reconciling [`BalanceSheetEquation`] with total equity equal
    /// to `prior_equity_claims + common_book_equity`.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact total equity cannot be represented.
    pub fn balance_sheet_equation(&self) -> Result<BalanceSheetEquation, MoneyError> {
        let total_equity = self
            .prior_equity_claims
            .money()
            .checked_add(self.common_book_equity)?;
        BalanceSheetEquation::try_new(self.total_liabilities.money(), total_equity)
    }

    /// Compute estimated liquidating value for common equity under an explicit
    /// caller-supplied realization schedule.
    ///
    /// # Errors
    /// Returns [`LiquidationValuationError`] when any exact weighted product or
    /// total overflows or requires rounding.
    pub fn estimated_liquidating_value(
        &self,
        schedule: LiquidationRealizationSchedule,
    ) -> Result<Money, LiquidationValuationError> {
        let cash = self
            .cash_assets
            .money()
            .checked_mul(schedule.cash_assets.get())?;
        let receivables = self
            .receivables
            .money()
            .checked_mul(schedule.receivables.get())?;
        let inventories = self
            .inventories
            .money()
            .checked_mul(schedule.inventories.get())?;
        let other_current = self
            .other_current_assets
            .money()
            .checked_mul(schedule.other_current_assets.get())?;
        let fixed_and_misc = self
            .net_fixed_and_misc_tangible_assets
            .money()
            .checked_mul(schedule.net_fixed_and_misc_tangible_assets.get())?;
        let intangibles = self
            .intangible_assets
            .money()
            .checked_mul(schedule.intangible_assets.get())?;

        Ok(Money::checked_sum(
            cash,
            [
                receivables,
                inventories,
                other_current,
                fixed_and_misc,
                intangibles,
                -self.total_prior_claims.money(),
            ],
        )?)
    }
}

/// Why liquidating value could not be computed exactly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum LiquidationValuationError {
    #[error(transparent)]
    Product(#[from] MoneyProductError),
    #[error(transparent)]
    Sum(#[from] MoneyError),
}

fn checked_non_negative_sum(
    first: NonNegativeMoney,
    rest: impl IntoIterator<Item = NonNegativeMoney>,
) -> Result<NonNegativeMoney, MoneyError> {
    let sum = Money::checked_sum(first.money(), rest.into_iter().map(NonNegativeMoney::money))?;
    // Every summand is proved non-negative, so any exact sum is non-negative.
    Ok(
        NonNegativeMoney::try_from(sum)
            .unwrap_or_else(|_| NonNegativeMoney::zero(first.currency())),
    )
}

fn scale_asset_floors_input(
    input: TangibleAssetFloorsInput,
) -> Option<(u32, KernelAssetFloorsInput)> {
    let scale = [
        input.cash_assets,
        input.receivables,
        input.inventories,
        input.other_current_assets,
        input.net_fixed_and_misc_tangible_assets,
        input.intangible_assets,
        input.trade_and_accrued_current_liabilities,
        input.short_term_debt,
        input.non_current_liabilities,
        input.prior_equity_claims,
    ]
    .into_iter()
    .map(|m| m.amount().scale())
    .max()
    .unwrap_or(0);

    let k_input = KernelAssetFloorsInput {
        cash_assets: decimal_to_scaled_u128(input.cash_assets.amount(), scale)?,
        receivables: decimal_to_scaled_u128(input.receivables.amount(), scale)?,
        inventories: decimal_to_scaled_u128(input.inventories.amount(), scale)?,
        other_current_assets: decimal_to_scaled_u128(input.other_current_assets.amount(), scale)?,
        net_fixed_and_misc_tangible_assets: decimal_to_scaled_u128(
            input.net_fixed_and_misc_tangible_assets.amount(),
            scale,
        )?,
        intangible_assets: decimal_to_scaled_u128(input.intangible_assets.amount(), scale)?,
        trade_and_accrued_current_liabilities: decimal_to_scaled_u128(
            input.trade_and_accrued_current_liabilities.amount(),
            scale,
        )?,
        short_term_debt: decimal_to_scaled_u128(input.short_term_debt.amount(), scale)?,
        non_current_liabilities: decimal_to_scaled_u128(
            input.non_current_liabilities.amount(),
            scale,
        )?,
        prior_equity_claims: decimal_to_scaled_u128(input.prior_equity_claims.amount(), scale)?,
    };
    Some((scale, k_input))
}

fn try_asset_floors_via_kernel(input: TangibleAssetFloorsInput) -> Option<TangibleAssetFloors> {
    let currency = input.cash_assets.currency();
    let (scale, k_input) = scale_asset_floors_input(input)?;
    let k = kernel_compute_asset_floors(&k_input).ok()?;
    let to_non_neg = |v: u128| -> Option<NonNegativeMoney> {
        NonNegativeMoney::new(scaled_u128_to_normalized_decimal(v, scale)?, currency).ok()
    };
    let to_sub = |v: i128, lhs: NonNegativeMoney, rhs: NonNegativeMoney| -> Option<Money> {
        let target_scale = decimal_add_sub_scale(lhs.amount(), rhs.amount());
        Some(Money::new(
            scaled_i128_to_decimal_at_scale(v, scale, target_scale)?,
            currency,
        ))
    };

    let total_current_assets = to_non_neg(k.total_current_assets)?;
    let total_tangible_assets = to_non_neg(k.total_tangible_assets)?;
    let total_assets = to_non_neg(k.total_assets)?;
    let total_current_liabilities = to_non_neg(k.total_current_liabilities)?;
    let total_liabilities = to_non_neg(k.total_liabilities)?;
    let total_prior_claims = to_non_neg(k.total_prior_claims)?;

    let net_working_capital = to_sub(
        k.net_working_capital,
        total_current_assets,
        total_current_liabilities,
    )?;
    let quick_working_capital = Money::new(
        scaled_i128_to_normalized_decimal(k.quick_working_capital, scale)?,
        currency,
    );
    let cash_asset_value = to_sub(k.cash_asset_value, input.cash_assets, total_prior_claims)?;
    let net_current_asset_value = to_sub(
        k.net_current_asset_value,
        total_current_assets,
        total_prior_claims,
    )?;
    let net_tangible_asset_value = to_sub(
        k.net_tangible_asset_value,
        total_tangible_assets,
        total_prior_claims,
    )?;
    let common_book_equity = to_sub(k.common_book_equity, total_assets, total_prior_claims)?;

    Some(TangibleAssetFloors {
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

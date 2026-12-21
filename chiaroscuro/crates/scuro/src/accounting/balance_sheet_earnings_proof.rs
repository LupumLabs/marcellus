//! Ch. 45 (pp. 598-607): Multi-year comparative balance-sheet verification of
//! reported cumulative earnings ("Where did the reported earnings go?"),
//! financing-adjusted real working-capital change, and masked cumulative
//! losses (U.S. Industrial Alcohol 1929-1938, Stewart Warner 1925-1932,
//! Plymouth Cordage vs. H. R. Mallinson 1929-1932).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero as _;
use rust_decimal::Decimal;
use scuro_kernel::balance_sheet_earnings_proof::{
    BalanceSheetEarningsKernelError, KernelBalanceSheetEarningsInput,
    evaluate_balance_sheet_earnings_proof,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

fn deserialize_exact_money<'de, D>(deserializer: D) -> Result<Money, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    Ok(Money::new(raw.amount, raw.currency))
}

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    let money = deserialize_exact_money(deserializer)?;
    NonNegativeMoney::try_from(money).map_err(serde::de::Error::custom)
}

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(raw).map_err(serde::de::Error::custom)
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_to_bigint_scaled(value: Decimal, target_scale: u32) -> BigInt {
    let norm = value.normalize();
    let scale = norm.scale();
    let mantissa = BigInt::from(norm.mantissa());
    if target_scale >= scale {
        mantissa * pow10_bigint(target_scale - scale)
    } else {
        mantissa / pow10_bigint(scale - target_scale)
    }
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_per_share_i128_to_exact(
    value: RationalI128,
    m_scale: u32,
    s_scale: u32,
) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// Inputs for a Ch. 45 comparative balance-sheet earnings verification audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BalanceSheetEarningsProofInput {
    /// Sum of reported net income for common over the multi-year window.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_cumulative_earnings: Money,
    /// Total cash dividends paid to common stockholders over the window.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cumulative_dividends_paid: NonNegativeMoney,
    /// Cash proceeds received from issuing new common stock over the window.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub new_capital_stock_proceeds: NonNegativeMoney,
    /// Cash outlays spent repurchasing or retiring common stock over the window.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_repurchase_outlays: NonNegativeMoney,
    /// Opening net working capital (current assets minus current liabilities).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub opening_net_working_capital: Money,
    /// Ending net working capital (current assets minus current liabilities).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub ending_net_working_capital: Money,
    /// Opening net fixed and miscellaneous non-current tangible assets.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_net_fixed_and_other_assets: NonNegativeMoney,
    /// Ending net fixed and miscellaneous non-current tangible assets.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_net_fixed_and_other_assets: NonNegativeMoney,
    /// Opening senior obligations (funded debt plus preferred stock).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_senior_obligations: NonNegativeMoney,
    /// Ending senior obligations (funded debt plus preferred stock).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_senior_obligations: NonNegativeMoney,
    /// Reference common share count (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Number of annual (one-year) reporting periods in the comparative window (`> 0`).
    ///
    /// Cumulative earnings are divided by `period_count` to form the annualized
    /// earnings and annual EPS outputs, so callers must pass a whole-year count.
    pub period_count: u64,
}

/// Rejection reasons for [`BalanceSheetEarningsProofAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidBalanceSheetEarningsProofAudit {
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    ZeroCommonShares,
    ZeroPeriodCount,
}

impl fmt::Display for InvalidBalanceSheetEarningsProofAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroCommonShares => write!(f, "common shares must be strictly positive"),
            Self::ZeroPeriodCount => write!(f, "period count must be strictly positive"),
        }
    }
}

impl std::error::Error for InvalidBalanceSheetEarningsProofAudit {}

/// Validated Ch. 45 comparative balance-sheet earnings verification audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BalanceSheetEarningsProofAudit {
    currency: Currency,
    period_count: u64,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_external_equity_inflow: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    nominal_working_capital_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    real_working_capital_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_fixed_asset_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    senior_obligation_reduction: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_retained_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    verified_cumulative_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    verified_retained_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unaccounted_earnings_gap: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_annual_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    verified_annual_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unaccounted_gap_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_annual_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    verified_annual_eps: ExactRational,
    reported_earnings_overstated: bool,
    masked_cumulative_loss: bool,
    working_capital_eroded_ex_financing: bool,
    earnings_fully_corroborated: bool,
}

impl BalanceSheetEarningsProofAudit {
    /// Validate inputs and evaluate the Ch. 45 comparative balance-sheet
    /// earnings verification audit.
    ///
    /// Delegates common-scale inputs to
    /// `scuro_kernel::balance_sheet_earnings_proof` and falls back to exact
    /// `BigInt` arithmetic whenever fixed-width scaling overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidBalanceSheetEarningsProofAudit`] on currency mismatch,
    /// zero common shares, or zero period count.
    pub fn try_new(
        input: &BalanceSheetEarningsProofInput,
    ) -> Result<Self, InvalidBalanceSheetEarningsProofAudit> {
        let currency = validate_input(input)?;
        if let Some(audit) = try_kernel_fast_path(input, currency) {
            return Ok(audit);
        }
        Ok(evaluate_bigint_fallback(input, currency))
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_count(&self) -> u64 {
        self.period_count
    }

    #[must_use]
    pub fn opening_common_equity_ratio_string(&self) -> String {
        self.opening_common_equity.to_ratio_string()
    }

    #[must_use]
    pub fn ending_common_equity_ratio_string(&self) -> String {
        self.ending_common_equity.to_ratio_string()
    }

    #[must_use]
    pub fn net_external_equity_inflow_ratio_string(&self) -> String {
        self.net_external_equity_inflow.to_ratio_string()
    }

    #[must_use]
    pub fn nominal_working_capital_change_ratio_string(&self) -> String {
        self.nominal_working_capital_change.to_ratio_string()
    }

    #[must_use]
    pub fn real_working_capital_change_ratio_string(&self) -> String {
        self.real_working_capital_change.to_ratio_string()
    }

    #[must_use]
    pub fn net_fixed_asset_change_ratio_string(&self) -> String {
        self.net_fixed_asset_change.to_ratio_string()
    }

    #[must_use]
    pub fn senior_obligation_reduction_ratio_string(&self) -> String {
        self.senior_obligation_reduction.to_ratio_string()
    }

    #[must_use]
    pub fn reported_retained_earnings_ratio_string(&self) -> String {
        self.reported_retained_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn verified_cumulative_earnings_ratio_string(&self) -> String {
        self.verified_cumulative_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn verified_retained_earnings_ratio_string(&self) -> String {
        self.verified_retained_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn unaccounted_earnings_gap_ratio_string(&self) -> String {
        self.unaccounted_earnings_gap.to_ratio_string()
    }

    #[must_use]
    pub fn reported_annual_earnings_ratio_string(&self) -> String {
        self.reported_annual_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn verified_annual_earnings_ratio_string(&self) -> String {
        self.verified_annual_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn unaccounted_gap_per_share_ratio_string(&self) -> String {
        self.unaccounted_gap_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn reported_annual_eps_ratio_string(&self) -> String {
        self.reported_annual_eps.to_ratio_string()
    }

    #[must_use]
    pub fn verified_annual_eps_ratio_string(&self) -> String {
        self.verified_annual_eps.to_ratio_string()
    }

    #[must_use]
    pub const fn reported_earnings_overstated(&self) -> bool {
        self.reported_earnings_overstated
    }

    #[must_use]
    pub const fn masked_cumulative_loss(&self) -> bool {
        self.masked_cumulative_loss
    }

    #[must_use]
    pub const fn working_capital_eroded_ex_financing(&self) -> bool {
        self.working_capital_eroded_ex_financing
    }

    #[must_use]
    pub const fn earnings_fully_corroborated(&self) -> bool {
        self.earnings_fully_corroborated
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidBalanceSheetEarningsProofAudit> {
    if actual != expected {
        return Err(InvalidBalanceSheetEarningsProofAudit::CurrencyMismatch { expected, actual });
    }
    Ok(())
}

fn validate_input(
    input: &BalanceSheetEarningsProofInput,
) -> Result<Currency, InvalidBalanceSheetEarningsProofAudit> {
    let currency = input.reported_cumulative_earnings.currency();
    check_currency(currency, input.cumulative_dividends_paid.currency())?;
    check_currency(currency, input.new_capital_stock_proceeds.currency())?;
    check_currency(currency, input.stock_repurchase_outlays.currency())?;
    check_currency(currency, input.opening_net_working_capital.currency())?;
    check_currency(currency, input.ending_net_working_capital.currency())?;
    check_currency(
        currency,
        input.opening_net_fixed_and_other_assets.currency(),
    )?;
    check_currency(currency, input.ending_net_fixed_and_other_assets.currency())?;
    check_currency(currency, input.opening_senior_obligations.currency())?;
    check_currency(currency, input.ending_senior_obligations.currency())?;

    if input.common_shares.amount().is_zero() {
        return Err(InvalidBalanceSheetEarningsProofAudit::ZeroCommonShares);
    }
    if input.period_count == 0 {
        return Err(InvalidBalanceSheetEarningsProofAudit::ZeroPeriodCount);
    }
    Ok(currency)
}

fn monetary_scale(input: &BalanceSheetEarningsProofInput) -> u32 {
    [
        input.reported_cumulative_earnings.amount(),
        input.cumulative_dividends_paid.amount(),
        input.new_capital_stock_proceeds.amount(),
        input.stock_repurchase_outlays.amount(),
        input.opening_net_working_capital.amount(),
        input.ending_net_working_capital.amount(),
        input.opening_net_fixed_and_other_assets.amount(),
        input.ending_net_fixed_and_other_assets.amount(),
        input.opening_senior_obligations.amount(),
        input.ending_senior_obligations.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0)
}

fn build_kernel_input(
    input: &BalanceSheetEarningsProofInput,
    m_scale: u32,
    s_scale: u32,
) -> Option<KernelBalanceSheetEarningsInput> {
    Some(KernelBalanceSheetEarningsInput {
        reported_cumulative_earnings: decimal_to_scaled_i128(
            canonical_decimal(input.reported_cumulative_earnings.amount()),
            m_scale,
        )?,
        cumulative_dividends_paid: decimal_to_scaled_u128(
            canonical_decimal(input.cumulative_dividends_paid.amount()),
            m_scale,
        )?,
        new_capital_stock_proceeds: decimal_to_scaled_u128(
            canonical_decimal(input.new_capital_stock_proceeds.amount()),
            m_scale,
        )?,
        stock_repurchase_outlays: decimal_to_scaled_u128(
            canonical_decimal(input.stock_repurchase_outlays.amount()),
            m_scale,
        )?,
        opening_net_working_capital: decimal_to_scaled_i128(
            canonical_decimal(input.opening_net_working_capital.amount()),
            m_scale,
        )?,
        ending_net_working_capital: decimal_to_scaled_i128(
            canonical_decimal(input.ending_net_working_capital.amount()),
            m_scale,
        )?,
        opening_net_fixed_and_other_assets: decimal_to_scaled_u128(
            canonical_decimal(input.opening_net_fixed_and_other_assets.amount()),
            m_scale,
        )?,
        ending_net_fixed_and_other_assets: decimal_to_scaled_u128(
            canonical_decimal(input.ending_net_fixed_and_other_assets.amount()),
            m_scale,
        )?,
        opening_senior_obligations: decimal_to_scaled_u128(
            canonical_decimal(input.opening_senior_obligations.amount()),
            m_scale,
        )?,
        ending_senior_obligations: decimal_to_scaled_u128(
            canonical_decimal(input.ending_senior_obligations.amount()),
            m_scale,
        )?,
        common_shares: decimal_to_scaled_u128(
            canonical_decimal(input.common_shares.amount()),
            s_scale,
        )?,
        period_count: u128::from(input.period_count),
    })
}

fn try_kernel_fast_path(
    input: &BalanceSheetEarningsProofInput,
    currency: Currency,
) -> Option<BalanceSheetEarningsProofAudit> {
    let m_scale = monetary_scale(input);
    let s_scale = input.common_shares.amount().normalize().scale();
    let kernel_input = build_kernel_input(input, m_scale, s_scale)?;

    let audit = match evaluate_balance_sheet_earnings_proof(kernel_input) {
        Ok(audit) => audit,
        Err(BalanceSheetEarningsKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    Some(BalanceSheetEarningsProofAudit {
        currency,
        period_count: input.period_count,
        opening_common_equity: scaled_i128_to_exact(audit.opening_common_equity, m_scale),
        ending_common_equity: scaled_i128_to_exact(audit.ending_common_equity, m_scale),
        net_external_equity_inflow: scaled_i128_to_exact(audit.net_external_equity_inflow, m_scale),
        nominal_working_capital_change: scaled_i128_to_exact(
            audit.nominal_working_capital_change,
            m_scale,
        ),
        real_working_capital_change: scaled_i128_to_exact(
            audit.real_working_capital_change,
            m_scale,
        ),
        net_fixed_asset_change: scaled_i128_to_exact(audit.net_fixed_asset_change, m_scale),
        senior_obligation_reduction: scaled_i128_to_exact(
            audit.senior_obligation_reduction,
            m_scale,
        ),
        reported_retained_earnings: scaled_i128_to_exact(audit.reported_retained_earnings, m_scale),
        verified_cumulative_earnings: scaled_i128_to_exact(
            audit.verified_cumulative_earnings,
            m_scale,
        ),
        verified_retained_earnings: scaled_i128_to_exact(audit.verified_retained_earnings, m_scale),
        unaccounted_earnings_gap: scaled_i128_to_exact(audit.unaccounted_earnings_gap, m_scale),
        reported_annual_earnings: kernel_scaled_i128_ratio_to_exact(
            audit.reported_annual_earnings,
            m_scale,
        ),
        verified_annual_earnings: kernel_scaled_i128_ratio_to_exact(
            audit.verified_annual_earnings,
            m_scale,
        ),
        unaccounted_gap_per_share: kernel_per_share_i128_to_exact(
            audit.unaccounted_gap_per_share,
            m_scale,
            s_scale,
        ),
        reported_annual_eps: kernel_per_share_i128_to_exact(
            audit.reported_annual_eps,
            m_scale,
            s_scale,
        ),
        verified_annual_eps: kernel_per_share_i128_to_exact(
            audit.verified_annual_eps,
            m_scale,
            s_scale,
        ),
        reported_earnings_overstated: audit.reported_earnings_overstated,
        masked_cumulative_loss: audit.masked_cumulative_loss,
        working_capital_eroded_ex_financing: audit.working_capital_eroded_ex_financing,
        earnings_fully_corroborated: audit.earnings_fully_corroborated,
    })
}

fn evaluate_bigint_fallback(
    input: &BalanceSheetEarningsProofInput,
    currency: Currency,
) -> BalanceSheetEarningsProofAudit {
    let m_scale = monetary_scale(input);
    let s_scale = input.common_shares.amount().normalize().scale();
    let m_den = pow10_bigint(m_scale);
    let s_den = pow10_bigint(s_scale);

    let reported = decimal_to_bigint_scaled(input.reported_cumulative_earnings.amount(), m_scale);
    let divs = decimal_to_bigint_scaled(input.cumulative_dividends_paid.amount(), m_scale);
    let proceeds = decimal_to_bigint_scaled(input.new_capital_stock_proceeds.amount(), m_scale);
    let buybacks = decimal_to_bigint_scaled(input.stock_repurchase_outlays.amount(), m_scale);
    let open_wc = decimal_to_bigint_scaled(input.opening_net_working_capital.amount(), m_scale);
    let end_wc = decimal_to_bigint_scaled(input.ending_net_working_capital.amount(), m_scale);
    let open_fix =
        decimal_to_bigint_scaled(input.opening_net_fixed_and_other_assets.amount(), m_scale);
    let end_fix =
        decimal_to_bigint_scaled(input.ending_net_fixed_and_other_assets.amount(), m_scale);
    let open_sen = decimal_to_bigint_scaled(input.opening_senior_obligations.amount(), m_scale);
    let end_sen = decimal_to_bigint_scaled(input.ending_senior_obligations.amount(), m_scale);
    let shares = decimal_to_bigint_scaled(input.common_shares.amount(), s_scale);
    let periods = BigInt::from(input.period_count);

    let open_eq = &open_wc + &open_fix - &open_sen;
    let end_eq = &end_wc + &end_fix - &end_sen;
    let net_inflow = &proceeds - &buybacks;
    let nom_wc = &end_wc - &open_wc;
    let real_wc = &nom_wc - &net_inflow;
    let net_fix = &end_fix - &open_fix;
    let sen_red = &open_sen - &end_sen;
    let rep_ret = &reported - &divs;
    let verified = &end_eq - &open_eq + &divs - &net_inflow;
    let ver_ret = &verified - &divs;
    let gap = &reported - &verified;

    let reported_earnings_overstated = gap > BigInt::zero();
    let masked_cumulative_loss = reported >= BigInt::zero() && verified < BigInt::zero();
    let working_capital_eroded_ex_financing = real_wc < BigInt::zero();
    let earnings_fully_corroborated = gap.is_zero();

    let to_m = |v: BigInt| ExactRational::new_reduced(v, m_den.clone());
    let ann_den = &periods * &m_den;
    let ps_den = &shares * &m_den;
    let eps_den = &periods * &shares * &m_den;

    BalanceSheetEarningsProofAudit {
        currency,
        period_count: input.period_count,
        opening_common_equity: to_m(open_eq),
        ending_common_equity: to_m(end_eq),
        net_external_equity_inflow: to_m(net_inflow),
        nominal_working_capital_change: to_m(nom_wc),
        real_working_capital_change: to_m(real_wc),
        net_fixed_asset_change: to_m(net_fix),
        senior_obligation_reduction: to_m(sen_red),
        reported_retained_earnings: to_m(rep_ret),
        verified_cumulative_earnings: to_m(verified.clone()),
        verified_retained_earnings: to_m(ver_ret),
        unaccounted_earnings_gap: to_m(gap.clone()),
        reported_annual_earnings: ExactRational::new_reduced(reported.clone(), ann_den.clone()),
        verified_annual_earnings: ExactRational::new_reduced(verified.clone(), ann_den),
        unaccounted_gap_per_share: ExactRational::new_reduced(gap * &s_den, ps_den),
        reported_annual_eps: ExactRational::new_reduced(reported * &s_den, eps_den.clone()),
        verified_annual_eps: ExactRational::new_reduced(verified * &s_den, eps_den),
        reported_earnings_overstated,
        masked_cumulative_loss,
        working_capital_eroded_ex_financing,
        earnings_fully_corroborated,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd_signed(amount: Decimal) -> Money {
        Money::new(amount, Currency::USD)
    }

    fn usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(amount, Currency::USD)).expect("non-negative USD")
    }

    fn sh(amount: Decimal) -> ShareQuantity {
        ShareQuantity::new(amount).expect("non-negative shares")
    }

    #[test]
    fn balance_sheet_earnings_proof_fast_path_and_trailing_zeros() {
        let input = BalanceSheetEarningsProofInput {
            reported_cumulative_earnings: usd_signed(Decimal::from_str_exact("4940.00").unwrap()),
            cumulative_dividends_paid: usd(Decimal::from_str_exact("5884.00").unwrap()),
            new_capital_stock_proceeds: usd(Decimal::from_str_exact("5000.00").unwrap()),
            stock_repurchase_outlays: usd(Decimal::from_str_exact("0.00").unwrap()),
            opening_net_working_capital: usd_signed(Decimal::from_str_exact("11131.00").unwrap()),
            ending_net_working_capital: usd_signed(Decimal::from_str_exact("8125.00").unwrap()),
            opening_net_fixed_and_other_assets: usd(Decimal::from_str_exact("19656.00").unwrap()),
            ending_net_fixed_and_other_assets: usd(Decimal::from_str_exact("9365.00").unwrap()),
            opening_senior_obligations: usd(Decimal::from_str_exact("0.00").unwrap()),
            ending_senior_obligations: usd(Decimal::from_str_exact("0.00").unwrap()),
            common_shares: sh(Decimal::from_str_exact("391.00").unwrap()),
            period_count: 10,
        };

        let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
        let fallback = evaluate_bigint_fallback(&input, Currency::USD);
        let audit = BalanceSheetEarningsProofAudit::try_new(&input).unwrap();
        assert_eq!(audit, fast);
        assert_eq!(audit, fallback);
        assert_eq!(audit.verified_cumulative_earnings_ratio_string(), "-12413");
        assert_eq!(audit.unaccounted_earnings_gap_ratio_string(), "17353");
        assert_eq!(audit.verified_annual_eps_ratio_string(), "-12413/3910");
        assert!(audit.masked_cumulative_loss());
        assert!(audit.working_capital_eroded_ex_financing());
    }

    #[test]
    fn balance_sheet_earnings_proof_overprecision_and_bigint_fallback() {
        let overprecise = r#"{"reported_cumulative_earnings":{"amount":"0.000000000000000000000000000001","currency":"USD"},"cumulative_dividends_paid":{"amount":"0","currency":"USD"},"new_capital_stock_proceeds":{"amount":"0","currency":"USD"},"stock_repurchase_outlays":{"amount":"0","currency":"USD"},"opening_net_working_capital":{"amount":"0","currency":"USD"},"ending_net_working_capital":{"amount":"0","currency":"USD"},"opening_net_fixed_and_other_assets":{"amount":"0","currency":"USD"},"ending_net_fixed_and_other_assets":{"amount":"0","currency":"USD"},"opening_senior_obligations":{"amount":"0","currency":"USD"},"ending_senior_obligations":{"amount":"0","currency":"USD"},"common_shares":"1","period_count":1}"#;
        assert!(serde_json::from_str::<BalanceSheetEarningsProofInput>(overprecise).is_err());

        let huge = Decimal::MAX;
        let tiny = Decimal::new(1, 28);
        let input = BalanceSheetEarningsProofInput {
            reported_cumulative_earnings: usd_signed(huge),
            cumulative_dividends_paid: usd(tiny),
            new_capital_stock_proceeds: usd(Decimal::ZERO),
            stock_repurchase_outlays: usd(Decimal::ZERO),
            opening_net_working_capital: usd_signed(Decimal::ZERO),
            ending_net_working_capital: usd_signed(Decimal::ZERO),
            opening_net_fixed_and_other_assets: usd(Decimal::ZERO),
            ending_net_fixed_and_other_assets: usd(huge),
            opening_senior_obligations: usd(Decimal::ZERO),
            ending_senior_obligations: usd(Decimal::ZERO),
            common_shares: sh(Decimal::ONE),
            period_count: 1,
        };
        assert!(try_kernel_fast_path(&input, Currency::USD).is_none());
        let audit = BalanceSheetEarningsProofAudit::try_new(&input).unwrap();
        assert!(!audit.reported_earnings_overstated());
    }

    proptest! {
        #[test]
        fn prop_balance_sheet_earnings_proof_kernel_matches_bigint(
            reported in -500_000i64..=500_000,
            divs in 0i64..=200_000,
            proceeds in 0i64..=200_000,
            buybacks in 0i64..=200_000,
            open_wc in -200_000i64..=200_000,
            end_wc in -200_000i64..=200_000,
            open_fix in 0i64..=500_000,
            end_fix in 0i64..=500_000,
            open_sen in 0i64..=500_000,
            end_sen in 0i64..=500_000,
            shares in 1i64..=500_000,
            periods in 1u64..=20,
            m_scale in 0u32..=4,
            s_scale in 0u32..=4,
        ) {
            let m = |v: i64| Decimal::from_i128_with_scale(i128::from(v), m_scale);
            let input = BalanceSheetEarningsProofInput {
                reported_cumulative_earnings: usd_signed(m(reported)),
                cumulative_dividends_paid: usd(m(divs)),
                new_capital_stock_proceeds: usd(m(proceeds)),
                stock_repurchase_outlays: usd(m(buybacks)),
                opening_net_working_capital: usd_signed(m(open_wc)),
                ending_net_working_capital: usd_signed(m(end_wc)),
                opening_net_fixed_and_other_assets: usd(m(open_fix)),
                ending_net_fixed_and_other_assets: usd(m(end_fix)),
                opening_senior_obligations: usd(m(open_sen)),
                ending_senior_obligations: usd(m(end_sen)),
                common_shares: sh(Decimal::from_i128_with_scale(i128::from(shares), s_scale)),
                period_count: periods,
            };

            let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
            let fallback = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}

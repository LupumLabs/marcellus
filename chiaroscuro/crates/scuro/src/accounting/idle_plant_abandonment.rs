//! Idle-plant carrying expense, surplus-bypassed idle depreciation, and
//! non-operating property abandonment value uplift (Graham and Dodd,
//! *Security Analysis*, Ch. 32, pp. 430-431: Youngstown Sheet and Tube,
//! Stewart Warner, Botany Worsted Mills, and Cumberland Pipe Line Co.).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::idle_plant_abandonment::{
    IdlePlantKernelError, KernelIdlePlantInput, evaluate_idle_plant_abandonment,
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

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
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

/// Inputs for an idle-plant carrying-expense and abandonment-value audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IdlePlantAbandonmentInput {
    /// Reported consolidated EBIT after deducting idle-plant carrying expense.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_ebit: Money,
    /// Annual carrying expense on idle/non-operating properties charged to income.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub idle_plant_carrying_expense: NonNegativeMoney,
    /// Annual idle-plant depreciation bypassed directly to surplus (Stewart Warner).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub idle_plant_depreciation_to_surplus: NonNegativeMoney,
    /// Annual fixed charges (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_fixed_charges: NonNegativeMoney,
    /// Common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Net disposal/salvage cash proceeds realizable on sale (`0` = pure abandonment).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub net_disposal_proceeds: NonNegativeMoney,
    /// One-time exit/demolition/remediation costs required to abandon or dispose.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub disposal_costs: NonNegativeMoney,
    /// Caller-supplied positive capitalization rate (e.g., `0.10` for 10x earnings).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub capitalization_rate: Decimal,
}

/// Rejection reasons for [`IdlePlantAbandonmentAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidIdlePlantAbandonmentAudit {
    ZeroFixedCharges,
    ZeroCommonShares,
    NonPositiveCapitalizationRate,
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
}

impl fmt::Display for InvalidIdlePlantAbandonmentAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroFixedCharges => write!(f, "annual fixed charges must be strictly positive"),
            Self::ZeroCommonShares => write!(f, "common shares must be strictly positive"),
            Self::NonPositiveCapitalizationRate => {
                write!(f, "capitalization rate must be strictly positive")
            }
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
        }
    }
}

impl std::error::Error for InvalidIdlePlantAbandonmentAudit {}

/// Validated idle-plant carrying-expense and abandonment-value audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IdlePlantAbandonmentAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    core_operating_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_inclusive_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    core_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_inclusive_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_abandonment_cash_flow: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    abandonment_cash_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capitalized_drag_eliminated: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_capitalized_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_abandonment_value_uplift: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    abandonment_value_uplift_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_abandonment_intrinsic_value: ExactRational,
    abandonment_value_accretive: bool,
    surplus_bypass_detected: bool,
}

impl IdlePlantAbandonmentAudit {
    /// Validate inputs and evaluate the idle-plant carrying-expense and
    /// abandonment-value audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::idle_plant_abandonment`
    /// and falls back to exact `BigInt` arithmetic whenever fixed-width scaling
    /// overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidIdlePlantAbandonmentAudit`] on currency mismatch, zero
    /// fixed charges, zero common shares, or non-positive capitalization rate.
    pub fn try_new(
        input: &IdlePlantAbandonmentInput,
    ) -> Result<Self, InvalidIdlePlantAbandonmentAudit> {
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
    pub fn core_operating_ebit_ratio_string(&self) -> String {
        self.core_operating_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn full_inclusive_ebit_ratio_string(&self) -> String {
        self.full_inclusive_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn reported_coverage_ratio_string(&self) -> String {
        self.reported_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn core_coverage_ratio_string(&self) -> String {
        self.core_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn full_inclusive_coverage_ratio_string(&self) -> String {
        self.full_inclusive_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn net_abandonment_cash_flow_ratio_string(&self) -> String {
        self.net_abandonment_cash_flow.to_ratio_string()
    }

    #[must_use]
    pub fn abandonment_cash_per_share_ratio_string(&self) -> String {
        self.abandonment_cash_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn capitalized_drag_eliminated_ratio_string(&self) -> String {
        self.capitalized_drag_eliminated.to_ratio_string()
    }

    #[must_use]
    pub fn reported_capitalized_value_ratio_string(&self) -> String {
        self.reported_capitalized_value.to_ratio_string()
    }

    #[must_use]
    pub fn total_abandonment_value_uplift_ratio_string(&self) -> String {
        self.total_abandonment_value_uplift.to_ratio_string()
    }

    #[must_use]
    pub fn abandonment_value_uplift_per_share_ratio_string(&self) -> String {
        self.abandonment_value_uplift_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn post_abandonment_intrinsic_value_ratio_string(&self) -> String {
        self.post_abandonment_intrinsic_value.to_ratio_string()
    }

    #[must_use]
    pub const fn abandonment_value_accretive(&self) -> bool {
        self.abandonment_value_accretive
    }

    #[must_use]
    pub const fn surplus_bypass_detected(&self) -> bool {
        self.surplus_bypass_detected
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidIdlePlantAbandonmentAudit> {
    if actual != expected {
        return Err(InvalidIdlePlantAbandonmentAudit::CurrencyMismatch { expected, actual });
    }
    Ok(())
}

fn validate_input(
    input: &IdlePlantAbandonmentInput,
) -> Result<Currency, InvalidIdlePlantAbandonmentAudit> {
    let currency = input.reported_ebit.currency();
    check_currency(currency, input.idle_plant_carrying_expense.currency())?;
    check_currency(
        currency,
        input.idle_plant_depreciation_to_surplus.currency(),
    )?;
    check_currency(currency, input.annual_fixed_charges.currency())?;
    check_currency(currency, input.net_disposal_proceeds.currency())?;
    check_currency(currency, input.disposal_costs.currency())?;

    if input.annual_fixed_charges.amount().is_zero() {
        return Err(InvalidIdlePlantAbandonmentAudit::ZeroFixedCharges);
    }
    if input.common_shares.amount().is_zero() {
        return Err(InvalidIdlePlantAbandonmentAudit::ZeroCommonShares);
    }
    if input.capitalization_rate <= Decimal::ZERO {
        return Err(InvalidIdlePlantAbandonmentAudit::NonPositiveCapitalizationRate);
    }
    Ok(currency)
}

fn monetary_scale(input: &IdlePlantAbandonmentInput) -> u32 {
    [
        input.reported_ebit.amount(),
        input.idle_plant_carrying_expense.amount(),
        input.idle_plant_depreciation_to_surplus.amount(),
        input.annual_fixed_charges.amount(),
        input.net_disposal_proceeds.amount(),
        input.disposal_costs.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0)
}

fn try_kernel_fast_path(
    input: &IdlePlantAbandonmentInput,
    currency: Currency,
) -> Option<IdlePlantAbandonmentAudit> {
    let m_scale = monetary_scale(input);
    let s_scale = input.common_shares.amount().normalize().scale();
    let r_scale = input.capitalization_rate.normalize().scale();
    let cap_rate_den = 10u128.checked_pow(r_scale)?;

    let kernel_input = KernelIdlePlantInput {
        reported_ebit: decimal_to_scaled_i128(
            canonical_decimal(input.reported_ebit.amount()),
            m_scale,
        )?,
        idle_plant_carrying_expense: decimal_to_scaled_u128(
            canonical_decimal(input.idle_plant_carrying_expense.amount()),
            m_scale,
        )?,
        idle_plant_depreciation_to_surplus: decimal_to_scaled_u128(
            canonical_decimal(input.idle_plant_depreciation_to_surplus.amount()),
            m_scale,
        )?,
        annual_fixed_charges: decimal_to_scaled_u128(
            canonical_decimal(input.annual_fixed_charges.amount()),
            m_scale,
        )?,
        common_shares: decimal_to_scaled_u128(
            canonical_decimal(input.common_shares.amount()),
            s_scale,
        )?,
        net_disposal_proceeds: decimal_to_scaled_u128(
            canonical_decimal(input.net_disposal_proceeds.amount()),
            m_scale,
        )?,
        disposal_costs: decimal_to_scaled_u128(
            canonical_decimal(input.disposal_costs.amount()),
            m_scale,
        )?,
        cap_rate_num: decimal_to_scaled_u128(
            canonical_decimal(input.capitalization_rate),
            r_scale,
        )?,
        cap_rate_den,
    };

    let audit = match evaluate_idle_plant_abandonment(kernel_input) {
        Ok(audit) => audit,
        Err(IdlePlantKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    let m_den = pow10_bigint(m_scale);
    Some(IdlePlantAbandonmentAudit {
        currency,
        core_operating_ebit: ExactRational::new_reduced(
            BigInt::from(audit.core_operating_ebit),
            m_den.clone(),
        ),
        full_inclusive_ebit: ExactRational::new_reduced(
            BigInt::from(audit.full_inclusive_ebit),
            m_den.clone(),
        ),
        reported_coverage: kernel_i128_ratio_to_exact(audit.reported_coverage),
        core_coverage: kernel_i128_ratio_to_exact(audit.core_coverage),
        full_inclusive_coverage: kernel_i128_ratio_to_exact(audit.full_inclusive_coverage),
        net_abandonment_cash_flow: ExactRational::new_reduced(
            BigInt::from(audit.net_abandonment_cash_flow),
            m_den,
        ),
        abandonment_cash_per_share: kernel_per_share_i128_to_exact(
            audit.abandonment_cash_per_share,
            m_scale,
            s_scale,
        ),
        capitalized_drag_eliminated: kernel_scaled_u128_ratio_to_exact(
            audit.capitalized_drag_eliminated,
            m_scale,
        ),
        reported_capitalized_value: kernel_scaled_i128_ratio_to_exact(
            audit.reported_capitalized_value,
            m_scale,
        ),
        total_abandonment_value_uplift: kernel_scaled_i128_ratio_to_exact(
            audit.total_abandonment_value_uplift,
            m_scale,
        ),
        abandonment_value_uplift_per_share: kernel_per_share_i128_to_exact(
            audit.abandonment_value_uplift_per_share,
            m_scale,
            s_scale,
        ),
        post_abandonment_intrinsic_value: kernel_scaled_i128_ratio_to_exact(
            audit.post_abandonment_intrinsic_value,
            m_scale,
        ),
        abandonment_value_accretive: audit.abandonment_value_accretive,
        surplus_bypass_detected: audit.surplus_bypass_detected,
    })
}

fn evaluate_bigint_fallback(
    input: &IdlePlantAbandonmentInput,
    currency: Currency,
) -> IdlePlantAbandonmentAudit {
    let m_scale = monetary_scale(input);
    let s_scale = input.common_shares.amount().normalize().scale();
    let r_scale = input.capitalization_rate.normalize().scale();
    let m_den = pow10_bigint(m_scale);
    let s_mul = pow10_bigint(s_scale);

    let rep = decimal_to_bigint_scaled(input.reported_ebit.amount(), m_scale);
    let carry = decimal_to_bigint_scaled(input.idle_plant_carrying_expense.amount(), m_scale);
    let dep_surp =
        decimal_to_bigint_scaled(input.idle_plant_depreciation_to_surplus.amount(), m_scale);
    let fc = decimal_to_bigint_scaled(input.annual_fixed_charges.amount(), m_scale);
    let shares = decimal_to_bigint_scaled(input.common_shares.amount(), s_scale);
    let proceeds = decimal_to_bigint_scaled(input.net_disposal_proceeds.amount(), m_scale);
    let costs = decimal_to_bigint_scaled(input.disposal_costs.amount(), m_scale);
    let r_num = decimal_to_bigint_scaled(input.capitalization_rate, r_scale);
    let r_den = pow10_bigint(r_scale);

    let core = &rep + &carry;
    let full = &rep - &dep_surp;
    let net_cash = &proceeds - &costs;

    let uplift_num = &carry * &r_den + &net_cash * &r_num;
    let post_num = &core * &r_den + &net_cash * &r_num;
    let zero = BigInt::from(0u8);

    IdlePlantAbandonmentAudit {
        currency,
        core_operating_ebit: ExactRational::new_reduced(core.clone(), m_den.clone()),
        full_inclusive_ebit: ExactRational::new_reduced(full.clone(), m_den.clone()),
        reported_coverage: ExactRational::new_reduced(rep.clone(), fc.clone()),
        core_coverage: ExactRational::new_reduced(core, fc.clone()),
        full_inclusive_coverage: ExactRational::new_reduced(full, fc),
        net_abandonment_cash_flow: ExactRational::new_reduced(net_cash.clone(), m_den.clone()),
        abandonment_cash_per_share: ExactRational::new_reduced(net_cash * &s_mul, &shares * &m_den),
        capitalized_drag_eliminated: ExactRational::new_reduced(carry * &r_den, &r_num * &m_den),
        reported_capitalized_value: ExactRational::new_reduced(rep * &r_den, &r_num * &m_den),
        abandonment_value_accretive: uplift_num > zero,
        surplus_bypass_detected: dep_surp > zero,
        total_abandonment_value_uplift: ExactRational::new_reduced(
            uplift_num.clone(),
            &r_num * &m_den,
        ),
        abandonment_value_uplift_per_share: ExactRational::new_reduced(
            uplift_num * &s_mul,
            &r_num * &shares * &m_den,
        ),
        post_abandonment_intrinsic_value: ExactRational::new_reduced(post_num, &r_num * &m_den),
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn d(s: &str) -> Decimal {
        Decimal::from_str_exact(s).unwrap()
    }

    fn usd(amount: Decimal) -> Money {
        Money::new(amount, Currency::USD)
    }

    fn nn_usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::new(amount, Currency::USD).unwrap()
    }

    #[test]
    fn cumberland_pipe_line_and_stewart_warner_audit() {
        let input = IdlePlantAbandonmentInput {
            reported_ebit: usd(d("500000.00")),
            idle_plant_carrying_expense: nn_usd(d("200000.00")),
            idle_plant_depreciation_to_surplus: nn_usd(d("100000.00")),
            annual_fixed_charges: nn_usd(d("100000.00")),
            common_shares: ShareQuantity::new(d("100000.00")).unwrap(),
            net_disposal_proceeds: nn_usd(d("7200000.00")),
            disposal_costs: nn_usd(d("0.00")),
            capitalization_rate: d("0.10"),
        };
        let fast =
            try_kernel_fast_path(&input, Currency::USD).expect("trailing-zero fixture hits kernel");
        let audit = IdlePlantAbandonmentAudit::try_new(&input).unwrap();
        let fallback = evaluate_bigint_fallback(&input, Currency::USD);
        assert_eq!(fast, audit);
        assert_eq!(audit, fallback);
        assert_eq!(audit.full_inclusive_ebit_ratio_string(), "400000");
        assert_eq!(audit.core_operating_ebit_ratio_string(), "700000");
        assert_eq!(audit.abandonment_cash_per_share_ratio_string(), "72");
        assert_eq!(
            audit.abandonment_value_uplift_per_share_ratio_string(),
            "92"
        );
        assert!(audit.abandonment_value_accretive());
        assert!(audit.surplus_bypass_detected());
    }

    #[test]
    fn rejects_invalid_inputs_and_handles_bigint_fallback() {
        let bad_rate = IdlePlantAbandonmentInput {
            reported_ebit: usd(d("100")),
            idle_plant_carrying_expense: nn_usd(d("10")),
            idle_plant_depreciation_to_surplus: nn_usd(d("0")),
            annual_fixed_charges: nn_usd(d("10")),
            common_shares: ShareQuantity::new(d("10")).unwrap(),
            net_disposal_proceeds: nn_usd(d("0")),
            disposal_costs: nn_usd(d("0")),
            capitalization_rate: d("-0.0"),
        };
        assert_eq!(
            IdlePlantAbandonmentAudit::try_new(&bad_rate),
            Err(InvalidIdlePlantAbandonmentAudit::NonPositiveCapitalizationRate)
        );

        let wide = IdlePlantAbandonmentInput {
            reported_ebit: usd(Decimal::MAX),
            idle_plant_carrying_expense: nn_usd(Decimal::MAX),
            idle_plant_depreciation_to_surplus: nn_usd(d("0")),
            annual_fixed_charges: nn_usd(d("1")),
            common_shares: ShareQuantity::new(d("1")).unwrap(),
            net_disposal_proceeds: nn_usd(d("0")),
            disposal_costs: nn_usd(d("0")),
            capitalization_rate: d("0.00000000000000000001"),
        };
        let audit = IdlePlantAbandonmentAudit::try_new(&wide).unwrap();
        assert!(audit.abandonment_value_accretive());

        // P1 regression: reject overprecision (>28 fractional digits) and >64-byte share strings.
        let overprecision_json = r#"{"reported_ebit":{"amount":"100","currency":"USD"},"idle_plant_carrying_expense":{"amount":"10","currency":"USD"},"idle_plant_depreciation_to_surplus":{"amount":"0","currency":"USD"},"annual_fixed_charges":{"amount":"10","currency":"USD"},"common_shares":"1.00000000000000000000000000001","net_disposal_proceeds":{"amount":"0","currency":"USD"},"disposal_costs":{"amount":"0","currency":"USD"},"capitalization_rate":"0.10"}"#;
        assert!(serde_json::from_str::<IdlePlantAbandonmentInput>(overprecision_json).is_err());

        let overlong_shares = format!("1{}", "0".repeat(64));
        let overlong_json = format!(
            r#"{{"reported_ebit":{{"amount":"100","currency":"USD"}},"idle_plant_carrying_expense":{{"amount":"10","currency":"USD"}},"idle_plant_depreciation_to_surplus":{{"amount":"0","currency":"USD"}},"annual_fixed_charges":{{"amount":"10","currency":"USD"}},"common_shares":"{overlong_shares}","net_disposal_proceeds":{{"amount":"0","currency":"USD"}},"disposal_costs":{{"amount":"0","currency":"USD"}},"capitalization_rate":"0.10"}}"#
        );
        assert!(serde_json::from_str::<IdlePlantAbandonmentInput>(&overlong_json).is_err());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            rep in -100_000i64..100_000,
            carry in 0u64..50_000,
            dep_s in 0u64..50_000,
            fc in 1u64..50_000,
            shares in 1u64..50_000,
            proceeds in 0u64..50_000,
            costs in 0u64..50_000,
            cap_bps in 1u64..10_000,
        ) {
            let input = IdlePlantAbandonmentInput {
                reported_ebit: usd(Decimal::new(rep, 2)),
                idle_plant_carrying_expense: nn_usd(Decimal::new(i64::try_from(carry).unwrap(), 2)),
                idle_plant_depreciation_to_surplus: nn_usd(Decimal::new(i64::try_from(dep_s).unwrap(), 2)),
                annual_fixed_charges: nn_usd(Decimal::new(i64::try_from(fc).unwrap(), 2)),
                common_shares: ShareQuantity::new(Decimal::new(i64::try_from(shares).unwrap(), 1)).unwrap(),
                net_disposal_proceeds: nn_usd(Decimal::new(i64::try_from(proceeds).unwrap(), 2)),
                disposal_costs: nn_usd(Decimal::new(i64::try_from(costs).unwrap(), 2)),
                capitalization_rate: Decimal::new(i64::try_from(cap_bps).unwrap(), 4),
            };
            let fast = try_kernel_fast_path(&input, Currency::USD)
                .expect("bounded proptest input fits kernel");
            let slow = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, slow);
        }
    }
}

//! Multi-period Normal-Stock / LIFO vs. FIFO inventory valuation, clean-surplus
//! valuation-reserve conservation, rising-market paper-profit illusion, full
//! price-cycle self-cancellation, and normal-stock liquidation reserve release
//! (Graham and Dodd, *Security Analysis*, Ch. 32, pp. 429-430: National Lead Co.
//! and Swift & Co.).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::inventory_valuation::{
    InventoryValuationKernelError, KernelInventoryPeriod, KernelInventoryValuationInput,
    MAX_INVENTORY_PERIODS as KERNEL_MAX_INVENTORY_PERIODS, evaluate_inventory_valuation,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney};

/// Maximum number of periods admitted in one inventory-valuation audit.
pub const MAX_INVENTORY_PERIODS: usize = KERNEL_MAX_INVENTORY_PERIODS;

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
    NonNegativeMoney::try_from(money).map_err(D::Error::custom)
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<InventoryPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedPeriodsVisitor;

    impl<'de> Visitor<'de> for BoundedPeriodsVisitor {
        type Value = Vec<InventoryPeriodSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_INVENTORY_PERIODS} inventory valuation periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq.size_hint().unwrap_or(0).min(MAX_INVENTORY_PERIODS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<InventoryPeriodSpec>()? {
                if items.len() == MAX_INVENTORY_PERIODS {
                    return Err(A::Error::custom(format!(
                        "inventory valuation accepts at most {MAX_INVENTORY_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedPeriodsVisitor)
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

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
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

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

/// One period in a multi-period FIFO vs. Normal-Stock inventory valuation audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InventoryPeriodSpec {
    /// Period operating flow before inventory-carrying change (`sales - opex - purchases`).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_flow_before_inventory_change: Money,
    /// Ending physical inventory units held at period close (`>= 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ending_units: Decimal,
    /// Ending replacement / FIFO carrying cost per unit (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_unit_cost: NonNegativeMoney,
}

/// Inputs for a multi-period FIFO vs. Normal-Stock inventory valuation audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InventoryValuationInput {
    /// Contractual / physical normal-stock base layer (`>= 0`; `0` collapses to FIFO).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub base_stock_units: Decimal,
    /// Fixed normal-stock / base-stock carrying cost per unit (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub base_unit_cost: NonNegativeMoney,
    /// Opening physical inventory units held at start of period 1 (`>= 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub opening_units: Decimal,
    /// Opening replacement / FIFO carrying cost per unit (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_unit_cost: NonNegativeMoney,
    /// Ordered reporting periods (`1..=MAX_INVENTORY_PERIODS`).
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<InventoryPeriodSpec>,
}

/// Rejection reasons for [`InventoryValuationAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidInventoryValuationAudit {
    NegativeBaseStockUnits,
    NegativeOpeningUnits,
    NegativePeriodUnits {
        index: usize,
    },
    ZeroBaseUnitCost,
    ZeroOpeningUnitCost,
    EmptyPeriods,
    TooManyPeriods {
        count: usize,
        max: usize,
    },
    ZeroPeriodUnitCost {
        index: usize,
    },
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
}

impl fmt::Display for InvalidInventoryValuationAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NegativeBaseStockUnits => write!(f, "base stock units cannot be negative"),
            Self::NegativeOpeningUnits => write!(f, "opening inventory units cannot be negative"),
            Self::NegativePeriodUnits { index } => {
                write!(
                    f,
                    "period {index} ending inventory units cannot be negative"
                )
            }
            Self::ZeroBaseUnitCost => write!(f, "base unit cost must be strictly positive"),
            Self::ZeroOpeningUnitCost => write!(f, "opening unit cost must be strictly positive"),
            Self::EmptyPeriods => write!(f, "inventory valuation requires at least one period"),
            Self::TooManyPeriods { count, max } => {
                write!(f, "period count {count} exceeds maximum {max}")
            }
            Self::ZeroPeriodUnitCost { index } => {
                write!(
                    f,
                    "period {index} ending unit cost must be strictly positive"
                )
            }
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
        }
    }
}

impl std::error::Error for InvalidInventoryValuationAudit {}

/// Validated multi-period FIFO vs. Normal-Stock inventory valuation audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct InventoryValuationAudit {
    currency: Currency,
    period_count: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_fifo_inventory: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_fifo_inventory: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_normal_stock_inventory: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_normal_stock_inventory: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_valuation_reserve: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_valuation_reserve: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_fifo_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_normal_stock_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_paper_inventory_profit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_abs_period_paper_profit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_abs_period_paper_profit: ExactRational,
    peak_distortion_period_index: usize,
    base_stock_dip_period_count: usize,
    fifo_overstates_cumulative: bool,
    cycle_self_canceled: bool,
}

impl InventoryValuationAudit {
    /// Validate inputs and evaluate the multi-period FIFO vs. Normal-Stock audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::inventory_valuation` and
    /// falls back to exact `BigInt` arithmetic whenever fixed-width scaling
    /// overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidInventoryValuationAudit`] on currency mismatch, negative
    /// unit quantities, zero unit costs, or empty/oversized period lists.
    pub fn try_new(
        input: &InventoryValuationInput,
    ) -> Result<Self, InvalidInventoryValuationAudit> {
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
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    #[must_use]
    pub fn opening_fifo_inventory_ratio_string(&self) -> String {
        self.opening_fifo_inventory.to_ratio_string()
    }

    #[must_use]
    pub fn ending_fifo_inventory_ratio_string(&self) -> String {
        self.ending_fifo_inventory.to_ratio_string()
    }

    #[must_use]
    pub fn opening_normal_stock_inventory_ratio_string(&self) -> String {
        self.opening_normal_stock_inventory.to_ratio_string()
    }

    #[must_use]
    pub fn ending_normal_stock_inventory_ratio_string(&self) -> String {
        self.ending_normal_stock_inventory.to_ratio_string()
    }

    #[must_use]
    pub fn opening_valuation_reserve_ratio_string(&self) -> String {
        self.opening_valuation_reserve.to_ratio_string()
    }

    #[must_use]
    pub fn ending_valuation_reserve_ratio_string(&self) -> String {
        self.ending_valuation_reserve.to_ratio_string()
    }

    #[must_use]
    pub fn cumulative_fifo_earnings_ratio_string(&self) -> String {
        self.cumulative_fifo_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn cumulative_normal_stock_earnings_ratio_string(&self) -> String {
        self.cumulative_normal_stock_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn cumulative_paper_inventory_profit_ratio_string(&self) -> String {
        self.cumulative_paper_inventory_profit.to_ratio_string()
    }

    #[must_use]
    pub fn total_abs_period_paper_profit_ratio_string(&self) -> String {
        self.total_abs_period_paper_profit.to_ratio_string()
    }

    #[must_use]
    pub fn max_abs_period_paper_profit_ratio_string(&self) -> String {
        self.max_abs_period_paper_profit.to_ratio_string()
    }

    #[must_use]
    pub const fn peak_distortion_period_index(&self) -> usize {
        self.peak_distortion_period_index
    }

    #[must_use]
    pub const fn base_stock_dip_period_count(&self) -> usize {
        self.base_stock_dip_period_count
    }

    #[must_use]
    pub const fn fifo_overstates_cumulative(&self) -> bool {
        self.fifo_overstates_cumulative
    }

    #[must_use]
    pub const fn cycle_self_canceled(&self) -> bool {
        self.cycle_self_canceled
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidInventoryValuationAudit> {
    if actual != expected {
        return Err(InvalidInventoryValuationAudit::CurrencyMismatch { expected, actual });
    }
    Ok(())
}

fn validate_input(
    input: &InventoryValuationInput,
) -> Result<Currency, InvalidInventoryValuationAudit> {
    let currency = input.base_unit_cost.currency();
    check_currency(currency, input.opening_unit_cost.currency())?;
    if input.base_stock_units < Decimal::ZERO {
        return Err(InvalidInventoryValuationAudit::NegativeBaseStockUnits);
    }
    if input.opening_units < Decimal::ZERO {
        return Err(InvalidInventoryValuationAudit::NegativeOpeningUnits);
    }
    if input.base_unit_cost.amount().is_zero() {
        return Err(InvalidInventoryValuationAudit::ZeroBaseUnitCost);
    }
    if input.opening_unit_cost.amount().is_zero() {
        return Err(InvalidInventoryValuationAudit::ZeroOpeningUnitCost);
    }
    if input.periods.is_empty() {
        return Err(InvalidInventoryValuationAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_INVENTORY_PERIODS {
        return Err(InvalidInventoryValuationAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_INVENTORY_PERIODS,
        });
    }
    for (index, period) in input.periods.iter().enumerate() {
        check_currency(
            currency,
            period.operating_flow_before_inventory_change.currency(),
        )?;
        check_currency(currency, period.ending_unit_cost.currency())?;
        if period.ending_units < Decimal::ZERO {
            return Err(InvalidInventoryValuationAudit::NegativePeriodUnits { index });
        }
        if period.ending_unit_cost.amount().is_zero() {
            return Err(InvalidInventoryValuationAudit::ZeroPeriodUnitCost { index });
        }
    }
    Ok(currency)
}

fn compute_scales(input: &InventoryValuationInput) -> (u32, u32, u32) {
    let mut u_scale = input
        .base_stock_units
        .normalize()
        .scale()
        .max(input.opening_units.normalize().scale());
    let mut c_scale = input
        .base_unit_cost
        .amount()
        .normalize()
        .scale()
        .max(input.opening_unit_cost.amount().normalize().scale());
    let mut f_scale = 0u32;
    for period in &input.periods {
        u_scale = u_scale.max(period.ending_units.normalize().scale());
        c_scale = c_scale.max(period.ending_unit_cost.amount().normalize().scale());
        f_scale = f_scale.max(
            period
                .operating_flow_before_inventory_change
                .amount()
                .normalize()
                .scale(),
        );
    }
    (u_scale, c_scale, f_scale)
}

fn try_kernel_fast_path(
    input: &InventoryValuationInput,
    currency: Currency,
) -> Option<InventoryValuationAudit> {
    let (u_scale, c_scale, f_scale) = compute_scales(input);
    let m_scale = f_scale.max(u_scale.checked_add(c_scale)?);
    if m_scale > 28 {
        return None;
    }
    let c_eff_scale = m_scale - u_scale;

    let base_stock_units =
        decimal_to_scaled_u128(canonical_decimal(input.base_stock_units), u_scale)?;
    let opening_units = decimal_to_scaled_u128(canonical_decimal(input.opening_units), u_scale)?;
    let base_unit_cost = decimal_to_scaled_u128(
        canonical_decimal(input.base_unit_cost.amount()),
        c_eff_scale,
    )?;
    let opening_unit_cost = decimal_to_scaled_u128(
        canonical_decimal(input.opening_unit_cost.amount()),
        c_eff_scale,
    )?;

    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for period in &input.periods {
        kernel_periods.push(KernelInventoryPeriod {
            operating_flow_before_inventory_change: decimal_to_scaled_i128(
                canonical_decimal(period.operating_flow_before_inventory_change.amount()),
                m_scale,
            )?,
            ending_units: decimal_to_scaled_u128(canonical_decimal(period.ending_units), u_scale)?,
            ending_unit_cost: decimal_to_scaled_u128(
                canonical_decimal(period.ending_unit_cost.amount()),
                c_eff_scale,
            )?,
        });
    }

    let kernel_input = KernelInventoryValuationInput {
        base_stock_units,
        base_unit_cost,
        opening_units,
        opening_unit_cost,
    };

    let audit = match evaluate_inventory_valuation(kernel_input, &kernel_periods) {
        Ok(audit) => audit,
        Err(InventoryValuationKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    Some(InventoryValuationAudit {
        currency,
        period_count: audit.period_count,
        opening_fifo_inventory: scaled_u128_to_exact(audit.opening_fifo_inventory, m_scale),
        ending_fifo_inventory: scaled_u128_to_exact(audit.ending_fifo_inventory, m_scale),
        opening_normal_stock_inventory: scaled_u128_to_exact(
            audit.opening_normal_stock_inventory,
            m_scale,
        ),
        ending_normal_stock_inventory: scaled_u128_to_exact(
            audit.ending_normal_stock_inventory,
            m_scale,
        ),
        opening_valuation_reserve: scaled_i128_to_exact(audit.opening_valuation_reserve, m_scale),
        ending_valuation_reserve: scaled_i128_to_exact(audit.ending_valuation_reserve, m_scale),
        cumulative_fifo_earnings: scaled_i128_to_exact(audit.cumulative_fifo_earnings, m_scale),
        cumulative_normal_stock_earnings: scaled_i128_to_exact(
            audit.cumulative_normal_stock_earnings,
            m_scale,
        ),
        cumulative_paper_inventory_profit: scaled_i128_to_exact(
            audit.cumulative_paper_inventory_profit,
            m_scale,
        ),
        total_abs_period_paper_profit: scaled_u128_to_exact(
            audit.total_abs_period_paper_profit,
            m_scale,
        ),
        max_abs_period_paper_profit: scaled_u128_to_exact(
            audit.max_abs_period_paper_profit,
            m_scale,
        ),
        peak_distortion_period_index: audit.peak_distortion_period_index,
        base_stock_dip_period_count: audit.base_stock_dip_period_count,
        fifo_overstates_cumulative: audit.fifo_overstates_cumulative,
        cycle_self_canceled: audit.cycle_self_canceled,
    })
}

fn snapshot_bigint(
    base_units: &BigInt,
    base_cost: &BigInt,
    units: &BigInt,
    unit_cost: &BigInt,
) -> (BigInt, BigInt, BigInt) {
    let fifo = units * unit_cost;
    let base_layer = if units < base_units {
        units
    } else {
        base_units
    };
    let excess = units - base_layer;
    let normal = base_layer * base_cost + excess * unit_cost;
    let reserve = &fifo - &normal;
    (fifo, normal, reserve)
}

fn evaluate_bigint_fallback(
    input: &InventoryValuationInput,
    currency: Currency,
) -> InventoryValuationAudit {
    let (u_scale, c_scale, f_scale) = compute_scales(input);
    let m_scale = f_scale.max(u_scale + c_scale);
    let c_eff_scale = m_scale - u_scale;
    let den = pow10_bigint(m_scale);

    let base_units = decimal_to_bigint_scaled(input.base_stock_units, u_scale);
    let base_cost = decimal_to_bigint_scaled(input.base_unit_cost.amount(), c_eff_scale);
    let open_units = decimal_to_bigint_scaled(input.opening_units, u_scale);
    let open_cost = decimal_to_bigint_scaled(input.opening_unit_cost.amount(), c_eff_scale);

    let (open_fifo, open_normal, open_res) =
        snapshot_bigint(&base_units, &base_cost, &open_units, &open_cost);

    let mut prev_fifo = open_fifo.clone();
    let mut prev_normal = open_normal.clone();
    let mut prev_res = open_res.clone();
    let mut cum_fifo = BigInt::from(0u8);
    let mut cum_normal = BigInt::from(0u8);
    let mut total_abs = BigInt::from(0u8);
    let mut max_abs = BigInt::from(0u8);
    let mut peak_idx = 0usize;
    let mut dip_count = 0usize;

    for (index, period) in input.periods.iter().enumerate() {
        let flow = decimal_to_bigint_scaled(
            period.operating_flow_before_inventory_change.amount(),
            m_scale,
        );
        let units = decimal_to_bigint_scaled(period.ending_units, u_scale);
        let cost = decimal_to_bigint_scaled(period.ending_unit_cost.amount(), c_eff_scale);
        let (curr_fifo, curr_normal, curr_res) =
            snapshot_bigint(&base_units, &base_cost, &units, &cost);

        cum_fifo += &flow + (&curr_fifo - &prev_fifo);
        cum_normal += &flow + (&curr_normal - &prev_normal);

        let paper = &curr_res - &prev_res;
        let abs_paper = if paper < BigInt::from(0u8) {
            -paper
        } else {
            paper
        };
        total_abs += &abs_paper;
        if index == 0 || abs_paper > max_abs {
            max_abs = abs_paper;
            peak_idx = index;
        }
        if units < base_units {
            dip_count += 1;
        }
        prev_fifo = curr_fifo;
        prev_normal = curr_normal;
        prev_res = curr_res;
    }

    let cum_paper = &cum_fifo - &cum_normal;
    let zero = BigInt::from(0u8);

    InventoryValuationAudit {
        currency,
        period_count: input.periods.len(),
        opening_fifo_inventory: ExactRational::new_reduced(open_fifo, den.clone()),
        ending_fifo_inventory: ExactRational::new_reduced(prev_fifo, den.clone()),
        opening_normal_stock_inventory: ExactRational::new_reduced(open_normal, den.clone()),
        ending_normal_stock_inventory: ExactRational::new_reduced(prev_normal, den.clone()),
        opening_valuation_reserve: ExactRational::new_reduced(open_res, den.clone()),
        ending_valuation_reserve: ExactRational::new_reduced(prev_res, den.clone()),
        cumulative_fifo_earnings: ExactRational::new_reduced(cum_fifo, den.clone()),
        cumulative_normal_stock_earnings: ExactRational::new_reduced(cum_normal, den.clone()),
        fifo_overstates_cumulative: cum_paper > zero,
        cycle_self_canceled: cum_paper == zero,
        cumulative_paper_inventory_profit: ExactRational::new_reduced(cum_paper, den.clone()),
        total_abs_period_paper_profit: ExactRational::new_reduced(total_abs, den.clone()),
        max_abs_period_paper_profit: ExactRational::new_reduced(max_abs, den),
        peak_distortion_period_index: peak_idx,
        base_stock_dip_period_count: dip_count,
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
    fn national_lead_full_cycle_cancellation_and_liquidation_dip() {
        let input = InventoryValuationInput {
            base_stock_units: d("100"),
            base_unit_cost: nn_usd(d("5.00")),
            opening_units: d("100"),
            opening_unit_cost: nn_usd(d("6.00")),
            periods: vec![
                InventoryPeriodSpec {
                    operating_flow_before_inventory_change: usd(d("1000.00")),
                    ending_units: d("120"),
                    ending_unit_cost: nn_usd(d("11.00")),
                },
                InventoryPeriodSpec {
                    operating_flow_before_inventory_change: usd(d("1000.00")),
                    ending_units: d("110"),
                    ending_unit_cost: nn_usd(d("4.00")),
                },
                InventoryPeriodSpec {
                    operating_flow_before_inventory_change: usd(d("1000.00")),
                    ending_units: d("100"),
                    ending_unit_cost: nn_usd(d("6.00")),
                },
            ],
        };
        let fast =
            try_kernel_fast_path(&input, Currency::USD).expect("trailing-zero fixture hits kernel");
        let audit = InventoryValuationAudit::try_new(&input).unwrap();
        let fallback = evaluate_bigint_fallback(&input, Currency::USD);
        assert_eq!(fast, audit);
        assert_eq!(audit, fallback);
        assert!(audit.cycle_self_canceled());
        assert!(!audit.fifo_overstates_cumulative());
        assert_eq!(audit.cumulative_paper_inventory_profit_ratio_string(), "0");
        assert_eq!(audit.total_abs_period_paper_profit_ratio_string(), "1400");
        assert_eq!(audit.max_abs_period_paper_profit_ratio_string(), "700");
        assert_eq!(audit.peak_distortion_period_index(), 1);
        assert_eq!(audit.base_stock_dip_period_count(), 0);
    }

    #[test]
    fn rejects_currency_mismatch_negative_units_zero_costs_and_oversized_json() {
        let eur_cost = NonNegativeMoney::new(d("5"), Currency::EUR).unwrap();
        let bad_cur = InventoryValuationInput {
            base_stock_units: d("10"),
            base_unit_cost: nn_usd(d("5")),
            opening_units: d("10"),
            opening_unit_cost: eur_cost,
            periods: vec![InventoryPeriodSpec {
                operating_flow_before_inventory_change: usd(d("0")),
                ending_units: d("10"),
                ending_unit_cost: nn_usd(d("5")),
            }],
        };
        assert_eq!(
            InventoryValuationAudit::try_new(&bad_cur),
            Err(InvalidInventoryValuationAudit::CurrencyMismatch {
                expected: Currency::USD,
                actual: Currency::EUR,
            })
        );

        // Negative zero base_stock_units normalizes cleanly to zero.
        let neg_zero_input = InventoryValuationInput {
            base_stock_units: d("-0.0"),
            base_unit_cost: nn_usd(d("5")),
            opening_units: d("-0.0"),
            opening_unit_cost: nn_usd(d("6")),
            periods: vec![InventoryPeriodSpec {
                operating_flow_before_inventory_change: usd(d("100")),
                ending_units: d("-0.0"),
                ending_unit_cost: nn_usd(d("7")),
            }],
        };
        let nz = InventoryValuationAudit::try_new(&neg_zero_input).unwrap();
        assert!(nz.cycle_self_canceled());

        // Bounded SeqAccess rejects > MAX_INVENTORY_PERIODS in JSON.
        let periods_json = vec![
            r#"{"operating_flow_before_inventory_change":{"amount":"10","currency":"USD"},"ending_units":"5","ending_unit_cost":{"amount":"2","currency":"USD"}}"#;
            MAX_INVENTORY_PERIODS + 1
        ];
        let raw = format!(
            r#"{{"base_stock_units":"5","base_unit_cost":{{"amount":"1","currency":"USD"}},"opening_units":"5","opening_unit_cost":{{"amount":"2","currency":"USD"}},"periods":[{}]}}"#,
            periods_json.join(",")
        );
        assert!(serde_json::from_str::<InventoryValuationInput>(&raw).is_err());
    }

    #[test]
    fn high_scale_bigint_fallback_matches_exact_rationals() {
        // u_scale = 18, c_scale = 18 -> m_scale = 36 > 28 forces BigInt fallback.
        let input = InventoryValuationInput {
            base_stock_units: d("100.000000000000000001"),
            base_unit_cost: nn_usd(d("2.000000000000000001")),
            opening_units: d("100.000000000000000001"),
            opening_unit_cost: nn_usd(d("3.000000000000000001")),
            periods: vec![InventoryPeriodSpec {
                operating_flow_before_inventory_change: usd(d("50")),
                ending_units: d("100.000000000000000001"),
                ending_unit_cost: nn_usd(d("3.000000000000000001")),
            }],
        };
        assert!(try_kernel_fast_path(&input, Currency::USD).is_none());
        let audit = InventoryValuationAudit::try_new(&input).unwrap();
        assert!(audit.cycle_self_canceled());
        assert_eq!(audit.cumulative_fifo_earnings_ratio_string(), "50");
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            base_u in 0u64..5_000,
            base_c in 1u64..5_000,
            open_u in 0u64..5_000,
            open_c in 1u64..5_000,
            periods in proptest::collection::vec((-100_000i64..100_000, 0u64..5_000, 1u64..5_000), 1..=8),
        ) {
            let input = InventoryValuationInput {
                base_stock_units: Decimal::new(i64::try_from(base_u).unwrap(), 1),
                base_unit_cost: nn_usd(Decimal::new(i64::try_from(base_c).unwrap(), 2)),
                opening_units: Decimal::new(i64::try_from(open_u).unwrap(), 1),
                opening_unit_cost: nn_usd(Decimal::new(i64::try_from(open_c).unwrap(), 2)),
                periods: periods
                    .into_iter()
                    .map(|(f, u, c)| InventoryPeriodSpec {
                        operating_flow_before_inventory_change: usd(Decimal::new(f, 2)),
                        ending_units: Decimal::new(i64::try_from(u).unwrap(), 1),
                        ending_unit_cost: nn_usd(Decimal::new(i64::try_from(c).unwrap(), 2)),
                    })
                    .collect(),
            };
            let fast = try_kernel_fast_path(&input, Currency::USD)
                .expect("bounded proptest input fits kernel");
            let slow = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, slow);
        }
    }
}

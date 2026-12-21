//! Multi-tier corporate pyramiding, structural subordination, and pari passu
//! guarantee attribution (Graham and Dodd, *Security Analysis*, Ch. 16-17,
//! pp. 202-228; Ch. 48, pp. 644-653).

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::pyramid::{
    KernelPyramidTierInput, MAX_PYRAMID_TIERS as KERNEL_MAX_PYRAMID_TIERS,
    evaluate_corporate_pyramid,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum tiers admitted in one [`CorporatePyramid`] (operating entity plus
/// holding tiers).
pub const MAX_PYRAMID_TIERS: usize = KERNEL_MAX_PYRAMID_TIERS;

/// Maximum UTF-8 byte length admitted for a [`PyramidTierLabel`].
pub const MAX_PYRAMID_TIER_LABEL_LEN: usize = 64;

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

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

/// Validated non-empty entity label for one tier in a [`CorporatePyramid`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct PyramidTierLabel(String);

impl PyramidTierLabel {
    /// Construct a bounded, trimmed, non-empty pyramid tier label.
    ///
    /// # Errors
    /// Returns [`InvalidPyramidTierLabel`] when blank or exceeding
    /// [`MAX_PYRAMID_TIER_LABEL_LEN`] UTF-8 bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidPyramidTierLabel> {
        let trimmed = raw.into().trim().to_owned();
        if trimmed.is_empty() {
            return Err(InvalidPyramidTierLabel::Empty);
        }
        if trimmed.len() > MAX_PYRAMID_TIER_LABEL_LEN {
            return Err(InvalidPyramidTierLabel::TooLong {
                limit: MAX_PYRAMID_TIER_LABEL_LEN,
            });
        }
        Ok(Self(trimmed))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for PyramidTierLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LabelVisitor;

        impl Visitor<'_> for LabelVisitor {
            type Value = PyramidTierLabel;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "a non-empty string up to {MAX_PYRAMID_TIER_LABEL_LEN} UTF-8 bytes"
                )
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                if v.len() > MAX_PYRAMID_TIER_LABEL_LEN * 2 {
                    return Err(E::custom("pyramid tier label exceeds maximum byte length"));
                }
                PyramidTierLabel::try_new(v).map_err(E::custom)
            }
        }

        deserializer.deserialize_str(LabelVisitor)
    }
}

/// Why a [`PyramidTierLabel`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPyramidTierLabel {
    #[error("pyramid tier label must not be empty")]
    Empty,
    #[error("pyramid tier label exceeds maximum length of {limit} bytes")]
    TooLong { limit: usize },
}

/// Caller-supplied specification of one tier in a corporate pyramid.
///
/// Tier `0` is the operating entity (`ownership_of_subsidiary == 1`).
/// Every holding tier `k >= 1` holds `0 < ownership_of_subsidiary <= 1` of
/// tier `k - 1` and services both `own_fixed_charges` and any
/// `joint_and_several_guarantee_charges` (which rank pari passu with the
/// guarantor's own unsecured debt per Graham and Dodd Ch. 16-17, pp. 209-214).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PyramidTierSpec {
    pub label: PyramidTierLabel,
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ownership_of_subsidiary: Decimal,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub own_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub joint_and_several_guarantee_charges: NonNegativeMoney,
}

fn deserialize_bounded_tiers<'de, D>(deserializer: D) -> Result<Vec<PyramidTierSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct TiersVisitor;

    impl<'de> Visitor<'de> for TiersVisitor {
        type Value = Vec<PyramidTierSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of 1..={MAX_PYRAMID_TIERS} pyramid tier specifications"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut tiers = Vec::new();
            while let Some(item) = seq.next_element::<PyramidTierSpec>()? {
                if tiers.len() >= MAX_PYRAMID_TIERS {
                    return Err(A::Error::custom(format!(
                        "corporate pyramid exceeds maximum of {MAX_PYRAMID_TIERS} tiers"
                    )));
                }
                tiers.push(item);
            }
            Ok(tiers)
        }
    }

    deserializer.deserialize_seq(TiersVisitor)
}

/// Caller-supplied input for evaluating a multi-tier corporate pyramid.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorporatePyramidInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_income: Money,
    #[serde(deserialize_with = "deserialize_bounded_tiers")]
    pub tiers: Vec<PyramidTierSpec>,
}

/// Overall-basis consolidated coverage classification at one pyramid tier.
///
/// Precedence matches [`crate::CoverageOutcome`]: when attributed prior
/// charges are zero, [`Self::NoPriorCharges`] is emitted even if attributed
/// earnings are negative; when attributed prior charges are positive and
/// attributed earnings are negative, [`Self::OperatingDeficit`] is emitted
/// rather than a numeric coverage ratio (Graham and Dodd, Ch. 37).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum PyramidCoverageStatus {
    NoPriorCharges {
        attributed_earnings_rounded: Money,
        is_non_negative_earnings: bool,
    },
    NonNegativeEarnings {
        attributed_earnings_rounded: NonNegativeMoney,
        attributed_charges_rounded: NonNegativeMoney,
        approximate_multiple: Option<Decimal>,
        is_fully_covered: bool,
    },
    OperatingDeficit {
        attributed_earnings_rounded: Money,
        attributed_charges_rounded: NonNegativeMoney,
    },
}

impl PyramidCoverageStatus {
    #[must_use]
    pub const fn is_fully_covered(&self) -> bool {
        match *self {
            Self::NoPriorCharges {
                is_non_negative_earnings,
                ..
            } => is_non_negative_earnings,
            Self::NonNegativeEarnings {
                is_fully_covered, ..
            } => is_fully_covered,
            Self::OperatingDeficit { .. } => false,
        }
    }
}

/// Evaluated structural-subordination and coverage state for one pyramid tier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PyramidTierAssessment {
    label: PyramidTierLabel,
    tier_index: usize,
    ownership_of_subsidiary: Decimal,
    effective_tier_charges: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_economic_equity: ExactRational,
    cumulative_economic_equity_rounded: Decimal,
    is_majority_controlled_chain: bool,
    #[serde(serialize_with = "serialize_exact_rational")]
    upstream_cash_available: ExactRational,
    upstream_cash_rounded: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    residual_for_tier_common: ExactRational,
    residual_for_tier_common_rounded: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    overall_attributed_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overall_attributed_charges: ExactRational,
    overall_coverage: PyramidCoverageStatus,
}

impl PyramidTierAssessment {
    #[must_use]
    pub fn label(&self) -> &PyramidTierLabel {
        &self.label
    }

    #[must_use]
    pub const fn tier_index(&self) -> usize {
        self.tier_index
    }

    #[must_use]
    pub const fn ownership_of_subsidiary(&self) -> Decimal {
        self.ownership_of_subsidiary
    }

    #[must_use]
    pub const fn effective_tier_charges(&self) -> NonNegativeMoney {
        self.effective_tier_charges
    }

    #[must_use]
    pub fn cumulative_economic_equity_ratio_string(&self) -> String {
        self.cumulative_economic_equity.to_ratio_string()
    }

    #[must_use]
    pub const fn cumulative_economic_equity_rounded(&self) -> Decimal {
        self.cumulative_economic_equity_rounded
    }

    #[must_use]
    pub const fn is_majority_controlled_chain(&self) -> bool {
        self.is_majority_controlled_chain
    }

    #[must_use]
    pub const fn upstream_cash_rounded(&self) -> Money {
        self.upstream_cash_rounded
    }

    #[must_use]
    pub const fn residual_for_tier_common_rounded(&self) -> Money {
        self.residual_for_tier_common_rounded
    }

    #[must_use]
    pub fn is_common_equity_wiped_out(&self) -> bool {
        self.residual_for_tier_common.is_zero() || self.residual_for_tier_common.is_negative()
    }

    #[must_use]
    pub fn overall_coverage(&self) -> &PyramidCoverageStatus {
        &self.overall_coverage
    }

    /// Compare exact unrounded overall-basis coverage multiples between two
    /// non-negative-earnings tiers with positive attributed charges.
    ///
    /// Returns `None` when either tier has zero attributed charges or an
    /// operating deficit.
    #[must_use]
    pub fn cmp_overall_coverage(&self, other: &Self) -> Option<Ordering> {
        if self.overall_attributed_charges.is_zero()
            || other.overall_attributed_charges.is_zero()
            || self.overall_attributed_earnings.is_negative()
            || other.overall_attributed_earnings.is_negative()
        {
            return None;
        }
        let lhs = self
            .overall_attributed_earnings
            .div(&self.overall_attributed_charges)?;
        let rhs = other
            .overall_attributed_earnings
            .div(&other.overall_attributed_charges)?;
        Some(lhs.cmp(&rhs))
    }
}

/// Multi-tier corporate pyramid assessment exposing control-vs-equity
/// divergence, overall-basis coverage collapse, and structural-subordination
/// wipeout order (Graham and Dodd, Ch. 48, pp. 644-653).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CorporatePyramid {
    currency: Currency,
    operating_income: Money,
    tiers: Box<[PyramidTierAssessment]>,
}

impl CorporatePyramid {
    /// Validate and evaluate a multi-tier corporate pyramid.
    ///
    /// Delegates to the Charon/Aeneas-verified `scuro_kernel::pyramid` kernel
    /// whenever monetary scales fit in `i128`/`u128`, falling back to exact
    /// arbitrary-precision `ExactRational` arithmetic on extreme scales.
    ///
    /// # Errors
    /// Returns [`InvalidCorporatePyramid`] if empty, exceeding
    /// [`MAX_PYRAMID_TIERS`], invalid ownership fractions, currency mismatch,
    /// or arithmetic overflow.
    pub fn try_new(input: &CorporatePyramidInput) -> Result<Self, InvalidCorporatePyramid> {
        if input.tiers.is_empty() {
            return Err(InvalidCorporatePyramid::Empty);
        }
        if input.tiers.len() > MAX_PYRAMID_TIERS {
            return Err(InvalidCorporatePyramid::TooManyTiers {
                limit: MAX_PYRAMID_TIERS,
            });
        }

        let currency = input.operating_income.currency();
        let mut effective_charges = Vec::with_capacity(input.tiers.len());
        let mut majority_chain = Vec::with_capacity(input.tiers.len());
        let half = Decimal::new(5, 1);

        let mut running_majority = true;
        for (idx, tier) in input.tiers.iter().enumerate() {
            if idx == 0 {
                if tier.ownership_of_subsidiary != Decimal::ONE {
                    return Err(InvalidCorporatePyramid::InvalidOperatingOwnership);
                }
            } else if tier.ownership_of_subsidiary <= Decimal::ZERO
                || tier.ownership_of_subsidiary > Decimal::ONE
            {
                return Err(InvalidCorporatePyramid::InvalidHoldingOwnership { tier_index: idx });
            } else {
                running_majority &= tier.ownership_of_subsidiary > half;
            }
            majority_chain.push(running_majority);

            Money::zero(currency)
                .checked_cmp(tier.own_fixed_charges.money())
                .map_err(MoneyError::from)?;
            Money::zero(currency)
                .checked_cmp(tier.joint_and_several_guarantee_charges.money())
                .map_err(MoneyError::from)?;
            let sum = tier
                .own_fixed_charges
                .money()
                .checked_add(tier.joint_and_several_guarantee_charges.money())?;
            let non_neg =
                NonNegativeMoney::try_from(sum).map_err(|_| MoneyError::Overflow { currency })?;
            effective_charges.push(non_neg);
        }

        let raw_evals = evaluate_pyramid_tiers(
            input.operating_income.amount(),
            &input.tiers,
            &effective_charges,
        );

        let mut assessments = Vec::with_capacity(input.tiers.len());
        for (idx, ((spec, &eff_charge), eval)) in input
            .tiers
            .iter()
            .zip(effective_charges.iter())
            .zip(raw_evals)
            .enumerate()
        {
            let cum_rounded = eval
                .cumulative_equity
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?;
            let upstream_rounded = Money::new(
                eval.upstream_cash
                    .to_rounded_decimal()
                    .ok_or(MoneyError::Overflow { currency })?,
                currency,
            );
            let residual_rounded = Money::new(
                eval.residual
                    .to_rounded_decimal()
                    .ok_or(MoneyError::Overflow { currency })?,
                currency,
            );
            let coverage =
                classify_pyramid_coverage(&eval.overall_earnings, &eval.overall_charges, currency)?;
            assessments.push(PyramidTierAssessment {
                label: spec.label.clone(),
                tier_index: idx,
                ownership_of_subsidiary: spec.ownership_of_subsidiary,
                effective_tier_charges: eff_charge,
                cumulative_economic_equity: eval.cumulative_equity,
                cumulative_economic_equity_rounded: cum_rounded,
                is_majority_controlled_chain: majority_chain[idx],
                upstream_cash_available: eval.upstream_cash,
                upstream_cash_rounded: upstream_rounded,
                residual_for_tier_common: eval.residual,
                residual_for_tier_common_rounded: residual_rounded,
                overall_attributed_earnings: eval.overall_earnings,
                overall_attributed_charges: eval.overall_charges,
                overall_coverage: coverage,
            });
        }

        Ok(Self {
            currency,
            operating_income: input.operating_income,
            tiers: assessments.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn operating_income(&self) -> Money {
        self.operating_income
    }

    #[must_use]
    pub fn tiers(&self) -> &[PyramidTierAssessment] {
        &self.tiers
    }

    #[must_use]
    pub fn operating_tier(&self) -> &PyramidTierAssessment {
        &self.tiers[0]
    }

    #[must_use]
    pub fn top_tier(&self) -> &PyramidTierAssessment {
        &self.tiers[self.tiers.len() - 1]
    }

    /// True when the operating subsidiary covers its own fixed charges
    /// (`residual > 0`) yet at least one holding company tier above it has
    /// negative residual cash flow due to structural subordination and
    /// minority-interest leakage.
    #[must_use]
    pub fn has_holding_tier_subordination_default(&self) -> bool {
        let op_solvent = self.operating_tier().residual_for_tier_common.is_positive();
        op_solvent
            && self
                .tiers
                .iter()
                .skip(1)
                .any(|tier| tier.residual_for_tier_common.is_negative())
    }
}

/// Why a [`CorporatePyramid`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCorporatePyramid {
    #[error("corporate pyramid requires at least the operating company tier")]
    Empty,
    #[error("corporate pyramid exceeds the limit of {limit} tiers")]
    TooManyTiers { limit: usize },
    #[error("operating company tier (index 0) must carry ownership_of_subsidiary equal to 1")]
    InvalidOperatingOwnership,
    #[error("holding tier {tier_index} ownership_of_subsidiary must lie in (0, 1]")]
    InvalidHoldingOwnership { tier_index: usize },
    #[error(transparent)]
    Money(#[from] MoneyError),
}

pub(super) struct EvaluatedTierRationals {
    pub(super) cumulative_equity: ExactRational,
    pub(super) upstream_cash: ExactRational,
    pub(super) residual: ExactRational,
    pub(super) overall_earnings: ExactRational,
    pub(super) overall_charges: ExactRational,
}

fn evaluate_pyramid_tiers(
    operating_income: Decimal,
    specs: &[PyramidTierSpec],
    effective_charges: &[NonNegativeMoney],
) -> Vec<EvaluatedTierRationals> {
    if let Some(kernel_evals) = try_kernel_pyramid(operating_income, specs, effective_charges) {
        return kernel_evals;
    }

    evaluate_pyramid_tiers_bigint(operating_income, specs, effective_charges)
}

pub(super) fn evaluate_pyramid_tiers_bigint(
    operating_income: Decimal,
    specs: &[PyramidTierSpec],
    effective_charges: &[NonNegativeMoney],
) -> Vec<EvaluatedTierRationals> {
    let op_income_rat = ExactRational::from_decimal(operating_income);
    let op_charge_rat = ExactRational::from_decimal(effective_charges[0].amount());
    let op_residual = op_income_rat.sub(&op_charge_rat);

    let mut out = Vec::with_capacity(specs.len());
    out.push(EvaluatedTierRationals {
        cumulative_equity: ExactRational::one(),
        upstream_cash: op_income_rat.clone(),
        residual: op_residual,
        overall_earnings: op_income_rat,
        overall_charges: op_charge_rat,
    });

    for idx in 1..specs.len() {
        let prev = &out[idx - 1];
        let own_rat = ExactRational::from_decimal(specs[idx].ownership_of_subsidiary);
        let charge_rat = ExactRational::from_decimal(effective_charges[idx].amount());

        let cum_eq = prev.cumulative_equity.mul(&own_rat);
        let upstream = if prev.residual.is_positive() {
            prev.residual.mul(&own_rat)
        } else {
            ExactRational::zero()
        };
        let residual = upstream.sub(&charge_rat);
        let overall_earnings = prev.overall_earnings.mul(&own_rat);
        let overall_charges = prev.overall_charges.mul(&own_rat).add(&charge_rat);

        out.push(EvaluatedTierRationals {
            cumulative_equity: cum_eq,
            upstream_cash: upstream,
            residual,
            overall_earnings,
            overall_charges,
        });
    }
    out
}

fn try_kernel_pyramid(
    operating_income: Decimal,
    specs: &[PyramidTierSpec],
    effective_charges: &[NonNegativeMoney],
) -> Option<Vec<EvaluatedTierRationals>> {
    let mut money_scale = operating_income.scale();
    for charge in effective_charges {
        money_scale = money_scale.max(charge.amount().scale());
    }
    let scale_factor = 10_u128.checked_pow(money_scale)?;
    let op_income_scaled = decimal_to_scaled_i128(operating_income, money_scale)?;

    let mut kernel_tiers = Vec::with_capacity(specs.len());
    for (idx, (spec, charge)) in specs.iter().zip(effective_charges.iter()).enumerate() {
        let (own_num, own_den) = if idx == 0 {
            (1_u128, 1_u128)
        } else {
            let (n, d) = non_negative_decimal_to_u128_rational(spec.ownership_of_subsidiary)?;
            let g = scuro_kernel::wide::gcd_u128(n, d);
            (n / g, d / g)
        };
        let fixed_charges = decimal_to_scaled_u128(charge.amount(), money_scale)?;
        kernel_tiers.push(KernelPyramidTierInput {
            ownership_num: own_num,
            ownership_den: own_den,
            fixed_charges,
        });
    }

    let evaluated = evaluate_corporate_pyramid(op_income_scaled, &kernel_tiers).ok()?;
    let scale_big = BigInt::from(scale_factor);
    let mut out = Vec::with_capacity(evaluated.tiers.len());
    for t in evaluated.tiers {
        let cumulative_equity = ExactRational::new_reduced(
            BigInt::from(t.cumulative_equity_num),
            BigInt::from(t.cumulative_equity_den),
        );
        let upstream_cash = ExactRational::new_reduced(
            BigInt::from(t.upstream_income_num),
            BigInt::from(t.upstream_income_den) * &scale_big,
        );
        let residual = ExactRational::new_reduced(
            BigInt::from(t.residual_num),
            BigInt::from(t.residual_den) * &scale_big,
        );
        let overall_earnings = ExactRational::new_reduced(
            BigInt::from(t.overall_earnings_num),
            BigInt::from(t.overall_den) * &scale_big,
        );
        let overall_charges = ExactRational::new_reduced(
            BigInt::from(t.overall_charges_num),
            BigInt::from(t.overall_den) * &scale_big,
        );
        out.push(EvaluatedTierRationals {
            cumulative_equity,
            upstream_cash,
            residual,
            overall_earnings,
            overall_charges,
        });
    }
    Some(out)
}

fn classify_pyramid_coverage(
    attributed_earnings: &ExactRational,
    attributed_charges: &ExactRational,
    currency: Currency,
) -> Result<PyramidCoverageStatus, MoneyError> {
    let earnings_dec = attributed_earnings
        .to_rounded_decimal()
        .ok_or(MoneyError::Overflow { currency })?;
    let earnings_money = Money::new(earnings_dec, currency);

    if attributed_charges.is_zero() {
        return Ok(PyramidCoverageStatus::NoPriorCharges {
            attributed_earnings_rounded: earnings_money,
            is_non_negative_earnings: !attributed_earnings.is_negative(),
        });
    }

    let charges_dec = attributed_charges
        .to_rounded_decimal()
        .ok_or(MoneyError::Overflow { currency })?;
    let charges_non_neg = NonNegativeMoney::new(charges_dec, currency)
        .map_err(|_| MoneyError::Overflow { currency })?;

    if attributed_earnings.is_negative() {
        return Ok(PyramidCoverageStatus::OperatingDeficit {
            attributed_earnings_rounded: earnings_money,
            attributed_charges_rounded: charges_non_neg,
        });
    }

    let earnings_non_neg = NonNegativeMoney::new(earnings_dec, currency)
        .map_err(|_| MoneyError::Overflow { currency })?;
    let approximate_multiple = attributed_earnings
        .div(attributed_charges)
        .and_then(|r| r.to_rounded_decimal());
    let is_fully_covered = attributed_earnings >= attributed_charges;
    Ok(PyramidCoverageStatus::NonNegativeEarnings {
        attributed_earnings_rounded: earnings_non_neg,
        attributed_charges_rounded: charges_non_neg,
        approximate_multiple,
        is_fully_covered,
    })
}

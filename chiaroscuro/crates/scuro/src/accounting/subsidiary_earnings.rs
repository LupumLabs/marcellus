//! Unconsolidated subsidiary true-earning-power reconciliation (Graham and
//! Dodd, *Security Analysis*, Ch. 33, pp. 441-452: Tobacco Products, Erie
//! Railroad, Northern Pacific, and Western Pacific).

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::subsidiary_earnings::{
    KernelSubsidiaryHolding,
    MAX_UNCONSOLIDATED_SUBSIDIARIES as KERNEL_MAX_UNCONSOLIDATED_SUBSIDIARIES, RationalI128,
    evaluate_unconsolidated_subsidiaries,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum unconsolidated subsidiary holdings admitted in one reconciliation.
pub const MAX_UNCONSOLIDATED_SUBSIDIARIES: usize = KERNEL_MAX_UNCONSOLIDATED_SUBSIDIARIES;

/// Maximum UTF-8 byte length admitted for a [`SubsidiaryLabel`].
pub const MAX_SUBSIDIARY_LABEL_LEN: usize = 64;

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

/// Validated non-empty identifier for one unconsolidated subsidiary holding.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct SubsidiaryLabel(String);

impl SubsidiaryLabel {
    /// Construct a bounded, trimmed, non-empty subsidiary label.
    ///
    /// # Errors
    /// Returns [`InvalidSubsidiaryLabel`] when blank or exceeding
    /// [`MAX_SUBSIDIARY_LABEL_LEN`] UTF-8 bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidSubsidiaryLabel> {
        let trimmed = raw.into().trim().to_owned();
        if trimmed.is_empty() {
            return Err(InvalidSubsidiaryLabel::Empty);
        }
        if trimmed.len() > MAX_SUBSIDIARY_LABEL_LEN {
            return Err(InvalidSubsidiaryLabel::TooLong {
                limit: MAX_SUBSIDIARY_LABEL_LEN,
            });
        }
        Ok(Self(trimmed))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for SubsidiaryLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LabelVisitor;

        impl Visitor<'_> for LabelVisitor {
            type Value = SubsidiaryLabel;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "a non-empty string up to {MAX_SUBSIDIARY_LABEL_LEN} UTF-8 bytes"
                )
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                if v.len() > MAX_SUBSIDIARY_LABEL_LEN * 2 {
                    return Err(E::custom("subsidiary label exceeds maximum byte length"));
                }
                SubsidiaryLabel::try_new(v).map_err(E::custom)
            }
        }

        deserializer.deserialize_str(LabelVisitor)
    }
}

/// Why a [`SubsidiaryLabel`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSubsidiaryLabel {
    #[error("subsidiary label must not be empty")]
    Empty,
    #[error("subsidiary label exceeds maximum length of {limit} bytes")]
    TooLong { limit: usize },
}

/// Caller-supplied specification for one unconsolidated subsidiary holding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubsidiaryHoldingSpec {
    pub label: SubsidiaryLabel,
    /// Parent's fractional ownership in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ownership_share: Decimal,
    /// Subsidiary's net earnings or loss for the period.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub subsidiary_earnings: Money,
    /// Cash dividends received by the parent and already included in parent
    /// reported earnings.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub dividends_received_by_parent: NonNegativeMoney,
}

fn deserialize_bounded_holdings<'de, D>(
    deserializer: D,
) -> Result<Vec<SubsidiaryHoldingSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct HoldingsVisitor;

    impl<'de> Visitor<'de> for HoldingsVisitor {
        type Value = Vec<SubsidiaryHoldingSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_UNCONSOLIDATED_SUBSIDIARIES} subsidiary holdings"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut holdings = Vec::new();
            while let Some(holding) = seq.next_element::<SubsidiaryHoldingSpec>()? {
                if holdings.len() >= MAX_UNCONSOLIDATED_SUBSIDIARIES {
                    return Err(A::Error::custom(format!(
                        "unconsolidated subsidiary reconciliation exceeds maximum of {MAX_UNCONSOLIDATED_SUBSIDIARIES} holdings"
                    )));
                }
                holdings.push(holding);
            }
            Ok(holdings)
        }
    }

    deserializer.deserialize_seq(HoldingsVisitor)
}

/// Input bundle for [`UnconsolidatedSubsidiaryReconciliation::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnconsolidatedSubsidiaryInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub parent_reported_earnings: Money,
    #[serde(deserialize_with = "deserialize_bounded_holdings")]
    pub holdings: Vec<SubsidiaryHoldingSpec>,
}

/// Direction of earnings distortion caused by booking only dividends received
/// from unconsolidated subsidiaries instead of proportionate economic earnings.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SubsidiaryEarningsDisposition {
    /// Parent booked dividends exceeding its proportionate share of subsidiary
    /// earnings (surplus-drain overstatement, e.g. Western Pacific 1925, Erie
    /// Railroad 1922).
    OverstatedBySurplusDrain,
    /// Dividends received exactly match the parent's proportionate share.
    Aligned,
    /// Subsidiary retained undistributed earnings above dividends paid to the
    /// parent (hidden earning power).
    UnderstatedByRetainedEarnings,
}

impl SubsidiaryEarningsDisposition {
    fn from_distortion(distortion: &ExactRational) -> Self {
        if distortion.is_negative() {
            Self::OverstatedBySurplusDrain
        } else if distortion.is_zero() {
            Self::Aligned
        } else {
            Self::UnderstatedByRetainedEarnings
        }
    }
}

/// Exact reconciliation outcome for one unconsolidated subsidiary holding.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SubsidiaryAdjustmentAssessment {
    label: SubsidiaryLabel,
    ownership_share: Decimal,
    #[serde(serialize_with = "serialize_exact_rational")]
    proportionate_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    undistributed_distortion: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    abandonable_distortion: ExactRational,
    disposition: SubsidiaryEarningsDisposition,
}

impl SubsidiaryAdjustmentAssessment {
    #[must_use]
    pub fn label(&self) -> &SubsidiaryLabel {
        &self.label
    }

    #[must_use]
    pub const fn ownership_share(&self) -> Decimal {
        self.ownership_share
    }

    #[must_use]
    pub fn proportionate_share_ratio_string(&self) -> String {
        self.proportionate_share.to_ratio_string()
    }

    #[must_use]
    pub fn undistributed_distortion_ratio_string(&self) -> String {
        self.undistributed_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn abandonable_distortion_ratio_string(&self) -> String {
        self.abandonable_distortion.to_ratio_string()
    }

    /// Returns `true` when this subsidiary incurred a loss so the
    /// abandonable-subsidiary bound caps its loss contribution at zero
    /// (Ch. 33, p. 449).
    #[must_use]
    pub fn is_loss_capped(&self) -> bool {
        self.proportionate_share.is_negative()
    }

    #[must_use]
    pub const fn disposition(&self) -> SubsidiaryEarningsDisposition {
        self.disposition
    }
}

/// Validated multi-subsidiary true-earning-power reconciliation (Graham and
/// Dodd, *Security Analysis*, Ch. 33, pp. 441-452).
///
/// Computes exact rational adjustments under both full proportionate
/// consolidation and Graham and Dodd's abandonable-subsidiary loss-cap bound
/// (`full_consolidated_earnings <= abandonable_loss_capped_earnings`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnconsolidatedSubsidiaryReconciliation {
    currency: Currency,
    parent_reported_earnings: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_full_distortion: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_consolidated_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_abandonable_distortion: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    abandonable_loss_capped_earnings: ExactRational,
    overall_disposition: SubsidiaryEarningsDisposition,
    holdings: Box<[SubsidiaryAdjustmentAssessment]>,
}

impl UnconsolidatedSubsidiaryReconciliation {
    /// Reconcile parent reported earnings against non-consolidated subsidiary
    /// holdings.
    ///
    /// # Errors
    /// Returns [`InvalidSubsidiaryReconciliation`] when more than
    /// [`MAX_UNCONSOLIDATED_SUBSIDIARIES`] holdings are supplied, duplicate
    /// subsidiary labels appear, any ownership share lies outside `(0, 1]`, or
    /// currencies mismatch.
    pub fn try_new(
        input: &UnconsolidatedSubsidiaryInput,
    ) -> Result<Self, InvalidSubsidiaryReconciliation> {
        if input.holdings.len() > MAX_UNCONSOLIDATED_SUBSIDIARIES {
            return Err(InvalidSubsidiaryReconciliation::TooManyHoldings {
                limit: MAX_UNCONSOLIDATED_SUBSIDIARIES,
            });
        }

        let mut seen_labels = BTreeSet::new();
        for (idx, h) in input.holdings.iter().enumerate() {
            if !seen_labels.insert(&h.label) {
                return Err(InvalidSubsidiaryReconciliation::DuplicateSubsidiary {
                    label: h.label.clone(),
                });
            }
            if h.ownership_share <= Decimal::ZERO || h.ownership_share > Decimal::ONE {
                return Err(InvalidSubsidiaryReconciliation::InvalidOwnership {
                    holding_index: idx,
                    ownership: h.ownership_share,
                });
            }
            let _ = input
                .parent_reported_earnings
                .checked_cmp(h.subsidiary_earnings)
                .map_err(MoneyError::from)?;
            let _ = input
                .parent_reported_earnings
                .checked_cmp(h.dividends_received_by_parent.money())
                .map_err(MoneyError::from)?;
        }

        // Fast path: delegate directly to the Charon/Aeneas-verified kernel
        // when all monetary values and ownership fractions fit common u128/i128.
        if let Some(rec) = try_reconciliation_via_kernel(input) {
            return Ok(rec);
        }

        Ok(evaluate_reconciliation_bigint(input))
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn parent_reported_earnings(&self) -> Money {
        self.parent_reported_earnings
    }

    #[must_use]
    pub fn total_full_distortion_ratio_string(&self) -> String {
        self.total_full_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn full_consolidated_earnings_ratio_string(&self) -> String {
        self.full_consolidated_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_abandonable_distortion_ratio_string(&self) -> String {
        self.total_abandonable_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn abandonable_loss_capped_earnings_ratio_string(&self) -> String {
        self.abandonable_loss_capped_earnings.to_ratio_string()
    }

    /// Compare exact full-consolidation earnings against the
    /// abandonable-subsidiary loss-cap upper bound (Ch. 33, p. 449).
    ///
    /// Always returns [`Ordering::Less`] or [`Ordering::Equal`].
    #[must_use]
    pub fn cmp_full_vs_abandonable(&self) -> Ordering {
        self.full_consolidated_earnings
            .cmp(&self.abandonable_loss_capped_earnings)
    }

    /// Compare exact full-consolidation earnings against parent reported
    /// earnings.
    #[must_use]
    pub fn cmp_full_vs_reported(&self) -> Ordering {
        let reported = ExactRational::from_decimal(self.parent_reported_earnings.amount());
        self.full_consolidated_earnings.cmp(&reported)
    }

    #[must_use]
    pub const fn overall_disposition(&self) -> SubsidiaryEarningsDisposition {
        self.overall_disposition
    }

    #[must_use]
    pub fn holdings(&self) -> &[SubsidiaryAdjustmentAssessment] {
        &self.holdings
    }
}

/// Why an [`UnconsolidatedSubsidiaryReconciliation`] could not be constructed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSubsidiaryReconciliation {
    #[error("unconsolidated subsidiary reconciliation exceeds limit of {limit} holdings")]
    TooManyHoldings { limit: usize },
    #[error("duplicate subsidiary label `{}`", label.as_str())]
    DuplicateSubsidiary { label: SubsidiaryLabel },
    #[error("holding {holding_index} ownership share {ownership} must lie in (0, 1]")]
    InvalidOwnership {
        holding_index: usize,
        ownership: Decimal,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

fn kernel_rat_to_exact(rat: RationalI128, scale: u32) -> ExactRational {
    let scale_factor = BigInt::from(10_u8).pow(scale);
    let den = BigInt::from(rat.den) * scale_factor;
    ExactRational::new_reduced(BigInt::from(rat.num), den)
}

pub(crate) fn try_reconciliation_via_kernel(
    input: &UnconsolidatedSubsidiaryInput,
) -> Option<UnconsolidatedSubsidiaryReconciliation> {
    let currency = input.parent_reported_earnings.currency();
    let mut scale = input.parent_reported_earnings.amount().scale();
    for h in &input.holdings {
        scale = scale
            .max(h.subsidiary_earnings.amount().scale())
            .max(h.dividends_received_by_parent.amount().scale());
    }

    let parent_scaled = decimal_to_scaled_i128(input.parent_reported_earnings.amount(), scale)?;
    let mut kernel_holdings = Vec::with_capacity(input.holdings.len());
    for h in &input.holdings {
        let (own_num, own_den) = non_negative_decimal_to_u128_rational(h.ownership_share)?;
        let sub_earn = decimal_to_scaled_i128(h.subsidiary_earnings.amount(), scale)?;
        let div_rec = decimal_to_scaled_u128(h.dividends_received_by_parent.amount(), scale)?;
        kernel_holdings.push(KernelSubsidiaryHolding {
            ownership_num: own_num,
            ownership_den: own_den,
            subsidiary_earnings: sub_earn,
            dividends_received_by_parent: div_rec,
        });
    }

    let kernel_rec = evaluate_unconsolidated_subsidiaries(parent_scaled, &kernel_holdings).ok()?;

    let mut holdings = Vec::with_capacity(input.holdings.len());
    for (spec, adj) in input.holdings.iter().zip(kernel_rec.holdings.iter()) {
        let proportionate_share = kernel_rat_to_exact(adj.proportionate_share, scale);
        let undistributed_distortion = kernel_rat_to_exact(adj.undistributed_distortion, scale);
        let abandonable_distortion = kernel_rat_to_exact(adj.abandonable_distortion, scale);
        let disposition = SubsidiaryEarningsDisposition::from_distortion(&undistributed_distortion);
        holdings.push(SubsidiaryAdjustmentAssessment {
            label: spec.label.clone(),
            ownership_share: spec.ownership_share,
            proportionate_share,
            undistributed_distortion,
            abandonable_distortion,
            disposition,
        });
    }

    let total_full_distortion = kernel_rat_to_exact(kernel_rec.total_full_distortion, scale);
    let full_consolidated_earnings =
        kernel_rat_to_exact(kernel_rec.full_consolidated_earnings, scale);
    let total_abandonable_distortion =
        kernel_rat_to_exact(kernel_rec.total_abandonable_distortion, scale);
    let abandonable_loss_capped_earnings =
        kernel_rat_to_exact(kernel_rec.abandonable_loss_capped_earnings, scale);
    let overall_disposition =
        SubsidiaryEarningsDisposition::from_distortion(&total_full_distortion);

    Some(UnconsolidatedSubsidiaryReconciliation {
        currency,
        parent_reported_earnings: input.parent_reported_earnings,
        total_full_distortion,
        full_consolidated_earnings,
        total_abandonable_distortion,
        abandonable_loss_capped_earnings,
        overall_disposition,
        holdings: holdings.into_boxed_slice(),
    })
}

pub(crate) fn evaluate_reconciliation_bigint(
    input: &UnconsolidatedSubsidiaryInput,
) -> UnconsolidatedSubsidiaryReconciliation {
    let currency = input.parent_reported_earnings.currency();
    let mut total_full = ExactRational::zero();
    let mut total_aband = ExactRational::zero();
    let mut holdings = Vec::with_capacity(input.holdings.len());

    for spec in &input.holdings {
        let own = ExactRational::from_decimal(spec.ownership_share);
        let earn = ExactRational::from_decimal(spec.subsidiary_earnings.amount());
        let div = ExactRational::from_decimal(spec.dividends_received_by_parent.amount());

        let proportionate_share = own.mul(&earn);
        let undistributed_distortion = proportionate_share.sub(&div);
        let capped_share = if proportionate_share.is_negative() {
            ExactRational::zero()
        } else {
            proportionate_share.clone()
        };
        let abandonable_distortion = capped_share.sub(&div);
        let disposition = SubsidiaryEarningsDisposition::from_distortion(&undistributed_distortion);

        total_full = total_full.add(&undistributed_distortion);
        total_aband = total_aband.add(&abandonable_distortion);

        holdings.push(SubsidiaryAdjustmentAssessment {
            label: spec.label.clone(),
            ownership_share: spec.ownership_share,
            proportionate_share,
            undistributed_distortion,
            abandonable_distortion,
            disposition,
        });
    }

    let parent_rat = ExactRational::from_decimal(input.parent_reported_earnings.amount());
    let full_consolidated_earnings = parent_rat.add(&total_full);
    let abandonable_loss_capped_earnings = parent_rat.add(&total_aband);
    let overall_disposition = SubsidiaryEarningsDisposition::from_distortion(&total_full);

    UnconsolidatedSubsidiaryReconciliation {
        currency,
        parent_reported_earnings: input.parent_reported_earnings,
        total_full_distortion: total_full,
        full_consolidated_earnings,
        total_abandonable_distortion: total_aband,
        abandonable_loss_capped_earnings,
        overall_disposition,
        holdings: holdings.into_boxed_slice(),
    }
}

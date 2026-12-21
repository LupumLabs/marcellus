//! Segmented earning-power durability, contractual profit-sharing royalty drag,
//! contractual profit ceiling, and finite-life run-off audit (Graham and Dodd,
//! *Security Analysis*, Ch. 38, pp. 487-495: Calumet & Hecla Consolidated
//! Copper, Freeport Sulphur, and Interborough Rapid Transit).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::segment_durability::{
    KernelOperatingSegment, KernelSegmentDurabilityInput, KernelSegmentDurabilityKind,
    MAX_DURABILITY_SEGMENTS as KERNEL_MAX_DURABILITY_SEGMENTS, SegmentDurabilityKernelError,
    evaluate_segment_durability,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity};

/// Maximum operating segments admitted in one Ch. 38 durability audit.
pub const MAX_DURABILITY_SEGMENTS: usize = KERNEL_MAX_DURABILITY_SEGMENTS;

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

fn deserialize_opt_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<Option<NonNegativeMoney>, D::Error>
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
    let raw = Option::<RawMoney>::deserialize(deserializer)?;
    match raw {
        None => Ok(None),
        Some(r) => {
            let m = Money::new(r.amount, r.currency);
            NonNegativeMoney::try_from(m)
                .map(Some)
                .map_err(D::Error::custom)
        }
    }
}

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let value = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(value).map_err(D::Error::custom)
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

#[allow(clippy::ref_option)] // Required by serde `serialize_with` on `Option<T>` fields.
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(v) => serializer.serialize_some(&v.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_per_share_i128_to_exact(
    value: RationalI128,
    money_scale: u32,
    share_scale: u32,
) -> ExactRational {
    if money_scale >= share_scale {
        ExactRational::new_reduced(
            BigInt::from(value.num),
            BigInt::from(value.den) * pow10_bigint(money_scale - share_scale),
        )
    } else {
        ExactRational::new_reduced(
            BigInt::from(value.num) * pow10_bigint(share_scale - money_scale),
            BigInt::from(value.den),
        )
    }
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    Money::new(canonical_decimal(amount), currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidSegmentDurabilityAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidSegmentDurabilityAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidSegmentDurabilityAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// Durability classification of an operating profit source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum SegmentDurabilityKind {
    /// Ongoing permanent operation.
    Permanent,
    /// Exhausting source with a remaining integer number of operating periods.
    FiniteLife { remaining_periods: u64 },
    /// One-time or nonrecurring profit source.
    Nonrecurring,
}

/// One operating segment or profit source in a Ch. 38 durability audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperatingSegmentSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub current_operating_profit: Money,
    pub durability: SegmentDurabilityKind,
    /// Contractual lessor profit-sharing royalty fraction in `[0, 1]` on
    /// positive permanent earnings (e.g., `0.40` for Grande Ecaille).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub royalty_share: Decimal,
    /// Optional contractual maximum recurring profit ceiling for a `Permanent`
    /// segment (e.g., Interborough's City contract cap).
    #[serde(default, deserialize_with = "deserialize_opt_exact_non_negative_money")]
    pub contractual_profit_cap: Option<NonNegativeMoney>,
}

fn deserialize_bounded_segments<'de, D>(
    deserializer: D,
) -> Result<Vec<OperatingSegmentSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct SegmentsVisitor;

    impl<'de> Visitor<'de> for SegmentsVisitor {
        type Value = Vec<OperatingSegmentSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_DURABILITY_SEGMENTS} operating segments"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<OperatingSegmentSpec>()? {
                if items.len() >= MAX_DURABILITY_SEGMENTS {
                    return Err(A::Error::custom(format!(
                        "segment-durability audit exceeds maximum of {MAX_DURABILITY_SEGMENTS} segments"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(SegmentsVisitor)
}

/// Input bundle for [`SegmentDurabilityAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SegmentDurabilityInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_bounded_segments")]
    pub segments: Vec<OperatingSegmentSpec>,
}

/// Exact Ch. 38 segmented earning-power durability audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SegmentDurabilityAudit {
    currency: Currency,
    segment_count: usize,
    permanent_segment_count: usize,
    expiring_or_nonrecurring_count: usize,
    total_reported_profit: Money,
    permanent_pre_royalty_profit: Money,
    expiring_and_capped_profit: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    permanent_post_royalty_profit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_royalty_drag: ExactRational,
    total_finite_runoff_profit: NonNegativeMoney,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    permanent_profit_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_senior_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    permanent_senior_coverage: Option<ExactRational>,
    reported_common_balance: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    permanent_common_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_common_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    permanent_common_eps: ExactRational,
    permanent_deficit_masked_by_expiring: bool,
}

/// Validation or arithmetic failure when constructing [`SegmentDurabilityAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSegmentDurabilityAudit {
    #[error("segment-durability audit requires at least one segment")]
    EmptySegments,
    #[error("segment-durability audit has {count} segments, exceeding maximum {max}")]
    TooManySegments { count: usize, max: usize },
    #[error("common shares must be strictly positive")]
    ZeroCommonShares,
    #[error("segment {segment_index} royalty share must lie in [0, 1]")]
    InvalidRoyaltyShare { segment_index: usize },
    #[error("monetary error in segment-durability audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(
    input: &SegmentDurabilityInput,
) -> Result<Currency, InvalidSegmentDurabilityAudit> {
    if input.segments.is_empty() {
        return Err(InvalidSegmentDurabilityAudit::EmptySegments);
    }
    if input.segments.len() > MAX_DURABILITY_SEGMENTS {
        return Err(InvalidSegmentDurabilityAudit::TooManySegments {
            count: input.segments.len(),
            max: MAX_DURABILITY_SEGMENTS,
        });
    }
    if input.common_shares.amount().is_zero() {
        return Err(InvalidSegmentDurabilityAudit::ZeroCommonShares);
    }
    let currency = input.senior_fixed_charges.currency();
    for (idx, seg) in input.segments.iter().enumerate() {
        check_currency(currency, seg.current_operating_profit.currency())?;
        if let Some(cap) = seg.contractual_profit_cap {
            check_currency(currency, cap.currency())?;
        }
        if seg.royalty_share < Decimal::ZERO || seg.royalty_share > Decimal::ONE {
            return Err(InvalidSegmentDurabilityAudit::InvalidRoyaltyShare { segment_index: idx });
        }
    }
    Ok(currency)
}

struct ScaledDurabilityInputs {
    money_scale: u32,
    share_scale: u32,
    kernel_input: KernelSegmentDurabilityInput,
    kernel_segments: Vec<KernelOperatingSegment>,
}

fn build_kernel_input(input: &SegmentDurabilityInput) -> Option<ScaledDurabilityInputs> {
    let mut money_scale = canonical_decimal(input.senior_fixed_charges.amount()).scale();
    for s in &input.segments {
        money_scale =
            money_scale.max(canonical_decimal(s.current_operating_profit.amount()).scale());
        if let Some(c) = s.contractual_profit_cap {
            money_scale = money_scale.max(canonical_decimal(c.amount()).scale());
        }
    }
    let share_scale = canonical_decimal(input.common_shares.amount()).scale();
    let senior_fixed_charges = decimal_to_scaled_u128(
        canonical_decimal(input.senior_fixed_charges.amount()),
        money_scale,
    )?;
    let common_shares =
        decimal_to_scaled_u128(canonical_decimal(input.common_shares.amount()), share_scale)?;

    let mut kernel_segments = Vec::with_capacity(input.segments.len());
    for s in &input.segments {
        let durability = match s.durability {
            SegmentDurabilityKind::Permanent => KernelSegmentDurabilityKind::Permanent,
            SegmentDurabilityKind::FiniteLife { remaining_periods } => {
                KernelSegmentDurabilityKind::FiniteLife(u128::from(remaining_periods))
            }
            SegmentDurabilityKind::Nonrecurring => KernelSegmentDurabilityKind::Nonrecurring,
        };
        let r_norm = canonical_decimal(s.royalty_share);
        let r_scale = r_norm.scale();
        let royalty_share_num = decimal_to_scaled_u128(r_norm, r_scale)?;
        let royalty_share_den = 10u128.checked_pow(r_scale)?;
        let contractual_profit_cap = match s.contractual_profit_cap {
            None => None,
            Some(c) => Some(decimal_to_scaled_u128(
                canonical_decimal(c.amount()),
                money_scale,
            )?),
        };
        kernel_segments.push(KernelOperatingSegment {
            current_operating_profit: decimal_to_scaled_i128(
                canonical_decimal(s.current_operating_profit.amount()),
                money_scale,
            )?,
            durability,
            royalty_share_num,
            royalty_share_den,
            contractual_profit_cap,
        });
    }

    Some(ScaledDurabilityInputs {
        money_scale,
        share_scale,
        kernel_input: KernelSegmentDurabilityInput {
            senior_fixed_charges,
            common_shares,
        },
        kernel_segments,
    })
}

fn try_audit_via_kernel(
    input: &SegmentDurabilityInput,
    currency: Currency,
) -> Result<Option<SegmentDurabilityAudit>, InvalidSegmentDurabilityAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_segment_durability(scaled.kernel_input, &scaled.kernel_segments) {
        Ok(out) => out,
        Err(SegmentDurabilityKernelError::Overflow) => return Ok(None),
        Err(
            SegmentDurabilityKernelError::EmptySegments
            | SegmentDurabilityKernelError::TooManySegments
            | SegmentDurabilityKernelError::ZeroCommonShares
            | SegmentDurabilityKernelError::InvalidRoyaltyShare(_),
        ) => unreachable!("validated before invoking kernel"),
    };

    let Some(tot_rep_dec) =
        scaled_i128_to_normalized_decimal(k_out.total_reported_profit, scaled.money_scale)
    else {
        return Ok(None);
    };
    let Some(perm_pre_dec) =
        scaled_i128_to_normalized_decimal(k_out.permanent_pre_royalty_profit, scaled.money_scale)
    else {
        return Ok(None);
    };
    let Some(exp_dec) =
        scaled_i128_to_normalized_decimal(k_out.expiring_and_capped_profit, scaled.money_scale)
    else {
        return Ok(None);
    };
    let Some(runoff_dec) =
        scaled_u128_to_normalized_decimal(k_out.total_finite_runoff_profit, scaled.money_scale)
    else {
        return Ok(None);
    };
    let Some(rep_bal_dec) =
        scaled_i128_to_normalized_decimal(k_out.reported_common_balance, scaled.money_scale)
    else {
        return Ok(None);
    };

    Ok(Some(SegmentDurabilityAudit {
        currency,
        segment_count: k_out.segment_count,
        permanent_segment_count: k_out.permanent_segment_count,
        expiring_or_nonrecurring_count: k_out.expiring_or_nonrecurring_count,
        total_reported_profit: canonical_money(tot_rep_dec, currency),
        permanent_pre_royalty_profit: canonical_money(perm_pre_dec, currency),
        expiring_and_capped_profit: canonical_money(exp_dec, currency),
        permanent_post_royalty_profit: kernel_scaled_i128_ratio_to_exact(
            k_out.permanent_post_royalty_profit,
            scaled.money_scale,
        ),
        total_royalty_drag: kernel_scaled_u128_ratio_to_exact(
            k_out.total_royalty_drag,
            scaled.money_scale,
        ),
        total_finite_runoff_profit: canonical_non_negative_money(runoff_dec, currency)?,
        permanent_profit_share: k_out.permanent_profit_share.map(kernel_i128_ratio_to_exact),
        reported_senior_coverage: k_out
            .reported_senior_coverage
            .map(kernel_i128_ratio_to_exact),
        permanent_senior_coverage: k_out
            .permanent_senior_coverage
            .map(kernel_i128_ratio_to_exact),
        reported_common_balance: canonical_money(rep_bal_dec, currency),
        permanent_common_balance: kernel_scaled_i128_ratio_to_exact(
            k_out.permanent_common_balance,
            scaled.money_scale,
        ),
        reported_common_eps: kernel_per_share_i128_to_exact(
            k_out.reported_common_eps,
            scaled.money_scale,
            scaled.share_scale,
        ),
        permanent_common_eps: kernel_per_share_i128_to_exact(
            k_out.permanent_common_eps,
            scaled.money_scale,
            scaled.share_scale,
        ),
        permanent_deficit_masked_by_expiring: k_out.permanent_deficit_masked_by_expiring,
    }))
}

struct DurabilityBigIntAcc {
    perm_count: usize,
    exp_count: usize,
    total_rep: ExactRational,
    perm_pre: ExactRational,
    perm_post: ExactRational,
    drag: ExactRational,
    finite_runoff: ExactRational,
}

fn accumulate_segments_bigint(segments: &[OperatingSegmentSpec]) -> DurabilityBigIntAcc {
    let mut acc = DurabilityBigIntAcc {
        perm_count: 0,
        exp_count: 0,
        total_rep: ExactRational::zero(),
        perm_pre: ExactRational::zero(),
        perm_post: ExactRational::zero(),
        drag: ExactRational::zero(),
        finite_runoff: ExactRational::zero(),
    };
    let one_q = ExactRational::one();

    for s in segments {
        let prof_q =
            ExactRational::from_decimal(canonical_decimal(s.current_operating_profit.amount()));
        acc.total_rep = acc.total_rep.add(&prof_q);
        match s.durability {
            SegmentDurabilityKind::Permanent => {
                acc.perm_count += 1;
                let pre_q = match s.contractual_profit_cap {
                    None => prof_q,
                    Some(c) => {
                        let cap_q = ExactRational::from_decimal(canonical_decimal(c.amount()));
                        if prof_q > cap_q { cap_q } else { prof_q }
                    }
                };
                acc.perm_pre = acc.perm_pre.add(&pre_q);
                if pre_q.is_positive() {
                    let r_q = ExactRational::from_decimal(canonical_decimal(s.royalty_share));
                    let keep_q = one_q.sub(&r_q);
                    acc.perm_post = acc.perm_post.add(&pre_q.mul(&keep_q));
                    acc.drag = acc.drag.add(&pre_q.mul(&r_q));
                } else {
                    acc.perm_post = acc.perm_post.add(&pre_q);
                }
            }
            SegmentDurabilityKind::FiniteLife { remaining_periods } => {
                acc.exp_count += 1;
                if prof_q.is_positive() {
                    let periods_q = ExactRational::new_reduced(
                        BigInt::from(remaining_periods),
                        BigInt::from(1u8),
                    );
                    acc.finite_runoff = acc.finite_runoff.add(&prof_q.mul(&periods_q));
                }
            }
            SegmentDurabilityKind::Nonrecurring => {
                acc.exp_count += 1;
            }
        }
    }
    acc
}

fn evaluate_audit_bigint(
    input: &SegmentDurabilityInput,
    currency: Currency,
) -> Result<SegmentDurabilityAudit, InvalidSegmentDurabilityAudit> {
    let acc = accumulate_segments_bigint(&input.segments);
    let exp_q = acc.total_rep.sub(&acc.perm_pre);
    let senior_q =
        ExactRational::from_decimal(canonical_decimal(input.senior_fixed_charges.amount()));
    let common_sh_q = ExactRational::from_decimal(canonical_decimal(input.common_shares.amount()));

    let tot_rep_dec = acc.total_rep.to_exact_decimal(currency)?;
    let perm_pre_dec = acc.perm_pre.to_exact_decimal(currency)?;
    let exp_dec = exp_q.to_exact_decimal(currency)?;
    let runoff_dec = acc.finite_runoff.to_exact_decimal(currency)?;

    let rep_bal_q = acc.total_rep.sub(&senior_q);
    let rep_bal_dec = rep_bal_q.to_exact_decimal(currency)?;
    let perm_bal_q = acc.perm_post.sub(&senior_q);

    let perm_share = if acc.total_rep.is_positive() {
        acc.perm_post.div(&acc.total_rep)
    } else {
        None
    };
    let (rep_cov, perm_cov) = if senior_q.is_positive() {
        (acc.total_rep.div(&senior_q), acc.perm_post.div(&senior_q))
    } else {
        (None, None)
    };
    let rep_eps_q = rep_bal_q
        .div(&common_sh_q)
        .ok_or(InvalidSegmentDurabilityAudit::ZeroCommonShares)?;
    let perm_eps_q = perm_bal_q
        .div(&common_sh_q)
        .ok_or(InvalidSegmentDurabilityAudit::ZeroCommonShares)?;
    let masked = !rep_bal_q.is_negative() && perm_bal_q.is_negative();

    Ok(SegmentDurabilityAudit {
        currency,
        segment_count: input.segments.len(),
        permanent_segment_count: acc.perm_count,
        expiring_or_nonrecurring_count: acc.exp_count,
        total_reported_profit: canonical_money(tot_rep_dec, currency),
        permanent_pre_royalty_profit: canonical_money(perm_pre_dec, currency),
        expiring_and_capped_profit: canonical_money(exp_dec, currency),
        permanent_post_royalty_profit: acc.perm_post,
        total_royalty_drag: acc.drag,
        total_finite_runoff_profit: canonical_non_negative_money(runoff_dec, currency)?,
        permanent_profit_share: perm_share,
        reported_senior_coverage: rep_cov,
        permanent_senior_coverage: perm_cov,
        reported_common_balance: canonical_money(rep_bal_dec, currency),
        permanent_common_balance: perm_bal_q,
        reported_common_eps: rep_eps_q,
        permanent_common_eps: perm_eps_q,
        permanent_deficit_masked_by_expiring: masked,
    })
}

impl SegmentDurabilityAudit {
    /// Construct a validated Ch. 38 segmented earning-power durability audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::segment_durability` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidSegmentDurabilityAudit`] on empty or over-limit
    /// segments, zero common shares, royalty shares outside `[0, 1]`, currency
    /// mismatch, or `MoneyError::Inexact` / `MoneyError::Overflow` in a
    /// returned monetary summary field.
    pub fn try_new(input: &SegmentDurabilityInput) -> Result<Self, InvalidSegmentDurabilityAudit> {
        let currency = validate_input(input)?;
        if let Some(audit) = try_audit_via_kernel(input, currency)? {
            return Ok(audit);
        }
        evaluate_audit_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn segment_count(&self) -> usize {
        self.segment_count
    }

    #[must_use]
    pub const fn permanent_segment_count(&self) -> usize {
        self.permanent_segment_count
    }

    #[must_use]
    pub const fn expiring_or_nonrecurring_count(&self) -> usize {
        self.expiring_or_nonrecurring_count
    }

    #[must_use]
    pub const fn total_reported_profit(&self) -> Money {
        self.total_reported_profit
    }

    #[must_use]
    pub const fn permanent_pre_royalty_profit(&self) -> Money {
        self.permanent_pre_royalty_profit
    }

    #[must_use]
    pub const fn expiring_and_capped_profit(&self) -> Money {
        self.expiring_and_capped_profit
    }

    #[must_use]
    pub fn permanent_post_royalty_profit_ratio_string(&self) -> String {
        self.permanent_post_royalty_profit.to_ratio_string()
    }

    #[must_use]
    pub fn total_royalty_drag_ratio_string(&self) -> String {
        self.total_royalty_drag.to_ratio_string()
    }

    #[must_use]
    pub const fn total_finite_runoff_profit(&self) -> NonNegativeMoney {
        self.total_finite_runoff_profit
    }

    #[must_use]
    pub fn permanent_profit_share_ratio_string(&self) -> Option<String> {
        self.permanent_profit_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn reported_senior_coverage_ratio_string(&self) -> Option<String> {
        self.reported_senior_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn permanent_senior_coverage_ratio_string(&self) -> Option<String> {
        self.permanent_senior_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn reported_common_balance(&self) -> Money {
        self.reported_common_balance
    }

    #[must_use]
    pub fn permanent_common_balance_ratio_string(&self) -> String {
        self.permanent_common_balance.to_ratio_string()
    }

    #[must_use]
    pub fn reported_common_eps_ratio_string(&self) -> String {
        self.reported_common_eps.to_ratio_string()
    }

    #[must_use]
    pub fn permanent_common_eps_ratio_string(&self) -> String {
        self.permanent_common_eps.to_ratio_string()
    }

    #[must_use]
    pub const fn permanent_deficit_masked_by_expiring(&self) -> bool {
        self.permanent_deficit_masked_by_expiring
    }
}

#[cfg(test)]
pub(super) fn try_segment_durability_via_kernel_for_test(
    input: &SegmentDurabilityInput,
) -> Result<Option<SegmentDurabilityAudit>, InvalidSegmentDurabilityAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(super) fn evaluate_segment_durability_fallback_for_test(
    input: &SegmentDurabilityInput,
) -> Result<SegmentDurabilityAudit, InvalidSegmentDurabilityAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}

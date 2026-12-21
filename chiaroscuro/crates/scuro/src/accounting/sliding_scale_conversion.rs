//! Ch. 24 (pp. 316-318): Sliding-scale block conversion schedules, competitive
//! forestalling dilution, and harmonic-mean conversion price bounds (Anaconda
//! Copper Mining Debenture 7s, Hiram Walker-Goderham & Worts 4.25s, Porto
//! Rican-American Tobacco 6s, Engineers Public Service $5 Convertible
//! Preferred).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero as _;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::sliding_scale_conversion::{
    KernelConversionBlock, KernelSlidingScaleInput,
    MAX_CONVERSION_BLOCKS as KERNEL_MAX_CONVERSION_BLOCKS, SlidingScaleKernelError,
    evaluate_sliding_scale_conversion,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

/// Maximum number of sequential sliding-scale conversion blocks admitted.
pub const MAX_CONVERSION_BLOCKS: usize = KERNEL_MAX_CONVERSION_BLOCKS;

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

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(raw).map_err(D::Error::custom)
}

fn deserialize_bounded_blocks<'de, D>(deserializer: D) -> Result<Vec<ConversionBlockSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedBlocksVisitor;

    impl<'de> Visitor<'de> for BoundedBlocksVisitor {
        type Value = Vec<ConversionBlockSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_CONVERSION_BLOCKS} conversion blocks"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq.size_hint().unwrap_or(0).min(MAX_CONVERSION_BLOCKS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<ConversionBlockSpec>()? {
                if items.len() == MAX_CONVERSION_BLOCKS {
                    return Err(A::Error::custom(format!(
                        "sliding-scale conversion accepts at most {MAX_CONVERSION_BLOCKS} blocks"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedBlocksVisitor)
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

#[allow(clippy::ref_option)]
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(r) => serializer.serialize_some(&r.to_ratio_string()),
        None => serializer.serialize_none(),
    }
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

fn kernel_scaled_u128_to_exact(value: u128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(scale))
}

fn kernel_scaled_ratio_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_price_ratio_to_exact(value: RationalU128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_dimensionless_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// One sequential contractual conversion block in a sliding-scale indenture.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConversionBlockSpec {
    /// Contractual principal amount assigned to this block (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub block_principal: NonNegativeMoney,
    /// Contractual common shares issuable if this entire block converts (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub block_shares: ShareQuantity,
}

/// Inputs for a Ch. 24 sliding-scale block conversion schedule audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SlidingScaleConversionInput {
    /// Common shares outstanding prior to any conversion of this issue (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub opening_common_shares: ShareQuantity,
    /// Principal of this issue already presented for conversion (`<= total_issue_principal`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub already_converted_principal: NonNegativeMoney,
    /// Ordered sequential contractual conversion blocks (`1..=MAX_CONVERSION_BLOCKS`).
    #[serde(deserialize_with = "deserialize_bounded_blocks")]
    pub blocks: Vec<ConversionBlockSpec>,
}

/// Rejection reasons for [`SlidingScaleConversionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidSlidingScaleConversionAudit {
    ZeroOpeningShares,
    EmptyBlocks,
    TooManyBlocks {
        max: usize,
        actual: usize,
    },
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    ZeroBlockPrincipal(usize),
    ZeroBlockShares(usize),
    NonMonotoneConversionPrice(usize),
    ConvertedExceedsTotalPrincipal,
}

impl fmt::Display for InvalidSlidingScaleConversionAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroOpeningShares => write!(f, "opening common shares must be strictly positive"),
            Self::EmptyBlocks => write!(f, "at least one conversion block is required"),
            Self::TooManyBlocks { max, actual } => {
                write!(f, "too many conversion blocks: max {max}, got {actual}")
            }
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroBlockPrincipal(idx) => {
                write!(
                    f,
                    "conversion block {idx} principal must be strictly positive"
                )
            }
            Self::ZeroBlockShares(idx) => {
                write!(f, "conversion block {idx} shares must be strictly positive")
            }
            Self::NonMonotoneConversionPrice(idx) => write!(
                f,
                "conversion block {idx} implied conversion price is strictly lower than block {}",
                idx.saturating_sub(1)
            ),
            Self::ConvertedExceedsTotalPrincipal => {
                write!(
                    f,
                    "already converted principal exceeds total issue principal"
                )
            }
        }
    }
}

impl std::error::Error for InvalidSlidingScaleConversionAudit {}

/// Validated Ch. 24 sliding-scale block conversion schedule audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SlidingScaleConversionAudit {
    currency: Currency,
    block_count: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_issue_principal: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    remaining_principal: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_max_conversion_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_full_conversion_common_shares: ExactRational,
    active_block_index: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    remaining_in_active_block: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    initial_conversion_price: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    active_conversion_price: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    final_conversion_price: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    blended_conversion_price: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    remaining_blended_conversion_price: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    already_converted_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    remaining_conversion_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    naive_initial_conversion_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overhang_shares_saved_by_sliding_scale: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    active_to_initial_conversion_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    final_to_initial_conversion_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_dilution_ownership_share: ExactRational,
    fully_converted: bool,
    sliding_scale_step_up_present: bool,
    competitive_forestalling_active: bool,
}

impl SlidingScaleConversionAudit {
    /// Validate inputs and evaluate the Ch. 24 sliding-scale conversion audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::sliding_scale_conversion`
    /// and falls back to exact `BigInt` arithmetic whenever fixed-width scaling
    /// overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidSlidingScaleConversionAudit`] on invalid share counts,
    /// block counts, currency mismatch, non-positive block terms, decreasing
    /// implied conversion prices, or converted principal exceeding issue total.
    pub fn try_new(
        input: &SlidingScaleConversionInput,
    ) -> Result<Self, InvalidSlidingScaleConversionAudit> {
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
    pub const fn block_count(&self) -> usize {
        self.block_count
    }

    #[must_use]
    pub fn total_issue_principal_ratio_string(&self) -> String {
        self.total_issue_principal.to_ratio_string()
    }

    #[must_use]
    pub fn remaining_principal_ratio_string(&self) -> String {
        self.remaining_principal.to_ratio_string()
    }

    #[must_use]
    pub fn total_max_conversion_shares_ratio_string(&self) -> String {
        self.total_max_conversion_shares.to_ratio_string()
    }

    #[must_use]
    pub fn post_full_conversion_common_shares_ratio_string(&self) -> String {
        self.post_full_conversion_common_shares.to_ratio_string()
    }

    #[must_use]
    pub const fn active_block_index(&self) -> usize {
        self.active_block_index
    }

    #[must_use]
    pub fn remaining_in_active_block_ratio_string(&self) -> String {
        self.remaining_in_active_block.to_ratio_string()
    }

    #[must_use]
    pub fn initial_conversion_price_ratio_string(&self) -> String {
        self.initial_conversion_price.to_ratio_string()
    }

    #[must_use]
    pub fn active_conversion_price_ratio_string(&self) -> String {
        self.active_conversion_price.to_ratio_string()
    }

    #[must_use]
    pub fn final_conversion_price_ratio_string(&self) -> String {
        self.final_conversion_price.to_ratio_string()
    }

    #[must_use]
    pub fn blended_conversion_price_ratio_string(&self) -> String {
        self.blended_conversion_price.to_ratio_string()
    }

    #[must_use]
    pub fn remaining_blended_conversion_price_ratio_string(&self) -> Option<String> {
        self.remaining_blended_conversion_price
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn already_converted_shares_ratio_string(&self) -> String {
        self.already_converted_shares.to_ratio_string()
    }

    #[must_use]
    pub fn remaining_conversion_shares_ratio_string(&self) -> String {
        self.remaining_conversion_shares.to_ratio_string()
    }

    #[must_use]
    pub fn naive_initial_conversion_shares_ratio_string(&self) -> String {
        self.naive_initial_conversion_shares.to_ratio_string()
    }

    #[must_use]
    pub fn overhang_shares_saved_by_sliding_scale_ratio_string(&self) -> String {
        self.overhang_shares_saved_by_sliding_scale
            .to_ratio_string()
    }

    #[must_use]
    pub fn active_to_initial_conversion_ratio_string(&self) -> String {
        self.active_to_initial_conversion_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn final_to_initial_conversion_ratio_string(&self) -> String {
        self.final_to_initial_conversion_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn max_dilution_ownership_share_ratio_string(&self) -> String {
        self.max_dilution_ownership_share.to_ratio_string()
    }

    #[must_use]
    pub const fn fully_converted(&self) -> bool {
        self.fully_converted
    }

    #[must_use]
    pub const fn sliding_scale_step_up_present(&self) -> bool {
        self.sliding_scale_step_up_present
    }

    #[must_use]
    pub const fn competitive_forestalling_active(&self) -> bool {
        self.competitive_forestalling_active
    }
}

fn scales(input: &SlidingScaleConversionInput) -> (u32, u32) {
    let m_scale = std::iter::once(input.already_converted_principal.amount())
        .chain(input.blocks.iter().map(|b| b.block_principal.amount()))
        .map(|d| d.normalize().scale())
        .max()
        .unwrap_or(0);
    let s_scale = std::iter::once(input.opening_common_shares.amount())
        .chain(input.blocks.iter().map(|b| b.block_shares.amount()))
        .map(|d| d.normalize().scale())
        .max()
        .unwrap_or(0);
    (m_scale, s_scale)
}

fn validate_input(
    input: &SlidingScaleConversionInput,
) -> Result<Currency, InvalidSlidingScaleConversionAudit> {
    if input.opening_common_shares.amount().is_zero() {
        return Err(InvalidSlidingScaleConversionAudit::ZeroOpeningShares);
    }
    if input.blocks.is_empty() {
        return Err(InvalidSlidingScaleConversionAudit::EmptyBlocks);
    }
    if input.blocks.len() > MAX_CONVERSION_BLOCKS {
        return Err(InvalidSlidingScaleConversionAudit::TooManyBlocks {
            max: MAX_CONVERSION_BLOCKS,
            actual: input.blocks.len(),
        });
    }

    let currency = input.already_converted_principal.currency();
    for b in &input.blocks {
        let actual = b.block_principal.currency();
        if actual != currency {
            return Err(InvalidSlidingScaleConversionAudit::CurrencyMismatch {
                expected: currency,
                actual,
            });
        }
    }

    let (m_scale, s_scale) = scales(input);
    let mut prev_ps: Option<(BigInt, BigInt)> = None;
    let mut total_principal = BigInt::zero();
    for (idx, b) in input.blocks.iter().enumerate() {
        if b.block_principal.amount().is_zero() {
            return Err(InvalidSlidingScaleConversionAudit::ZeroBlockPrincipal(idx));
        }
        if b.block_shares.amount().is_zero() {
            return Err(InvalidSlidingScaleConversionAudit::ZeroBlockShares(idx));
        }
        let p = decimal_to_bigint_scaled(b.block_principal.amount(), m_scale);
        let s = decimal_to_bigint_scaled(b.block_shares.amount(), s_scale);
        if let Some((prev_p, prev_s)) = &prev_ps
            && &p * prev_s < &s * prev_p
        {
            return Err(InvalidSlidingScaleConversionAudit::NonMonotoneConversionPrice(idx));
        }
        total_principal += &p;
        prev_ps = Some((p, s));
    }

    let already = decimal_to_bigint_scaled(input.already_converted_principal.amount(), m_scale);
    if already > total_principal {
        return Err(InvalidSlidingScaleConversionAudit::ConvertedExceedsTotalPrincipal);
    }

    Ok(currency)
}

fn try_kernel_fast_path(
    input: &SlidingScaleConversionInput,
    currency: Currency,
) -> Option<SlidingScaleConversionAudit> {
    let (m_scale, s_scale) = scales(input);
    let kernel_input = KernelSlidingScaleInput {
        opening_common_shares: decimal_to_scaled_u128(
            canonical_decimal(input.opening_common_shares.amount()),
            s_scale,
        )?,
        already_converted_principal: decimal_to_scaled_u128(
            canonical_decimal(input.already_converted_principal.amount()),
            m_scale,
        )?,
    };

    let mut blocks = Vec::with_capacity(input.blocks.len());
    for b in &input.blocks {
        blocks.push(KernelConversionBlock {
            block_principal: decimal_to_scaled_u128(
                canonical_decimal(b.block_principal.amount()),
                m_scale,
            )?,
            block_shares: decimal_to_scaled_u128(
                canonical_decimal(b.block_shares.amount()),
                s_scale,
            )?,
        });
    }

    let audit = match evaluate_sliding_scale_conversion(kernel_input, &blocks) {
        Ok(audit) => audit,
        Err(SlidingScaleKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    Some(SlidingScaleConversionAudit {
        currency,
        block_count: audit.block_count,
        total_issue_principal: kernel_scaled_u128_to_exact(audit.total_issue_principal, m_scale),
        remaining_principal: kernel_scaled_u128_to_exact(audit.remaining_principal, m_scale),
        total_max_conversion_shares: kernel_scaled_u128_to_exact(
            audit.total_max_conversion_shares,
            s_scale,
        ),
        post_full_conversion_common_shares: kernel_scaled_u128_to_exact(
            audit.post_full_conversion_common_shares,
            s_scale,
        ),
        active_block_index: audit.active_block_index,
        remaining_in_active_block: kernel_scaled_u128_to_exact(
            audit.remaining_in_active_block,
            m_scale,
        ),
        initial_conversion_price: kernel_price_ratio_to_exact(
            audit.initial_conversion_price,
            m_scale,
            s_scale,
        ),
        active_conversion_price: kernel_price_ratio_to_exact(
            audit.active_conversion_price,
            m_scale,
            s_scale,
        ),
        final_conversion_price: kernel_price_ratio_to_exact(
            audit.final_conversion_price,
            m_scale,
            s_scale,
        ),
        blended_conversion_price: kernel_price_ratio_to_exact(
            audit.blended_conversion_price,
            m_scale,
            s_scale,
        ),
        remaining_blended_conversion_price: audit
            .remaining_blended_conversion_price
            .map(|r| kernel_price_ratio_to_exact(r, m_scale, s_scale)),
        already_converted_shares: kernel_scaled_ratio_to_exact(
            audit.already_converted_shares,
            s_scale,
        ),
        remaining_conversion_shares: kernel_scaled_ratio_to_exact(
            audit.remaining_conversion_shares,
            s_scale,
        ),
        naive_initial_conversion_shares: kernel_scaled_ratio_to_exact(
            audit.naive_initial_conversion_shares,
            s_scale,
        ),
        overhang_shares_saved_by_sliding_scale: kernel_scaled_ratio_to_exact(
            audit.overhang_shares_saved_by_sliding_scale,
            s_scale,
        ),
        active_to_initial_conversion_ratio: kernel_dimensionless_ratio_to_exact(
            audit.active_to_initial_conversion_ratio,
        ),
        final_to_initial_conversion_ratio: kernel_dimensionless_ratio_to_exact(
            audit.final_to_initial_conversion_ratio,
        ),
        max_dilution_ownership_share: kernel_dimensionless_ratio_to_exact(
            audit.max_dilution_ownership_share,
        ),
        fully_converted: audit.fully_converted,
        sliding_scale_step_up_present: audit.sliding_scale_step_up_present,
        competitive_forestalling_active: audit.competitive_forestalling_active,
    })
}

fn evaluate_bigint_fallback(
    input: &SlidingScaleConversionInput,
    currency: Currency,
) -> SlidingScaleConversionAudit {
    let (m_scale, s_scale) = scales(input);
    let m_den = pow10_bigint(m_scale);
    let s_den = pow10_bigint(s_scale);

    let opening = decimal_to_bigint_scaled(input.opening_common_shares.amount(), s_scale);
    let already = decimal_to_bigint_scaled(input.already_converted_principal.amount(), m_scale);
    let blocks: Vec<(BigInt, BigInt)> = input
        .blocks
        .iter()
        .map(|b| {
            (
                decimal_to_bigint_scaled(b.block_principal.amount(), m_scale),
                decimal_to_bigint_scaled(b.block_shares.amount(), s_scale),
            )
        })
        .collect();

    let mut total_p = BigInt::zero();
    let mut total_s = BigInt::zero();
    let mut active_found = false;
    let mut active_idx = 0usize;
    let mut conv_in_active = BigInt::zero();
    let mut rem_in_active = BigInt::zero();
    let mut shares_before = BigInt::zero();
    let mut shares_after = BigInt::zero();

    for (idx, (bp, bs)) in blocks.iter().enumerate() {
        let next_p = &total_p + bp;
        let next_s = &total_s + bs;
        if active_found {
            shares_after += bs;
        } else if already < next_p {
            conv_in_active = &already - &total_p;
            rem_in_active = bp - &conv_in_active;
            active_found = true;
            active_idx = idx;
            shares_before.clone_from(&total_s);
        } else {
            active_idx = idx;
            shares_before.clone_from(&next_s);
        }
        total_p = next_p;
        total_s = next_s;
    }

    let remaining_p = &total_p - &already;
    let post_full_shares = &opening + &total_s;
    let (p0, s0) = &blocks[0];
    let (pa, sa) = &blocks[active_idx];
    let (pl, sl) = &blocks[blocks.len() - 1];

    let price = |p: &BigInt, s: &BigInt| ExactRational::new_reduced(p * &s_den, s * &m_den);
    let (already_sh, rem_sh, rem_blended) = if active_found {
        let conv_num = &shares_before * pa + &conv_in_active * sa;
        let rem_num = &shares_after * pa + &rem_in_active * sa;
        let conv_r = ExactRational::new_reduced(conv_num, pa * &s_den);
        let rem_r = ExactRational::new_reduced(rem_num.clone(), pa * &s_den);
        let rem_p = ExactRational::new_reduced(&remaining_p * pa * &s_den, rem_num * &m_den);
        (conv_r, rem_r, Some(rem_p))
    } else {
        (
            ExactRational::new_reduced(total_s.clone(), s_den.clone()),
            ExactRational::new_reduced(BigInt::zero(), BigInt::from(1u8)),
            None,
        )
    };

    let naive_num = &total_p * s0;
    let saved_num = &naive_num - &total_s * p0;
    let fully_converted = !active_found;
    let step_up = p0 * sl < s0 * pl;
    let forestalling = !fully_converted && (pa * sl < sa * pl);

    SlidingScaleConversionAudit {
        currency,
        block_count: blocks.len(),
        total_issue_principal: ExactRational::new_reduced(total_p.clone(), m_den.clone()),
        remaining_principal: ExactRational::new_reduced(remaining_p, m_den.clone()),
        total_max_conversion_shares: ExactRational::new_reduced(total_s.clone(), s_den.clone()),
        post_full_conversion_common_shares: ExactRational::new_reduced(
            post_full_shares.clone(),
            s_den.clone(),
        ),
        active_block_index: active_idx,
        remaining_in_active_block: ExactRational::new_reduced(rem_in_active, m_den.clone()),
        initial_conversion_price: price(p0, s0),
        active_conversion_price: price(pa, sa),
        final_conversion_price: price(pl, sl),
        blended_conversion_price: price(&total_p, &total_s),
        remaining_blended_conversion_price: rem_blended,
        already_converted_shares: already_sh,
        remaining_conversion_shares: rem_sh,
        naive_initial_conversion_shares: ExactRational::new_reduced(naive_num, p0 * &s_den),
        overhang_shares_saved_by_sliding_scale: ExactRational::new_reduced(saved_num, p0 * &s_den),
        active_to_initial_conversion_ratio: ExactRational::new_reduced(p0 * sa, s0 * pa),
        final_to_initial_conversion_ratio: ExactRational::new_reduced(p0 * sl, s0 * pl),
        max_dilution_ownership_share: ExactRational::new_reduced(total_s, post_full_shares),
        fully_converted,
        sliding_scale_step_up_present: step_up,
        competitive_forestalling_active: forestalling,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(amount, Currency::USD)).expect("non-negative USD")
    }

    fn sh(amount: Decimal) -> ShareQuantity {
        ShareQuantity::new(amount).expect("non-negative shares")
    }

    #[test]
    fn sliding_scale_fast_path_and_trailing_zeros() {
        let input = SlidingScaleConversionInput {
            opening_common_shares: sh(Decimal::from_str_exact("1000000.00").unwrap()),
            already_converted_principal: usd(Decimal::from_str_exact("8000000.00").unwrap()),
            blocks: vec![
                ConversionBlockSpec {
                    block_principal: usd(Decimal::from_str_exact("6000000.00").unwrap()),
                    block_shares: sh(Decimal::from_str_exact("150000.00").unwrap()),
                },
                ConversionBlockSpec {
                    block_principal: usd(Decimal::from_str_exact("6000000.00").unwrap()),
                    block_shares: sh(Decimal::from_str_exact("120000.00").unwrap()),
                },
                ConversionBlockSpec {
                    block_principal: usd(Decimal::from_str_exact("6000000.00").unwrap()),
                    block_shares: sh(Decimal::from_str_exact("100000.00").unwrap()),
                },
            ],
        };

        let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
        let fallback = evaluate_bigint_fallback(&input, Currency::USD);
        let audit = SlidingScaleConversionAudit::try_new(&input).unwrap();
        assert_eq!(audit, fast);
        assert_eq!(audit, fallback);
        assert_eq!(audit.active_block_index(), 1);
        assert_eq!(audit.blended_conversion_price_ratio_string(), "1800/37");
        assert_eq!(
            audit.remaining_blended_conversion_price_ratio_string(),
            Some("500/9".to_owned())
        );
        assert_eq!(
            audit.overhang_shares_saved_by_sliding_scale_ratio_string(),
            "80000"
        );
        assert!(audit.competitive_forestalling_active());
    }

    #[test]
    fn sliding_scale_serde_bounds_and_overprecision_rejected() {
        let too_many = (0..=MAX_CONVERSION_BLOCKS)
            .map(|_| r#"{"block_principal":{"amount":"100","currency":"USD"},"block_shares":"1"}"#)
            .collect::<Vec<_>>()
            .join(",");
        let json = format!(
            r#"{{"opening_common_shares":"100","already_converted_principal":{{"amount":"0","currency":"USD"}},"blocks":[{too_many}]}}"#
        );
        assert!(serde_json::from_str::<SlidingScaleConversionInput>(&json).is_err());

        let overprecise = r#"{"opening_common_shares":"100","already_converted_principal":{"amount":"0.000000000000000000000000000001","currency":"USD"},"blocks":[{"block_principal":{"amount":"100","currency":"USD"},"block_shares":"1"}]}"#;
        assert!(serde_json::from_str::<SlidingScaleConversionInput>(overprecise).is_err());
    }

    #[test]
    fn sliding_scale_bigint_fallback_matches_on_extreme_scale() {
        let huge = Decimal::MAX;
        let tiny = Decimal::new(1, 28);
        let input = SlidingScaleConversionInput {
            opening_common_shares: sh(huge),
            already_converted_principal: usd(tiny),
            blocks: vec![
                ConversionBlockSpec {
                    block_principal: usd(huge),
                    block_shares: sh(Decimal::ONE),
                },
                ConversionBlockSpec {
                    block_principal: usd(huge),
                    block_shares: sh(tiny),
                },
            ],
        };
        assert!(try_kernel_fast_path(&input, Currency::USD).is_none());
        let audit = SlidingScaleConversionAudit::try_new(&input).unwrap();
        assert_eq!(audit.block_count(), 2);
        assert!(audit.sliding_scale_step_up_present());
        assert!(audit.competitive_forestalling_active());
    }

    proptest! {
        #[test]
        fn prop_sliding_scale_kernel_matches_bigint_across_scales(
            opening_raw in 1i64..=5_000_000,
            s_scale in 0u32..=4,
            m_scale in 0u32..=4,
            p0 in 1i64..=500_000,
            s0 in 1i64..=50_000,
            dp1 in 0i64..=500_000,
            s1 in 1i64..=50_000,
            frac_bps in 0u32..=10_000,
        ) {
            // Ensure block 1 price >= block 0 price: p1 / s1 >= p0 / s0.
            let min_p1 = (i128::from(p0) * i128::from(s1) + i128::from(s0) - 1) / i128::from(s0);
            let p1 = min_p1 + i128::from(dp1);
            let total_p = i128::from(p0) + p1;
            let already = (total_p * i128::from(frac_bps)) / 10_000;

            let input = SlidingScaleConversionInput {
                opening_common_shares: sh(Decimal::from_i128_with_scale(i128::from(opening_raw), s_scale)),
                already_converted_principal: usd(Decimal::from_i128_with_scale(already, m_scale)),
                blocks: vec![
                    ConversionBlockSpec {
                        block_principal: usd(Decimal::from_i128_with_scale(i128::from(p0), m_scale)),
                        block_shares: sh(Decimal::from_i128_with_scale(i128::from(s0), s_scale)),
                    },
                    ConversionBlockSpec {
                        block_principal: usd(Decimal::from_i128_with_scale(p1, m_scale)),
                        block_shares: sh(Decimal::from_i128_with_scale(i128::from(s1), s_scale)),
                    },
                ],
            };

            let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
            let fallback = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}

//! Multi-period goodwill, trademark, and leasehold write-up income-padding
//! artifice, direct surplus write-off bypass, and tangible-equity
//! reconciliation (Graham and Dodd, *Security Analysis*, Ch. 33, pp. 435-439:
//! Park and Tilford, Inc. / Tintex 1929-1930 and 1939; United Cigar Stores
//! 1924-1927).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::intangible_writeup_artifice::{
    IntangibleWriteupKernelError, KernelIntangibleWriteupAudit, KernelIntangibleWriteupInput,
    KernelIntangibleWriteupPeriod,
    MAX_INTANGIBLE_WRITEUP_PERIODS as KERNEL_MAX_INTANGIBLE_WRITEUP_PERIODS,
    evaluate_intangible_writeup_artifice,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

/// Maximum number of reporting periods admitted in one intangible write-up audit.
pub const MAX_INTANGIBLE_WRITEUP_PERIODS: usize = KERNEL_MAX_INTANGIBLE_WRITEUP_PERIODS;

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

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<IntangibleWriteupPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedPeriodsVisitor;

    impl<'de> Visitor<'de> for BoundedPeriodsVisitor {
        type Value = Vec<IntangibleWriteupPeriodSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_INTANGIBLE_WRITEUP_PERIODS} intangible write-up periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq
                .size_hint()
                .unwrap_or(0)
                .min(MAX_INTANGIBLE_WRITEUP_PERIODS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<IntangibleWriteupPeriodSpec>()? {
                if items.len() == MAX_INTANGIBLE_WRITEUP_PERIODS {
                    return Err(A::Error::custom(format!(
                        "intangible write-up audit accepts at most {MAX_INTANGIBLE_WRITEUP_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedPeriodsVisitor)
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

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_eps_u128_to_exact(value: RationalU128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// One reporting period's intangible write-ups, amortization, and surplus bypasses.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntangibleWriteupPeriodSpec {
    /// Net earnings reported in the income account for the period.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_earnings: Money,
    /// Write-up of goodwill, trademarks, or leaseholds credited to income / deducted from expense.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intangible_writeup_credited_to_income: NonNegativeMoney,
    /// Amortization of legitimate opening intangibles charged to the income account.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_intangible_amortization_charged_to_income: NonNegativeMoney,
    /// Amortization of previously capitalized artificial write-ups charged to the income account.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub writeup_amortization_charged_to_income: NonNegativeMoney,
    /// Write-off of legitimate opening intangibles charged directly to surplus.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_intangible_written_off_to_surplus: NonNegativeMoney,
    /// Write-off of previously capitalized artificial write-ups charged directly to surplus.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub writeup_written_off_to_surplus: NonNegativeMoney,
    /// Other operating charges deducted directly from surplus.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub other_direct_surplus_charges: NonNegativeMoney,
}

/// Strictly price-free inputs for [`IntangibleWriteupArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IntangibleWriteupArtificeInput {
    /// Balance-sheet intangible / goodwill asset at the start of the window.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_intangible_balance: NonNegativeMoney,
    /// Reported common equity (capital and surplus) at the end of the window.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_ending_common_equity: Money,
    /// Common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Ordered reporting periods (`1..=MAX_INTANGIBLE_WRITEUP_PERIODS`).
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<IntangibleWriteupPeriodSpec>,
}

/// Rejection reasons for [`IntangibleWriteupArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidIntangibleWriteupArtificeAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Common share count must be strictly positive.
    ZeroCommonShares,
    /// At least one period is required.
    EmptyPeriods,
    /// Period count exceeds [`MAX_INTANGIBLE_WRITEUP_PERIODS`].
    TooManyPeriods { max: usize, actual: usize },
    /// Period at the given 0-based index reduces the intangible balance below zero.
    IntangibleBalanceOverdraft(usize),
}

impl fmt::Display for InvalidIntangibleWriteupArtificeAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroCommonShares => {
                write!(f, "common share count must be strictly positive")
            }
            Self::EmptyPeriods => {
                write!(f, "intangible write-up audit requires at least one period")
            }
            Self::TooManyPeriods { max, actual } => {
                write!(
                    f,
                    "intangible write-up audit accepts at most {max} periods, got {actual}"
                )
            }
            Self::IntangibleBalanceOverdraft(idx) => {
                write!(f, "period {idx} reduces the intangible balance below zero")
            }
        }
    }
}

impl std::error::Error for InvalidIntangibleWriteupArtificeAudit {}

/// Verified Ch. 33 multi-period intangible write-up and tangible-equity audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntangibleWriteupArtificeAudit {
    currency: Currency,
    period_count: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_intangible_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_intangible_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_intangible_balance_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_writeups_credited_to_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_opening_amortization_charged_to_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_writeup_amortization_charged_to_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_opening_written_off_to_surplus: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_writeup_written_off_to_surplus: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_other_direct_surplus_charges: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_reported_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_corrected_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_earnings_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    tangible_ending_common_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    corrected_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overstatement_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    tangible_bvps: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    intangible_to_reported_equity: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_period_earnings_overstatement: ExactRational,
    peak_overstatement_period_index: usize,
    writeup_padding_detected: bool,
    surplus_writeoff_bypass_detected: bool,
    masked_cumulative_loss: bool,
    tangible_equity_deficit: bool,
}

impl IntangibleWriteupArtificeAudit {
    /// Evaluates a Ch. 33 multi-period intangible write-up audit using the
    /// verified `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidIntangibleWriteupArtificeAudit`] on currency mismatch,
    /// zero common shares, empty or oversized period schedules, or an
    /// intangible balance overdraft.
    pub fn try_new(
        input: &IntangibleWriteupArtificeInput,
    ) -> Result<Self, InvalidIntangibleWriteupArtificeAudit> {
        let currency = input.opening_intangible_balance.currency();
        if input.reported_ending_common_equity.currency() != currency {
            return Err(InvalidIntangibleWriteupArtificeAudit::CurrencyMismatch {
                expected: currency,
                actual: input.reported_ending_common_equity.currency(),
            });
        }
        if input.common_shares.amount().is_zero() {
            return Err(InvalidIntangibleWriteupArtificeAudit::ZeroCommonShares);
        }
        if input.periods.is_empty() {
            return Err(InvalidIntangibleWriteupArtificeAudit::EmptyPeriods);
        }
        if input.periods.len() > MAX_INTANGIBLE_WRITEUP_PERIODS {
            return Err(InvalidIntangibleWriteupArtificeAudit::TooManyPeriods {
                max: MAX_INTANGIBLE_WRITEUP_PERIODS,
                actual: input.periods.len(),
            });
        }
        for period in &input.periods {
            for actual in [
                period.reported_earnings.currency(),
                period.intangible_writeup_credited_to_income.currency(),
                period
                    .opening_intangible_amortization_charged_to_income
                    .currency(),
                period.writeup_amortization_charged_to_income.currency(),
                period.opening_intangible_written_off_to_surplus.currency(),
                period.writeup_written_off_to_surplus.currency(),
                period.other_direct_surplus_charges.currency(),
            ] {
                if actual != currency {
                    return Err(InvalidIntangibleWriteupArtificeAudit::CurrencyMismatch {
                        expected: currency,
                        actual,
                    });
                }
            }
        }

        let open_dec = canonical_decimal(input.opening_intangible_balance.amount());
        let eq_dec = canonical_decimal(input.reported_ending_common_equity.amount());
        let sh_dec = canonical_decimal(input.common_shares.amount());
        let s_scale = sh_dec.scale();

        let mut m_scale = open_dec.scale().max(eq_dec.scale());
        for p in &input.periods {
            m_scale = m_scale
                .max(canonical_decimal(p.reported_earnings.amount()).scale())
                .max(canonical_decimal(p.intangible_writeup_credited_to_income.amount()).scale())
                .max(
                    canonical_decimal(p.opening_intangible_amortization_charged_to_income.amount())
                        .scale(),
                )
                .max(canonical_decimal(p.writeup_amortization_charged_to_income.amount()).scale())
                .max(
                    canonical_decimal(p.opening_intangible_written_off_to_surplus.amount()).scale(),
                )
                .max(canonical_decimal(p.writeup_written_off_to_surplus.amount()).scale())
                .max(canonical_decimal(p.other_direct_surplus_charges.amount()).scale());
        }

        if let Some(audit) = Self::try_kernel_fast_path(
            currency,
            open_dec,
            eq_dec,
            sh_dec,
            m_scale,
            s_scale,
            &input.periods,
        )? {
            return Ok(audit);
        }

        Self::evaluate_bigint_fallback(
            currency,
            open_dec,
            eq_dec,
            sh_dec,
            m_scale,
            s_scale,
            &input.periods,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_kernel_fast_path(
        currency: Currency,
        open_dec: Decimal,
        eq_dec: Decimal,
        sh_dec: Decimal,
        m_scale: u32,
        s_scale: u32,
        periods: &[IntangibleWriteupPeriodSpec],
    ) -> Result<Option<Self>, InvalidIntangibleWriteupArtificeAudit> {
        let (Some(open_u128), Some(eq_i128), Some(sh_u128)) = (
            decimal_to_scaled_u128(open_dec, m_scale),
            decimal_to_scaled_i128(eq_dec, m_scale),
            decimal_to_scaled_u128(sh_dec, s_scale),
        ) else {
            return Ok(None);
        };
        let mut kernel_periods = Vec::with_capacity(periods.len());
        for p in periods {
            let (
                Some(rep),
                Some(wu),
                Some(am_open),
                Some(am_wu),
                Some(sw_open),
                Some(sw_wu),
                Some(os),
            ) = (
                decimal_to_scaled_i128(canonical_decimal(p.reported_earnings.amount()), m_scale),
                decimal_to_scaled_u128(
                    canonical_decimal(p.intangible_writeup_credited_to_income.amount()),
                    m_scale,
                ),
                decimal_to_scaled_u128(
                    canonical_decimal(p.opening_intangible_amortization_charged_to_income.amount()),
                    m_scale,
                ),
                decimal_to_scaled_u128(
                    canonical_decimal(p.writeup_amortization_charged_to_income.amount()),
                    m_scale,
                ),
                decimal_to_scaled_u128(
                    canonical_decimal(p.opening_intangible_written_off_to_surplus.amount()),
                    m_scale,
                ),
                decimal_to_scaled_u128(
                    canonical_decimal(p.writeup_written_off_to_surplus.amount()),
                    m_scale,
                ),
                decimal_to_scaled_u128(
                    canonical_decimal(p.other_direct_surplus_charges.amount()),
                    m_scale,
                ),
            )
            else {
                return Ok(None);
            };
            kernel_periods.push(KernelIntangibleWriteupPeriod {
                reported_earnings: rep,
                intangible_writeup_credited_to_income: wu,
                opening_intangible_amortization_charged_to_income: am_open,
                writeup_amortization_charged_to_income: am_wu,
                opening_intangible_written_off_to_surplus: sw_open,
                writeup_written_off_to_surplus: sw_wu,
                other_direct_surplus_charges: os,
            });
        }

        let kernel_input = KernelIntangibleWriteupInput {
            opening_intangible_balance: open_u128,
            reported_ending_common_equity: eq_i128,
            common_shares: sh_u128,
        };

        match evaluate_intangible_writeup_artifice(kernel_input, &kernel_periods) {
            Ok(out) => Ok(Some(Self::from_kernel_output(
                currency, &out, m_scale, s_scale,
            ))),
            Err(IntangibleWriteupKernelError::ZeroCommonShares) => {
                Err(InvalidIntangibleWriteupArtificeAudit::ZeroCommonShares)
            }
            Err(IntangibleWriteupKernelError::EmptyPeriods) => {
                Err(InvalidIntangibleWriteupArtificeAudit::EmptyPeriods)
            }
            Err(IntangibleWriteupKernelError::TooManyPeriods) => {
                Err(InvalidIntangibleWriteupArtificeAudit::TooManyPeriods {
                    max: MAX_INTANGIBLE_WRITEUP_PERIODS,
                    actual: periods.len(),
                })
            }
            Err(IntangibleWriteupKernelError::IntangibleBalanceOverdraft(idx)) => {
                Err(InvalidIntangibleWriteupArtificeAudit::IntangibleBalanceOverdraft(idx))
            }
            Err(IntangibleWriteupKernelError::Overflow) => Ok(None),
        }
    }

    fn from_kernel_output(
        currency: Currency,
        out: &KernelIntangibleWriteupAudit,
        m_scale: u32,
        s_scale: u32,
    ) -> Self {
        Self {
            currency,
            period_count: out.period_count,
            opening_intangible_balance: scaled_u128_to_exact(
                out.opening_intangible_balance,
                m_scale,
            ),
            ending_intangible_balance: scaled_u128_to_exact(out.ending_intangible_balance, m_scale),
            net_intangible_balance_change: scaled_i128_to_exact(
                out.net_intangible_balance_change,
                m_scale,
            ),
            total_writeups_credited_to_income: scaled_u128_to_exact(
                out.total_writeups_credited_to_income,
                m_scale,
            ),
            total_opening_amortization_charged_to_income: scaled_u128_to_exact(
                out.total_opening_amortization_charged_to_income,
                m_scale,
            ),
            total_writeup_amortization_charged_to_income: scaled_u128_to_exact(
                out.total_writeup_amortization_charged_to_income,
                m_scale,
            ),
            total_opening_written_off_to_surplus: scaled_u128_to_exact(
                out.total_opening_written_off_to_surplus,
                m_scale,
            ),
            total_writeup_written_off_to_surplus: scaled_u128_to_exact(
                out.total_writeup_written_off_to_surplus,
                m_scale,
            ),
            total_other_direct_surplus_charges: scaled_u128_to_exact(
                out.total_other_direct_surplus_charges,
                m_scale,
            ),
            total_reported_earnings: scaled_i128_to_exact(out.total_reported_earnings, m_scale),
            total_corrected_earnings: scaled_i128_to_exact(out.total_corrected_earnings, m_scale),
            total_earnings_overstatement: scaled_u128_to_exact(
                out.total_earnings_overstatement,
                m_scale,
            ),
            tangible_ending_common_equity: scaled_i128_to_exact(
                out.tangible_ending_common_equity,
                m_scale,
            ),
            reported_eps: kernel_eps_i128_to_exact(out.reported_eps, m_scale, s_scale),
            corrected_eps: kernel_eps_i128_to_exact(out.corrected_eps, m_scale, s_scale),
            overstatement_per_share: kernel_eps_u128_to_exact(
                out.overstatement_per_share,
                m_scale,
                s_scale,
            ),
            tangible_bvps: kernel_eps_i128_to_exact(out.tangible_bvps, m_scale, s_scale),
            intangible_to_reported_equity: out
                .intangible_to_reported_equity
                .map(kernel_u128_ratio_to_exact),
            max_period_earnings_overstatement: scaled_u128_to_exact(
                out.max_period_earnings_overstatement,
                m_scale,
            ),
            peak_overstatement_period_index: out.peak_overstatement_period_index,
            writeup_padding_detected: out.writeup_padding_detected,
            surplus_writeoff_bypass_detected: out.surplus_writeoff_bypass_detected,
            masked_cumulative_loss: out.masked_cumulative_loss,
            tangible_equity_deficit: out.tangible_equity_deficit,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn evaluate_bigint_fallback(
        currency: Currency,
        open_dec: Decimal,
        eq_dec: Decimal,
        sh_dec: Decimal,
        m_scale: u32,
        s_scale: u32,
        periods: &[IntangibleWriteupPeriodSpec],
    ) -> Result<Self, InvalidIntangibleWriteupArtificeAudit> {
        let m_factor = pow10_bigint(m_scale);
        let s_factor = pow10_bigint(s_scale);
        let open = decimal_to_bigint_scaled(open_dec, m_scale);
        let eq = decimal_to_bigint_scaled(eq_dec, m_scale);
        let shares = decimal_to_bigint_scaled(sh_dec, s_scale);

        let mut opening_pool = open.clone();
        let mut artificial_pool = BigInt::zero();
        let mut total_wu = BigInt::zero();
        let mut total_am_open = BigInt::zero();
        let mut total_am_wu = BigInt::zero();
        let mut total_sw_open = BigInt::zero();
        let mut total_sw_wu = BigInt::zero();
        let mut total_os = BigInt::zero();
        let mut total_rep = BigInt::zero();
        let mut max_over = BigInt::zero();
        let mut peak_idx = 0usize;

        for (idx, p) in periods.iter().enumerate() {
            let rep = decimal_to_bigint_scaled(p.reported_earnings.amount(), m_scale);
            let wu =
                decimal_to_bigint_scaled(p.intangible_writeup_credited_to_income.amount(), m_scale);
            let am_open = decimal_to_bigint_scaled(
                p.opening_intangible_amortization_charged_to_income.amount(),
                m_scale,
            );
            let am_wu = decimal_to_bigint_scaled(
                p.writeup_amortization_charged_to_income.amount(),
                m_scale,
            );
            let sw_open = decimal_to_bigint_scaled(
                p.opening_intangible_written_off_to_surplus.amount(),
                m_scale,
            );
            let sw_wu =
                decimal_to_bigint_scaled(p.writeup_written_off_to_surplus.amount(), m_scale);
            let os = decimal_to_bigint_scaled(p.other_direct_surplus_charges.amount(), m_scale);

            let open_draw = &am_open + &sw_open;
            let art_avail = &artificial_pool + &wu;
            let art_draw = &am_wu + &sw_wu;
            if opening_pool < open_draw || art_avail < art_draw {
                return Err(InvalidIntangibleWriteupArtificeAudit::IntangibleBalanceOverdraft(idx));
            }
            opening_pool -= open_draw;
            artificial_pool = art_avail - art_draw;

            total_wu += &wu;
            total_am_open += &am_open;
            total_am_wu += &am_wu;
            total_sw_open += &sw_open;
            total_sw_wu += &sw_wu;
            total_os += &os;
            total_rep += &rep;

            let period_gross = &wu + &os;
            let period_over = if period_gross >= am_wu {
                period_gross - &am_wu
            } else {
                BigInt::zero()
            };
            if period_over > max_over {
                max_over = period_over;
                peak_idx = idx;
            }
        }

        let ending = opening_pool + artificial_pool;
        Ok(Self::build_bigint_audit(
            currency,
            periods.len(),
            open,
            ending,
            eq,
            &shares,
            m_factor,
            &s_factor,
            total_wu,
            total_am_open,
            total_am_wu,
            total_sw_open,
            total_sw_wu,
            total_os,
            &total_rep,
            max_over,
            peak_idx,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_bigint_audit(
        currency: Currency,
        period_count: usize,
        open: BigInt,
        ending: BigInt,
        eq: BigInt,
        shares: &BigInt,
        m_factor: BigInt,
        s_factor: &BigInt,
        total_wu: BigInt,
        total_am_open: BigInt,
        total_am_wu: BigInt,
        total_sw_open: BigInt,
        total_sw_wu: BigInt,
        total_os: BigInt,
        total_rep: &BigInt,
        max_over: BigInt,
        peak_idx: usize,
    ) -> Self {
        let net_change = &ending - &open;
        let total_over = (&total_wu - &total_am_wu) + &total_os;
        let total_corr = total_rep - &total_over;
        let tangible_eq = &eq - &ending;
        let eps_den = shares * &m_factor;
        let intangible_to_reported_equity = if eq.is_positive() {
            Some(ExactRational::new_reduced(ending.clone(), eq))
        } else {
            None
        };
        let writeup_padding_detected = total_wu.is_positive();
        let surplus_writeoff_bypass_detected =
            total_sw_open.is_positive() || total_sw_wu.is_positive() || total_os.is_positive();
        let masked_cumulative_loss = !total_rep.is_negative() && total_corr.is_negative();
        let tangible_equity_deficit = tangible_eq.is_negative();

        Self {
            currency,
            period_count,
            opening_intangible_balance: ExactRational::new_reduced(open, m_factor.clone()),
            ending_intangible_balance: ExactRational::new_reduced(ending, m_factor.clone()),
            net_intangible_balance_change: ExactRational::new_reduced(net_change, m_factor.clone()),
            total_writeups_credited_to_income: ExactRational::new_reduced(
                total_wu,
                m_factor.clone(),
            ),
            total_opening_amortization_charged_to_income: ExactRational::new_reduced(
                total_am_open,
                m_factor.clone(),
            ),
            total_writeup_amortization_charged_to_income: ExactRational::new_reduced(
                total_am_wu,
                m_factor.clone(),
            ),
            total_opening_written_off_to_surplus: ExactRational::new_reduced(
                total_sw_open,
                m_factor.clone(),
            ),
            total_writeup_written_off_to_surplus: ExactRational::new_reduced(
                total_sw_wu,
                m_factor.clone(),
            ),
            total_other_direct_surplus_charges: ExactRational::new_reduced(
                total_os,
                m_factor.clone(),
            ),
            total_reported_earnings: ExactRational::new_reduced(
                total_rep.clone(),
                m_factor.clone(),
            ),
            total_corrected_earnings: ExactRational::new_reduced(
                total_corr.clone(),
                m_factor.clone(),
            ),
            total_earnings_overstatement: ExactRational::new_reduced(
                total_over.clone(),
                m_factor.clone(),
            ),
            tangible_ending_common_equity: ExactRational::new_reduced(
                tangible_eq.clone(),
                m_factor.clone(),
            ),
            reported_eps: ExactRational::new_reduced(total_rep * s_factor, eps_den.clone()),
            corrected_eps: ExactRational::new_reduced(&total_corr * s_factor, eps_den.clone()),
            overstatement_per_share: ExactRational::new_reduced(
                &total_over * s_factor,
                eps_den.clone(),
            ),
            tangible_bvps: ExactRational::new_reduced(&tangible_eq * s_factor, eps_den),
            intangible_to_reported_equity,
            max_period_earnings_overstatement: ExactRational::new_reduced(max_over, m_factor),
            peak_overstatement_period_index: peak_idx,
            writeup_padding_detected,
            surplus_writeoff_bypass_detected,
            masked_cumulative_loss,
            tangible_equity_deficit,
        }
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
    pub fn opening_intangible_balance_ratio_string(&self) -> String {
        self.opening_intangible_balance.to_ratio_string()
    }

    #[must_use]
    pub fn ending_intangible_balance_ratio_string(&self) -> String {
        self.ending_intangible_balance.to_ratio_string()
    }

    #[must_use]
    pub fn net_intangible_balance_change_ratio_string(&self) -> String {
        self.net_intangible_balance_change.to_ratio_string()
    }

    #[must_use]
    pub fn total_writeups_credited_to_income_ratio_string(&self) -> String {
        self.total_writeups_credited_to_income.to_ratio_string()
    }

    #[must_use]
    pub fn total_opening_amortization_charged_to_income_ratio_string(&self) -> String {
        self.total_opening_amortization_charged_to_income
            .to_ratio_string()
    }

    #[must_use]
    pub fn total_writeup_amortization_charged_to_income_ratio_string(&self) -> String {
        self.total_writeup_amortization_charged_to_income
            .to_ratio_string()
    }

    #[must_use]
    pub fn total_opening_written_off_to_surplus_ratio_string(&self) -> String {
        self.total_opening_written_off_to_surplus.to_ratio_string()
    }

    #[must_use]
    pub fn total_writeup_written_off_to_surplus_ratio_string(&self) -> String {
        self.total_writeup_written_off_to_surplus.to_ratio_string()
    }

    #[must_use]
    pub fn total_other_direct_surplus_charges_ratio_string(&self) -> String {
        self.total_other_direct_surplus_charges.to_ratio_string()
    }

    #[must_use]
    pub fn total_reported_earnings_ratio_string(&self) -> String {
        self.total_reported_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_corrected_earnings_ratio_string(&self) -> String {
        self.total_corrected_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_earnings_overstatement_ratio_string(&self) -> String {
        self.total_earnings_overstatement.to_ratio_string()
    }

    #[must_use]
    pub fn tangible_ending_common_equity_ratio_string(&self) -> String {
        self.tangible_ending_common_equity.to_ratio_string()
    }

    #[must_use]
    pub fn reported_eps_ratio_string(&self) -> String {
        self.reported_eps.to_ratio_string()
    }

    #[must_use]
    pub fn corrected_eps_ratio_string(&self) -> String {
        self.corrected_eps.to_ratio_string()
    }

    #[must_use]
    pub fn overstatement_per_share_ratio_string(&self) -> String {
        self.overstatement_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn tangible_bvps_ratio_string(&self) -> String {
        self.tangible_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn intangible_to_reported_equity_ratio_string(&self) -> Option<String> {
        self.intangible_to_reported_equity
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn max_period_earnings_overstatement_ratio_string(&self) -> String {
        self.max_period_earnings_overstatement.to_ratio_string()
    }

    #[must_use]
    pub const fn peak_overstatement_period_index(&self) -> usize {
        self.peak_overstatement_period_index
    }

    #[must_use]
    pub const fn writeup_padding_detected(&self) -> bool {
        self.writeup_padding_detected
    }

    #[must_use]
    pub const fn surplus_writeoff_bypass_detected(&self) -> bool {
        self.surplus_writeoff_bypass_detected
    }

    #[must_use]
    pub const fn masked_cumulative_loss(&self) -> bool {
        self.masked_cumulative_loss
    }

    #[must_use]
    pub const fn tangible_equity_deficit(&self) -> bool {
        self.tangible_equity_deficit
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(amount: Decimal) -> Money {
        Money::new(amount, Currency::USD)
    }

    fn usd_nn(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(usd(amount)).expect("non-negative USD")
    }

    fn shares(amount: Decimal) -> ShareQuantity {
        ShareQuantity::new(amount).expect("share quantity")
    }

    #[test]
    fn park_tilford_1929_1930_and_1939_surplus_bypass() {
        let input = IntangibleWriteupArtificeInput {
            opening_intangible_balance: usd_nn(Decimal::new(1_000_000, 0)),
            reported_ending_common_equity: usd(Decimal::new(4_341_000, 0)),
            common_shares: shares(Decimal::new(212_000, 0)),
            periods: vec![
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(72_000, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::new(600_000, 0)),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(125_000, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::new(400_000, 0)),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::new(229_000, 0)),
                },
            ],
        };
        let audit = IntangibleWriteupArtificeAudit::try_new(&input).expect("Park & Tilford");
        assert_eq!(audit.ending_intangible_balance_ratio_string(), "2000000");
        assert_eq!(audit.total_reported_earnings_ratio_string(), "197000");
        assert_eq!(audit.total_corrected_earnings_ratio_string(), "-1032000");
        assert_eq!(audit.total_earnings_overstatement_ratio_string(), "1229000");
        assert_eq!(
            audit.tangible_ending_common_equity_ratio_string(),
            "2341000"
        );
        assert_eq!(audit.peak_overstatement_period_index(), 1);
        assert!(audit.writeup_padding_detected());
        assert!(audit.surplus_writeoff_bypass_detected());
        assert!(audit.masked_cumulative_loss());
        assert!(!audit.tangible_equity_deficit());

        // Parity against BigInt fallback.
        let fb = IntangibleWriteupArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::new(1_000_000, 0),
            Decimal::new(4_341_000, 0),
            Decimal::new(212_000, 0),
            0,
            0,
            &input.periods,
        )
        .expect("fallback");
        assert_eq!(audit, fb);
    }

    #[test]
    fn writeup_then_income_amortization_cycle_restores_corrected_earnings() {
        let input = IntangibleWriteupArtificeInput {
            opening_intangible_balance: usd_nn(Decimal::ZERO),
            reported_ending_common_equity: usd(Decimal::ZERO),
            common_shares: shares(Decimal::new(100, 0)),
            periods: vec![
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(100, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::new(100, 0)),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(-100, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::new(100, 0)),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
            ],
        };
        let audit = IntangibleWriteupArtificeAudit::try_new(&input).expect("amortization cycle");
        let fb = IntangibleWriteupArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::new(100, 0),
            0,
            0,
            &input.periods,
        )
        .expect("fallback");
        assert_eq!(audit, fb);
        assert_eq!(audit.ending_intangible_balance_ratio_string(), "0");
        assert_eq!(audit.total_reported_earnings_ratio_string(), "0");
        assert_eq!(audit.total_corrected_earnings_ratio_string(), "0");
        assert_eq!(audit.total_earnings_overstatement_ratio_string(), "0");
        assert_eq!(
            audit.total_writeup_amortization_charged_to_income_ratio_string(),
            "100"
        );
        assert!(!audit.masked_cumulative_loss());

        // Opening-asset surplus write-off followed by artificial-asset income amortization.
        let split_input = IntangibleWriteupArtificeInput {
            opening_intangible_balance: usd_nn(Decimal::new(100, 0)),
            reported_ending_common_equity: usd(Decimal::ZERO),
            common_shares: shares(Decimal::new(10, 0)),
            periods: vec![
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(100, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::new(100, 0)),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::ZERO),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::new(100, 0)),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
                IntangibleWriteupPeriodSpec {
                    reported_earnings: usd(Decimal::new(-100, 0)),
                    intangible_writeup_credited_to_income: usd_nn(Decimal::ZERO),
                    opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                    writeup_amortization_charged_to_income: usd_nn(Decimal::new(100, 0)),
                    opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                    other_direct_surplus_charges: usd_nn(Decimal::ZERO),
                },
            ],
        };
        let split_audit =
            IntangibleWriteupArtificeAudit::try_new(&split_input).expect("split pool schedule");
        let split_fb = IntangibleWriteupArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::new(100, 0),
            Decimal::ZERO,
            Decimal::new(10, 0),
            0,
            0,
            &split_input.periods,
        )
        .expect("split fallback");
        assert_eq!(split_audit, split_fb);
        assert_eq!(split_audit.ending_intangible_balance_ratio_string(), "0");
        assert_eq!(
            split_audit.total_opening_written_off_to_surplus_ratio_string(),
            "100"
        );
        assert_eq!(split_audit.total_earnings_overstatement_ratio_string(), "0");
    }

    #[test]
    fn mixed_scale_overflow_triggers_bigint_fallback_automatically() {
        let huge = Decimal::new(1_000_000_000_000, 0);
        let tiny = Decimal::new(1, 28);
        let periods = vec![IntangibleWriteupPeriodSpec {
            reported_earnings: usd(huge),
            intangible_writeup_credited_to_income: usd_nn(tiny),
            opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
            writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
            opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
            writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
            other_direct_surplus_charges: usd_nn(Decimal::ZERO),
        }];
        assert_eq!(
            IntangibleWriteupArtificeAudit::try_kernel_fast_path(
                Currency::USD,
                Decimal::ZERO,
                huge,
                Decimal::new(100, 0),
                28,
                0,
                &periods,
            ),
            Ok(None),
            "mixed 10^12 / 10^-28 monetary scales must overflow kernel fast path"
        );
        let input = IntangibleWriteupArtificeInput {
            opening_intangible_balance: usd_nn(Decimal::ZERO),
            reported_ending_common_equity: usd(huge),
            common_shares: shares(Decimal::new(100, 0)),
            periods: periods.clone(),
        };
        let audit = IntangibleWriteupArtificeAudit::try_new(&input).expect("BigInt fallback");
        let fb = IntangibleWriteupArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::ZERO,
            huge,
            Decimal::new(100, 0),
            28,
            0,
            &periods,
        )
        .expect("fallback");
        assert_eq!(audit, fb);
        assert!(audit.writeup_padding_detected());
    }

    #[test]
    fn bounded_deserialization_and_validation_precedence() {
        let mut periods = Vec::new();
        for _ in 0..=MAX_INTANGIBLE_WRITEUP_PERIODS {
            periods.push(serde_json::json!({
                "reported_earnings": {"amount": "0", "currency": "USD"},
                "intangible_writeup_credited_to_income": {"amount": "0", "currency": "USD"},
                "opening_intangible_amortization_charged_to_income": {"amount": "0", "currency": "USD"},
                "writeup_amortization_charged_to_income": {"amount": "0", "currency": "USD"},
                "opening_intangible_written_off_to_surplus": {"amount": "0", "currency": "USD"},
                "writeup_written_off_to_surplus": {"amount": "0", "currency": "USD"},
                "other_direct_surplus_charges": {"amount": "0", "currency": "USD"}
            }));
        }
        let oversized = serde_json::json!({
            "opening_intangible_balance": {"amount": "10", "currency": "USD"},
            "reported_ending_common_equity": {"amount": "100", "currency": "USD"},
            "common_shares": "10",
            "periods": periods
        });
        assert!(
            serde_json::from_value::<IntangibleWriteupArtificeInput>(oversized).is_err(),
            "bounded SeqAccess must reject >32 periods during deserialization"
        );

        let overdraft = IntangibleWriteupArtificeInput {
            opening_intangible_balance: usd_nn(Decimal::new(50, 0)),
            reported_ending_common_equity: usd(Decimal::new(100, 0)),
            common_shares: shares(Decimal::new(10, 0)),
            periods: vec![IntangibleWriteupPeriodSpec {
                reported_earnings: usd(Decimal::ZERO),
                intangible_writeup_credited_to_income: usd_nn(Decimal::ZERO),
                opening_intangible_amortization_charged_to_income: usd_nn(Decimal::new(51, 0)),
                writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                other_direct_surplus_charges: usd_nn(Decimal::ZERO),
            }],
        };
        assert_eq!(
            IntangibleWriteupArtificeAudit::try_new(&overdraft),
            Err(InvalidIntangibleWriteupArtificeAudit::IntangibleBalanceOverdraft(0))
        );
    }

    proptest! {
        #[test]
        fn proptest_park_tilford_tangible_invariance_and_fallback_parity(
            open in 0i64..=100_000i64,
            eq in -50_000i64..=500_000i64,
            sh in 1i64..=100_000i64,
            rep in -100_000i64..=100_000i64,
            wu in 0i64..=100_000i64,
            os in 0i64..=50_000i64,
            delta in 1i64..=50_000i64,
        ) {
            let p1 = IntangibleWriteupPeriodSpec {
                reported_earnings: usd(Decimal::new(rep, 2)),
                intangible_writeup_credited_to_income: usd_nn(Decimal::new(wu, 2)),
                opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                other_direct_surplus_charges: usd_nn(Decimal::new(os, 2)),
            };
            let i1 = IntangibleWriteupArtificeInput {
                opening_intangible_balance: usd_nn(Decimal::new(open, 2)),
                reported_ending_common_equity: usd(Decimal::new(eq, 2)),
                common_shares: shares(Decimal::new(sh, 1)),
                periods: vec![p1],
            };
            let p2 = IntangibleWriteupPeriodSpec {
                reported_earnings: usd(Decimal::new(rep + delta, 2)),
                intangible_writeup_credited_to_income: usd_nn(Decimal::new(wu + delta, 2)),
                opening_intangible_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                writeup_amortization_charged_to_income: usd_nn(Decimal::ZERO),
                opening_intangible_written_off_to_surplus: usd_nn(Decimal::ZERO),
                writeup_written_off_to_surplus: usd_nn(Decimal::ZERO),
                other_direct_surplus_charges: usd_nn(Decimal::new(os, 2)),
            };
            let i2 = IntangibleWriteupArtificeInput {
                opening_intangible_balance: usd_nn(Decimal::new(open, 2)),
                reported_ending_common_equity: usd(Decimal::new(eq + delta, 2)),
                common_shares: shares(Decimal::new(sh, 1)),
                periods: vec![p2],
            };
            let a1 = IntangibleWriteupArtificeAudit::try_new(&i1).expect("a1");
            let a2 = IntangibleWriteupArtificeAudit::try_new(&i2).expect("a2");
            let fast2 = IntangibleWriteupArtificeAudit::try_kernel_fast_path(
                Currency::USD,
                canonical_decimal(Decimal::new(open, 2)),
                canonical_decimal(Decimal::new(eq + delta, 2)),
                canonical_decimal(Decimal::new(sh, 1)),
                2,
                1,
                &i2.periods,
            )
            .expect("fast2 ok")
            .expect("bounded proptest input fits kernel fast path");
            let fb2 = IntangibleWriteupArtificeAudit::evaluate_bigint_fallback(
                Currency::USD,
                canonical_decimal(Decimal::new(open, 2)),
                canonical_decimal(Decimal::new(eq + delta, 2)),
                canonical_decimal(Decimal::new(sh, 1)),
                2,
                1,
                &i2.periods,
            )
            .expect("fb2");
            prop_assert_eq!(&a2, &fast2);
            prop_assert_eq!(&fast2, &fb2);
            prop_assert_eq!(
                a1.total_corrected_earnings_ratio_string(),
                a2.total_corrected_earnings_ratio_string()
            );
            prop_assert_eq!(a1.corrected_eps_ratio_string(), a2.corrected_eps_ratio_string());
            prop_assert_eq!(
                a1.tangible_ending_common_equity_ratio_string(),
                a2.tangible_ending_common_equity_ratio_string()
            );
            prop_assert_eq!(a1.tangible_bvps_ratio_string(), a2.tangible_bvps_ratio_string());
        }
    }
}

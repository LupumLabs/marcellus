//! Parent-subsidiary circular surplus-to-dividend laundering, accumulated
//! subsidiary-surplus special-dividend stripping, unpaid declared-dividend
//! booking, and bond legal-list fixed-charge coverage manufacture (Graham and
//! Dodd, *Security Analysis*, Ch. 33, pp. 447-449: Western Pacific Railroad
//! 1925, Nickel Plate 1930-1931, Erie Railroad 1922, Northern Pacific
//! 1930-1931, Wabash Railway / Ann Arbor Railroad 1930 fn. 10).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::circular_dividend_artifice::{
    CircularDividendKernelError, KernelCircularDividendAudit, KernelCircularDividendInput,
    evaluate_circular_dividend_artifice,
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

fn decimal_ratio_u128(value: Decimal) -> Option<(u128, u128)> {
    let norm = canonical_decimal(value);
    if norm.is_sign_negative() {
        return None;
    }
    let scale = norm.scale();
    let num = u128::try_from(norm.mantissa()).ok()?;
    let den = 10u128.checked_pow(scale)?;
    Some((num, den))
}

fn decimal_ratio_bigint(value: Decimal) -> (BigInt, BigInt) {
    let norm = canonical_decimal(value);
    (BigInt::from(norm.mantissa()), pow10_bigint(norm.scale()))
}

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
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

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// Strictly price-free inputs for [`CircularDividendArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CircularDividendArtificeInput {
    /// Parent's standalone pre-interest operating income excluding affiliate dividends.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub parent_standalone_ebit: Money,
    /// Parent's annual fixed / interest charges (`0` if unlevered).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub parent_fixed_charges: NonNegativeMoney,
    /// Parent's annual preferred dividends.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub parent_preferred_dividends: NonNegativeMoney,
    /// Parent's common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub parent_common_shares: ShareQuantity,
    /// Parent's ownership fraction in the subsidiary in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ownership_fraction: Decimal,
    /// Subsidiary's actual current-period net earnings available for the parent's class.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub subsidiary_current_earnings: Money,
    /// Surplus cash or capital donated / returned by parent into the subsidiary.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub parent_surplus_donation_to_sub: NonNegativeMoney,
    /// Actual cash dividends paid by the subsidiary to the parent in the period.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividends_paid_by_sub: NonNegativeMoney,
    /// Dividends declared by the subsidiary and booked as parent income but never paid.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub unpaid_declared_dividends_booked: NonNegativeMoney,
    /// Legal-list or indenture fixed-charge coverage threshold (`>= 1`, e.g., `1.5`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub coverage_threshold: Decimal,
}

/// Rejection reasons for [`CircularDividendArtificeAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidCircularDividendArtificeAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Parent common share count must be strictly positive.
    ZeroCommonShares,
    /// Subsidiary ownership fraction must lie in `(0, 1]`.
    InvalidOwnershipFraction,
    /// Fixed-charge coverage threshold must be at least `1`.
    InvalidCoverageThreshold,
}

impl fmt::Display for InvalidCircularDividendArtificeAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroCommonShares => {
                write!(f, "parent common share count must be strictly positive")
            }
            Self::InvalidOwnershipFraction => {
                write!(f, "ownership fraction must lie in (0, 1]")
            }
            Self::InvalidCoverageThreshold => {
                write!(f, "fixed-charge coverage threshold must be at least 1")
            }
        }
    }
}

impl std::error::Error for InvalidCircularDividendArtificeAudit {}

/// Verified Ch. 33 parent-subsidiary circular-dividend and legal-list coverage audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CircularDividendArtificeAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_booked_sub_dividends: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    round_trip_laundered_component: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_cash_dividends_ex_round_trip: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_share_of_sub_current_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    prior_surplus_draw_component: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    concealed_sub_loss_component: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_reported_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    parent_reported_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_ebit: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_common_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_earnings_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    consolidated_true_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overstatement_per_share: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_fixed_charge_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    true_fixed_charge_coverage: Option<ExactRational>,
    round_trip_laundering_detected: bool,
    unpaid_dividend_booking_detected: bool,
    prior_surplus_stripping_detected: bool,
    concealed_sub_loss_detected: bool,
    parent_overstates_current_earnings: bool,
    reported_passes_legal_threshold: bool,
    true_passes_legal_threshold: bool,
    coverage_threshold_manufactured: bool,
    masked_consolidated_deficit: bool,
}

impl CircularDividendArtificeAudit {
    /// Evaluates Ch. 33 parent-subsidiary circular dividend laundering and
    /// legal-list fixed-charge coverage manufacture using the verified
    /// `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidCircularDividendArtificeAudit`] on currency mismatch,
    /// zero common shares, invalid ownership fraction, or coverage threshold
    /// below `1`.
    pub fn try_new(
        input: &CircularDividendArtificeInput,
    ) -> Result<Self, InvalidCircularDividendArtificeAudit> {
        let currency = input.parent_standalone_ebit.currency();
        for actual in [
            input.parent_fixed_charges.currency(),
            input.parent_preferred_dividends.currency(),
            input.subsidiary_current_earnings.currency(),
            input.parent_surplus_donation_to_sub.currency(),
            input.cash_dividends_paid_by_sub.currency(),
            input.unpaid_declared_dividends_booked.currency(),
        ] {
            if actual != currency {
                return Err(InvalidCircularDividendArtificeAudit::CurrencyMismatch {
                    expected: currency,
                    actual,
                });
            }
        }
        if input.parent_common_shares.amount().is_zero() {
            return Err(InvalidCircularDividendArtificeAudit::ZeroCommonShares);
        }
        let own = canonical_decimal(input.ownership_fraction);
        if own <= Decimal::ZERO || own > Decimal::ONE {
            return Err(InvalidCircularDividendArtificeAudit::InvalidOwnershipFraction);
        }
        let thresh = canonical_decimal(input.coverage_threshold);
        if thresh < Decimal::ONE {
            return Err(InvalidCircularDividendArtificeAudit::InvalidCoverageThreshold);
        }

        let standalone = canonical_decimal(input.parent_standalone_ebit.amount());
        let fixed = canonical_decimal(input.parent_fixed_charges.amount());
        let pref = canonical_decimal(input.parent_preferred_dividends.amount());
        let sub_curr = canonical_decimal(input.subsidiary_current_earnings.amount());
        let donation = canonical_decimal(input.parent_surplus_donation_to_sub.amount());
        let cash_div = canonical_decimal(input.cash_dividends_paid_by_sub.amount());
        let unpaid = canonical_decimal(input.unpaid_declared_dividends_booked.amount());
        let shares = canonical_decimal(input.parent_common_shares.amount());

        let m_scale = standalone
            .scale()
            .max(fixed.scale())
            .max(pref.scale())
            .max(sub_curr.scale())
            .max(donation.scale())
            .max(cash_div.scale())
            .max(unpaid.scale());
        let s_scale = shares.scale();

        if let Some(audit) = Self::try_kernel_fast_path(
            currency, standalone, fixed, pref, shares, own, sub_curr, donation, cash_div, unpaid,
            thresh, m_scale, s_scale,
        )? {
            return Ok(audit);
        }

        Ok(Self::evaluate_bigint_fallback(
            currency, standalone, fixed, pref, shares, own, sub_curr, donation, cash_div, unpaid,
            thresh, m_scale, s_scale,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_kernel_fast_path(
        currency: Currency,
        standalone: Decimal,
        fixed: Decimal,
        pref: Decimal,
        shares: Decimal,
        own: Decimal,
        sub_curr: Decimal,
        donation: Decimal,
        cash_div: Decimal,
        unpaid: Decimal,
        thresh: Decimal,
        m_scale: u32,
        s_scale: u32,
    ) -> Result<Option<Self>, InvalidCircularDividendArtificeAudit> {
        let (
            Some(standalone_i128),
            Some(fixed_u128),
            Some(pref_u128),
            Some(shares_u128),
            Some((own_n, own_d)),
            Some(sub_i128),
            Some(donation_u128),
            Some(cash_u128),
            Some(unpaid_u128),
            Some((th_n, th_d)),
        ) = (
            decimal_to_scaled_i128(standalone, m_scale),
            decimal_to_scaled_u128(fixed, m_scale),
            decimal_to_scaled_u128(pref, m_scale),
            decimal_to_scaled_u128(shares, s_scale),
            decimal_ratio_u128(own),
            decimal_to_scaled_i128(sub_curr, m_scale),
            decimal_to_scaled_u128(donation, m_scale),
            decimal_to_scaled_u128(cash_div, m_scale),
            decimal_to_scaled_u128(unpaid, m_scale),
            decimal_ratio_u128(thresh),
        )
        else {
            return Ok(None);
        };

        let kernel_input = KernelCircularDividendInput {
            parent_standalone_ebit: standalone_i128,
            parent_fixed_charges: fixed_u128,
            parent_preferred_dividends: pref_u128,
            parent_common_shares: shares_u128,
            ownership_num: own_n,
            ownership_den: own_d,
            subsidiary_current_earnings: sub_i128,
            parent_surplus_donation_to_sub: donation_u128,
            cash_dividends_paid_by_sub: cash_u128,
            unpaid_declared_dividends_booked: unpaid_u128,
            coverage_threshold_num: th_n,
            coverage_threshold_den: th_d,
        };

        match evaluate_circular_dividend_artifice(kernel_input) {
            Ok(out) => Ok(Some(Self::from_kernel_output(
                currency, &out, m_scale, s_scale,
            ))),
            Err(CircularDividendKernelError::ZeroCommonShares) => {
                Err(InvalidCircularDividendArtificeAudit::ZeroCommonShares)
            }
            Err(CircularDividendKernelError::InvalidOwnershipFraction) => {
                Err(InvalidCircularDividendArtificeAudit::InvalidOwnershipFraction)
            }
            Err(CircularDividendKernelError::InvalidCoverageThreshold) => {
                Err(InvalidCircularDividendArtificeAudit::InvalidCoverageThreshold)
            }
            Err(CircularDividendKernelError::Overflow) => Ok(None),
        }
    }

    fn from_kernel_output(
        currency: Currency,
        out: &KernelCircularDividendAudit,
        m_scale: u32,
        s_scale: u32,
    ) -> Self {
        Self {
            currency,
            total_booked_sub_dividends: scaled_u128_to_exact(
                out.total_booked_sub_dividends,
                m_scale,
            ),
            round_trip_laundered_component: scaled_u128_to_exact(
                out.round_trip_laundered_component,
                m_scale,
            ),
            net_cash_dividends_ex_round_trip: scaled_u128_to_exact(
                out.net_cash_dividends_ex_round_trip,
                m_scale,
            ),
            parent_share_of_sub_current_earnings: kernel_scaled_i128_ratio_to_exact(
                out.parent_share_of_sub_current_earnings,
                m_scale,
            ),
            prior_surplus_draw_component: kernel_scaled_i128_ratio_to_exact(
                out.prior_surplus_draw_component,
                m_scale,
            ),
            concealed_sub_loss_component: kernel_scaled_i128_ratio_to_exact(
                out.concealed_sub_loss_component,
                m_scale,
            ),
            parent_reported_ebit: scaled_i128_to_exact(out.parent_reported_ebit, m_scale),
            parent_reported_common_earnings: scaled_i128_to_exact(
                out.parent_reported_common_earnings,
                m_scale,
            ),
            consolidated_true_ebit: kernel_scaled_i128_ratio_to_exact(
                out.consolidated_true_ebit,
                m_scale,
            ),
            consolidated_true_common_earnings: kernel_scaled_i128_ratio_to_exact(
                out.consolidated_true_common_earnings,
                m_scale,
            ),
            total_earnings_overstatement: kernel_scaled_i128_ratio_to_exact(
                out.total_earnings_overstatement,
                m_scale,
            ),
            reported_eps: kernel_eps_i128_to_exact(out.reported_eps, m_scale, s_scale),
            consolidated_true_eps: kernel_eps_i128_to_exact(
                out.consolidated_true_eps,
                m_scale,
                s_scale,
            ),
            overstatement_per_share: kernel_eps_i128_to_exact(
                out.overstatement_per_share,
                m_scale,
                s_scale,
            ),
            reported_fixed_charge_coverage: out
                .reported_fixed_charge_coverage
                .map(kernel_i128_ratio_to_exact),
            true_fixed_charge_coverage: out
                .true_fixed_charge_coverage
                .map(kernel_i128_ratio_to_exact),
            round_trip_laundering_detected: out.round_trip_laundering_detected,
            unpaid_dividend_booking_detected: out.unpaid_dividend_booking_detected,
            prior_surplus_stripping_detected: out.prior_surplus_stripping_detected,
            concealed_sub_loss_detected: out.concealed_sub_loss_detected,
            parent_overstates_current_earnings: out.parent_overstates_current_earnings,
            reported_passes_legal_threshold: out.reported_passes_legal_threshold,
            true_passes_legal_threshold: out.true_passes_legal_threshold,
            coverage_threshold_manufactured: out.coverage_threshold_manufactured,
            masked_consolidated_deficit: out.masked_consolidated_deficit,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn evaluate_bigint_fallback(
        currency: Currency,
        standalone_dec: Decimal,
        fixed_dec: Decimal,
        pref_dec: Decimal,
        shares_dec: Decimal,
        own_dec: Decimal,
        sub_curr_dec: Decimal,
        donation_dec: Decimal,
        cash_div_dec: Decimal,
        unpaid_dec: Decimal,
        thresh_dec: Decimal,
        m_scale: u32,
        s_scale: u32,
    ) -> Self {
        let m_factor = pow10_bigint(m_scale);
        let s_factor = pow10_bigint(s_scale);
        let standalone = decimal_to_bigint_scaled(standalone_dec, m_scale);
        let fixed = decimal_to_bigint_scaled(fixed_dec, m_scale);
        let pref = decimal_to_bigint_scaled(pref_dec, m_scale);
        let shares = decimal_to_bigint_scaled(shares_dec, s_scale);
        let (own_n, own_d) = decimal_ratio_bigint(own_dec);
        let sub_curr = decimal_to_bigint_scaled(sub_curr_dec, m_scale);
        let donation = decimal_to_bigint_scaled(donation_dec, m_scale);
        let cash_div = decimal_to_bigint_scaled(cash_div_dec, m_scale);
        let unpaid = decimal_to_bigint_scaled(unpaid_dec, m_scale);
        let (th_n, th_d) = decimal_ratio_bigint(thresh_dec);

        let total_booked = &cash_div + &unpaid;
        let round_trip = if donation <= cash_div {
            donation
        } else {
            cash_div.clone()
        };
        let net_cash = &cash_div - &round_trip;

        let sub_share_num = &sub_curr * &own_n;
        let (prior_draw_num, concealed_loss_num) = if sub_share_num.is_negative() {
            (&net_cash * &own_d, -&sub_share_num)
        } else {
            (&net_cash * &own_d - &sub_share_num, BigInt::zero())
        };

        let rep_ebit = &standalone + &total_booked;
        let rep_common = &rep_ebit - &fixed - &pref;

        let true_ebit_num = &standalone * &own_d + &sub_share_num;
        let true_common_num = &true_ebit_num - (&fixed + &pref) * &own_d;
        let over_num = &total_booked * &own_d - &sub_share_num;

        let has_fixed_charges = !fixed.is_zero();
        let (reported_fixed_charge_coverage, true_fixed_charge_coverage, rep_pass, true_pass) =
            if has_fixed_charges {
                let rcov = ExactRational::new_reduced(rep_ebit.clone(), fixed.clone());
                let tcov = ExactRational::new_reduced(true_ebit_num.clone(), &fixed * &own_d);
                let rp = &rep_ebit * &th_d >= &fixed * &th_n;
                let tp = &true_ebit_num * &th_d >= &fixed * &own_d * &th_n;
                (Some(rcov), Some(tcov), rp, tp)
            } else {
                (
                    None,
                    None,
                    !rep_ebit.is_negative(),
                    !true_ebit_num.is_negative(),
                )
            };

        Self::build_bigint_audit(
            currency,
            m_factor,
            &s_factor,
            &own_d,
            &shares,
            total_booked,
            &round_trip,
            net_cash,
            &unpaid,
            sub_share_num,
            &prior_draw_num,
            &concealed_loss_num,
            rep_ebit,
            &rep_common,
            true_ebit_num,
            &true_common_num,
            &over_num,
            reported_fixed_charge_coverage,
            true_fixed_charge_coverage,
            has_fixed_charges,
            rep_pass,
            true_pass,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build_bigint_audit(
        currency: Currency,
        m_factor: BigInt,
        s_factor: &BigInt,
        own_d: &BigInt,
        shares: &BigInt,
        total_booked: BigInt,
        round_trip: &BigInt,
        net_cash: BigInt,
        unpaid: &BigInt,
        sub_share_num: BigInt,
        prior_draw_num: &BigInt,
        concealed_loss_num: &BigInt,
        rep_ebit: BigInt,
        rep_common: &BigInt,
        true_ebit_num: BigInt,
        true_common_num: &BigInt,
        over_num: &BigInt,
        reported_fixed_charge_coverage: Option<ExactRational>,
        true_fixed_charge_coverage: Option<ExactRational>,
        has_fixed_charges: bool,
        rep_pass: bool,
        true_pass: bool,
    ) -> Self {
        let own_m_den = own_d * &m_factor;
        let eps_m_den = shares * &m_factor;
        let eps_own_m_den = own_d * shares * &m_factor;

        Self {
            currency,
            total_booked_sub_dividends: ExactRational::new_reduced(total_booked, m_factor.clone()),
            round_trip_laundered_component: ExactRational::new_reduced(
                round_trip.clone(),
                m_factor.clone(),
            ),
            net_cash_dividends_ex_round_trip: ExactRational::new_reduced(
                net_cash,
                m_factor.clone(),
            ),
            parent_share_of_sub_current_earnings: ExactRational::new_reduced(
                sub_share_num,
                own_m_den.clone(),
            ),
            prior_surplus_draw_component: ExactRational::new_reduced(
                prior_draw_num.clone(),
                own_m_den.clone(),
            ),
            concealed_sub_loss_component: ExactRational::new_reduced(
                concealed_loss_num.clone(),
                own_m_den.clone(),
            ),
            parent_reported_ebit: ExactRational::new_reduced(rep_ebit, m_factor.clone()),
            parent_reported_common_earnings: ExactRational::new_reduced(
                rep_common.clone(),
                m_factor,
            ),
            consolidated_true_ebit: ExactRational::new_reduced(true_ebit_num, own_m_den.clone()),
            consolidated_true_common_earnings: ExactRational::new_reduced(
                true_common_num.clone(),
                own_m_den.clone(),
            ),
            total_earnings_overstatement: ExactRational::new_reduced(over_num.clone(), own_m_den),
            reported_eps: ExactRational::new_reduced(rep_common * s_factor, eps_m_den),
            consolidated_true_eps: ExactRational::new_reduced(
                true_common_num * s_factor,
                eps_own_m_den.clone(),
            ),
            overstatement_per_share: ExactRational::new_reduced(over_num * s_factor, eps_own_m_den),
            reported_fixed_charge_coverage,
            true_fixed_charge_coverage,
            round_trip_laundering_detected: round_trip.is_positive(),
            unpaid_dividend_booking_detected: unpaid.is_positive(),
            prior_surplus_stripping_detected: prior_draw_num.is_positive(),
            concealed_sub_loss_detected: concealed_loss_num.is_positive(),
            parent_overstates_current_earnings: over_num.is_positive(),
            reported_passes_legal_threshold: rep_pass,
            true_passes_legal_threshold: true_pass,
            coverage_threshold_manufactured: has_fixed_charges && rep_pass && !true_pass,
            masked_consolidated_deficit: !rep_common.is_negative() && true_common_num.is_negative(),
        }
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn total_booked_sub_dividends_ratio_string(&self) -> String {
        self.total_booked_sub_dividends.to_ratio_string()
    }

    #[must_use]
    pub fn round_trip_laundered_component_ratio_string(&self) -> String {
        self.round_trip_laundered_component.to_ratio_string()
    }

    #[must_use]
    pub fn net_cash_dividends_ex_round_trip_ratio_string(&self) -> String {
        self.net_cash_dividends_ex_round_trip.to_ratio_string()
    }

    #[must_use]
    pub fn parent_share_of_sub_current_earnings_ratio_string(&self) -> String {
        self.parent_share_of_sub_current_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn prior_surplus_draw_component_ratio_string(&self) -> String {
        self.prior_surplus_draw_component.to_ratio_string()
    }

    #[must_use]
    pub fn concealed_sub_loss_component_ratio_string(&self) -> String {
        self.concealed_sub_loss_component.to_ratio_string()
    }

    #[must_use]
    pub fn parent_reported_ebit_ratio_string(&self) -> String {
        self.parent_reported_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn parent_reported_common_earnings_ratio_string(&self) -> String {
        self.parent_reported_common_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_ebit_ratio_string(&self) -> String {
        self.consolidated_true_ebit.to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_common_earnings_ratio_string(&self) -> String {
        self.consolidated_true_common_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_earnings_overstatement_ratio_string(&self) -> String {
        self.total_earnings_overstatement.to_ratio_string()
    }

    #[must_use]
    pub fn reported_eps_ratio_string(&self) -> String {
        self.reported_eps.to_ratio_string()
    }

    #[must_use]
    pub fn consolidated_true_eps_ratio_string(&self) -> String {
        self.consolidated_true_eps.to_ratio_string()
    }

    #[must_use]
    pub fn overstatement_per_share_ratio_string(&self) -> String {
        self.overstatement_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn reported_fixed_charge_coverage_ratio_string(&self) -> Option<String> {
        self.reported_fixed_charge_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn true_fixed_charge_coverage_ratio_string(&self) -> Option<String> {
        self.true_fixed_charge_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn round_trip_laundering_detected(&self) -> bool {
        self.round_trip_laundering_detected
    }

    #[must_use]
    pub const fn unpaid_dividend_booking_detected(&self) -> bool {
        self.unpaid_dividend_booking_detected
    }

    #[must_use]
    pub const fn prior_surplus_stripping_detected(&self) -> bool {
        self.prior_surplus_stripping_detected
    }

    #[must_use]
    pub const fn concealed_sub_loss_detected(&self) -> bool {
        self.concealed_sub_loss_detected
    }

    #[must_use]
    pub const fn parent_overstates_current_earnings(&self) -> bool {
        self.parent_overstates_current_earnings
    }

    #[must_use]
    pub const fn reported_passes_legal_threshold(&self) -> bool {
        self.reported_passes_legal_threshold
    }

    #[must_use]
    pub const fn true_passes_legal_threshold(&self) -> bool {
        self.true_passes_legal_threshold
    }

    #[must_use]
    pub const fn coverage_threshold_manufactured(&self) -> bool {
        self.coverage_threshold_manufactured
    }

    #[must_use]
    pub const fn masked_consolidated_deficit(&self) -> bool {
        self.masked_consolidated_deficit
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
    fn western_pacific_and_wabash_ann_arbor_cases() {
        let wp = CircularDividendArtificeInput {
            parent_standalone_ebit: usd(Decimal::ZERO),
            parent_fixed_charges: usd_nn(Decimal::ZERO),
            parent_preferred_dividends: usd_nn(Decimal::new(2_079_000, 0)),
            parent_common_shares: shares(Decimal::new(475_000, 0)),
            ownership_fraction: Decimal::ONE,
            subsidiary_current_earnings: usd(Decimal::new(2_450_000, 0)),
            parent_surplus_donation_to_sub: usd_nn(Decimal::new(1_500_000, 0)),
            cash_dividends_paid_by_sub: usd_nn(Decimal::new(4_450_000, 0)),
            unpaid_declared_dividends_booked: usd_nn(Decimal::ZERO),
            coverage_threshold: Decimal::new(15, 1),
        };
        let out = CircularDividendArtificeAudit::try_new(&wp).expect("Western Pacific");
        assert_eq!(out.round_trip_laundered_component_ratio_string(), "1500000");
        assert_eq!(out.prior_surplus_draw_component_ratio_string(), "500000");
        assert_eq!(out.total_earnings_overstatement_ratio_string(), "2000000");
        assert!(out.round_trip_laundering_detected());
        assert!(out.prior_surplus_stripping_detected());
        assert!(out.parent_overstates_current_earnings());

        let wabash = CircularDividendArtificeInput {
            parent_standalone_ebit: usd(Decimal::new(6_500_000, 0)),
            parent_fixed_charges: usd_nn(Decimal::new(5_000_000, 0)),
            parent_preferred_dividends: usd_nn(Decimal::ZERO),
            parent_common_shares: shares(Decimal::new(1_000_000, 0)),
            ownership_fraction: Decimal::new(99, 2),
            subsidiary_current_earnings: usd(Decimal::new(100_000, 0)),
            parent_surplus_donation_to_sub: usd_nn(Decimal::ZERO),
            cash_dividends_paid_by_sub: usd_nn(Decimal::ZERO),
            unpaid_declared_dividends_booked: usd_nn(Decimal::new(1_073_455, 0)),
            coverage_threshold: Decimal::new(15, 1),
        };
        let out_w = CircularDividendArtificeAudit::try_new(&wabash).expect("Wabash");
        assert!(out_w.unpaid_dividend_booking_detected());
        assert!(out_w.reported_passes_legal_threshold());
        assert!(!out_w.true_passes_legal_threshold());
        assert!(out_w.coverage_threshold_manufactured());

        // Fallback parity on Wabash.
        let fb = CircularDividendArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::new(6_500_000, 0),
            Decimal::new(5_000_000, 0),
            Decimal::ZERO,
            Decimal::new(1_000_000, 0),
            Decimal::new(99, 2),
            Decimal::new(100_000, 0),
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::new(1_073_455, 0),
            Decimal::new(15, 1),
            0,
            0,
        );
        assert_eq!(out_w, fb);
    }

    #[test]
    fn loss_without_dividends_and_unlevered_boundary_parity() {
        let input = CircularDividendArtificeInput {
            parent_standalone_ebit: usd(Decimal::ZERO),
            parent_fixed_charges: usd_nn(Decimal::ZERO),
            parent_preferred_dividends: usd_nn(Decimal::ZERO),
            parent_common_shares: shares(Decimal::new(100, 0)),
            ownership_fraction: Decimal::ONE,
            subsidiary_current_earnings: usd(Decimal::new(-100, 0)),
            parent_surplus_donation_to_sub: usd_nn(Decimal::ZERO),
            cash_dividends_paid_by_sub: usd_nn(Decimal::ZERO),
            unpaid_declared_dividends_booked: usd_nn(Decimal::ZERO),
            coverage_threshold: Decimal::new(15, 1),
        };
        let out = CircularDividendArtificeAudit::try_new(&input).expect("unlevered sub loss");
        let fb = CircularDividendArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::new(100, 0),
            Decimal::ONE,
            Decimal::new(-100, 0),
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::new(15, 1),
            0,
            0,
        );
        assert_eq!(out, fb);
        assert_eq!(out.prior_surplus_draw_component_ratio_string(), "0");
        assert_eq!(out.concealed_sub_loss_component_ratio_string(), "100");
        assert_eq!(out.total_earnings_overstatement_ratio_string(), "100");
        assert!(!out.prior_surplus_stripping_detected());
        assert!(out.concealed_sub_loss_detected());
        assert!(out.parent_overstates_current_earnings());
        assert!(out.reported_fixed_charge_coverage_ratio_string().is_none());
        assert!(out.true_fixed_charge_coverage_ratio_string().is_none());
        assert!(!out.coverage_threshold_manufactured());
        assert!(out.masked_consolidated_deficit());
    }

    #[test]
    fn mixed_scale_overflow_triggers_bigint_fallback_automatically() {
        let huge = Decimal::new(1_000_000_000_000, 0);
        let tiny = Decimal::new(1, 28);
        assert_eq!(
            CircularDividendArtificeAudit::try_kernel_fast_path(
                Currency::USD,
                huge,
                Decimal::ZERO,
                Decimal::ZERO,
                Decimal::new(100, 0),
                Decimal::ONE,
                tiny,
                Decimal::ZERO,
                tiny,
                Decimal::ZERO,
                Decimal::new(15, 1),
                28,
                0,
            ),
            Ok(None),
            "mixed 10^12 / 10^-28 monetary scales must overflow kernel fast path"
        );
        let input = CircularDividendArtificeInput {
            parent_standalone_ebit: usd(huge),
            parent_fixed_charges: usd_nn(Decimal::ZERO),
            parent_preferred_dividends: usd_nn(Decimal::ZERO),
            parent_common_shares: shares(Decimal::new(100, 0)),
            ownership_fraction: Decimal::ONE,
            subsidiary_current_earnings: usd(tiny),
            parent_surplus_donation_to_sub: usd_nn(Decimal::ZERO),
            cash_dividends_paid_by_sub: usd_nn(tiny),
            unpaid_declared_dividends_booked: usd_nn(Decimal::ZERO),
            coverage_threshold: Decimal::new(15, 1),
        };
        let audit = CircularDividendArtificeAudit::try_new(&input).expect("BigInt fallback");
        let fb = CircularDividendArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            huge,
            Decimal::ZERO,
            Decimal::ZERO,
            Decimal::new(100, 0),
            Decimal::ONE,
            tiny,
            Decimal::ZERO,
            tiny,
            Decimal::ZERO,
            Decimal::new(15, 1),
            28,
            0,
        );
        assert_eq!(audit, fb);
        assert_eq!(audit.total_earnings_overstatement_ratio_string(), "0");
    }

    #[test]
    fn json_rejects_lossy_decimals_and_checks_validation_precedence() {
        let bad = serde_json::json!({
            "parent_standalone_ebit": {"amount": "100", "currency": "USD"},
            "parent_fixed_charges": {"amount": "10", "currency": "USD"},
            "parent_preferred_dividends": {"amount": "0", "currency": "USD"},
            "parent_common_shares": "10",
            "ownership_fraction": "0.123456789012345678901234567890123",
            "subsidiary_current_earnings": {"amount": "10", "currency": "USD"},
            "parent_surplus_donation_to_sub": {"amount": "0", "currency": "USD"},
            "cash_dividends_paid_by_sub": {"amount": "0", "currency": "USD"},
            "unpaid_declared_dividends_booked": {"amount": "0", "currency": "USD"},
            "coverage_threshold": "1.5"
        });
        assert!(serde_json::from_value::<CircularDividendArtificeInput>(bad).is_err());

        let zero_shares_and_bad_own = CircularDividendArtificeInput {
            parent_standalone_ebit: usd(Decimal::new(100, 0)),
            parent_fixed_charges: usd_nn(Decimal::new(10, 0)),
            parent_preferred_dividends: usd_nn(Decimal::ZERO),
            parent_common_shares: shares(Decimal::ZERO),
            ownership_fraction: Decimal::new(2, 0),
            subsidiary_current_earnings: usd(Decimal::new(10, 0)),
            parent_surplus_donation_to_sub: usd_nn(Decimal::ZERO),
            cash_dividends_paid_by_sub: usd_nn(Decimal::ZERO),
            unpaid_declared_dividends_booked: usd_nn(Decimal::ZERO),
            coverage_threshold: Decimal::ZERO,
        };
        assert_eq!(
            CircularDividendArtificeAudit::try_new(&zero_shares_and_bad_own),
            Err(InvalidCircularDividendArtificeAudit::ZeroCommonShares)
        );
    }

    proptest! {
        #[test]
        fn proptest_western_pacific_round_trip_invariance_and_fallback_parity(
            standalone in -500_000i64..=500_000i64,
            fixed in 0i64..=200_000i64,
            pref in 0i64..=100_000i64,
            sh in 1i64..=100_000i64,
            own_bps in 1i64..=10_000i64,
            sub_curr in -200_000i64..=200_000i64,
            cash_base in 0i64..=200_000i64,
            unpaid in 0i64..=100_000i64,
            delta in 1i64..=100_000i64,
        ) {
            let i1 = CircularDividendArtificeInput {
                parent_standalone_ebit: usd(Decimal::new(standalone, 2)),
                parent_fixed_charges: usd_nn(Decimal::new(fixed, 2)),
                parent_preferred_dividends: usd_nn(Decimal::new(pref, 2)),
                parent_common_shares: shares(Decimal::new(sh, 1)),
                ownership_fraction: Decimal::new(own_bps, 4),
                subsidiary_current_earnings: usd(Decimal::new(sub_curr, 2)),
                parent_surplus_donation_to_sub: usd_nn(Decimal::ZERO),
                cash_dividends_paid_by_sub: usd_nn(Decimal::new(cash_base, 2)),
                unpaid_declared_dividends_booked: usd_nn(Decimal::new(unpaid, 2)),
                coverage_threshold: Decimal::new(15, 1),
            };
            let i2 = CircularDividendArtificeInput {
                parent_surplus_donation_to_sub: usd_nn(Decimal::new(delta, 2)),
                cash_dividends_paid_by_sub: usd_nn(Decimal::new(cash_base + delta, 2)),
                ..i1.clone()
            };
            let a1 = CircularDividendArtificeAudit::try_new(&i1).expect("a1");
            let a2 = CircularDividendArtificeAudit::try_new(&i2).expect("a2");
            let m_scale = 2u32;
            let s_scale = 1u32;
            let fast2 = CircularDividendArtificeAudit::try_kernel_fast_path(
                Currency::USD,
                canonical_decimal(Decimal::new(standalone, 2)),
                canonical_decimal(Decimal::new(fixed, 2)),
                canonical_decimal(Decimal::new(pref, 2)),
                canonical_decimal(Decimal::new(sh, 1)),
                canonical_decimal(Decimal::new(own_bps, 4)),
                canonical_decimal(Decimal::new(sub_curr, 2)),
                canonical_decimal(Decimal::new(delta, 2)),
                canonical_decimal(Decimal::new(cash_base + delta, 2)),
                canonical_decimal(Decimal::new(unpaid, 2)),
                canonical_decimal(Decimal::new(15, 1)),
                m_scale,
                s_scale,
            )
            .expect("fast2 ok")
            .expect("bounded proptest input fits kernel fast path");
            let fb2 = CircularDividendArtificeAudit::evaluate_bigint_fallback(
                Currency::USD,
                canonical_decimal(Decimal::new(standalone, 2)),
                canonical_decimal(Decimal::new(fixed, 2)),
                canonical_decimal(Decimal::new(pref, 2)),
                canonical_decimal(Decimal::new(sh, 1)),
                canonical_decimal(Decimal::new(own_bps, 4)),
                canonical_decimal(Decimal::new(sub_curr, 2)),
                canonical_decimal(Decimal::new(delta, 2)),
                canonical_decimal(Decimal::new(cash_base + delta, 2)),
                canonical_decimal(Decimal::new(unpaid, 2)),
                canonical_decimal(Decimal::new(15, 1)),
                m_scale,
                s_scale,
            );
            prop_assert_eq!(&a2, &fast2);
            prop_assert_eq!(&fast2, &fb2);
            prop_assert_eq!(
                a1.consolidated_true_ebit_ratio_string(),
                a2.consolidated_true_ebit_ratio_string()
            );
            prop_assert_eq!(
                a1.consolidated_true_common_earnings_ratio_string(),
                a2.consolidated_true_common_earnings_ratio_string()
            );
            prop_assert_eq!(
                a1.consolidated_true_eps_ratio_string(),
                a2.consolidated_true_eps_ratio_string()
            );
            prop_assert_eq!(
                a1.true_fixed_charge_coverage_ratio_string(),
                a2.true_fixed_charge_coverage_ratio_string()
            );
            prop_assert_eq!(
                a1.prior_surplus_draw_component_ratio_string(),
                a2.prior_surplus_draw_component_ratio_string()
            );
            prop_assert!(a2.round_trip_laundering_detected());
        }
    }
}

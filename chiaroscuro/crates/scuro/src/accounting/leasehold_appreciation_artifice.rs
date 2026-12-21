//! Leasehold appreciation income-padding artifice, reverse appraisal
//! amortization paradox, and par stock-dividend absorption audit (Graham and
//! Dodd, *Security Analysis*, Ch. 33, pp. 438-441: United Cigar Stores Co. of
//! America, 1924-1927).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::leasehold_appreciation_artifice::{
    KernelLeaseholdAppreciationAudit, KernelLeaseholdAppreciationInput,
    LeaseholdAppreciationKernelError, evaluate_leasehold_appreciation_artifice,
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

fn scaled_u128_to_exact(value: u128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(scale))
}

fn scaled_i128_to_exact(value: i128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(scale))
}

fn scaled_rat_u128_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn scaled_rat_i128_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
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

fn kernel_eps_u128_to_exact(value: RationalU128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// Input specification for a Ch. 33 leasehold appreciation artifice audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeaseholdAppreciationArtificeInput {
    /// Common shares outstanding prior to the stock dividend (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub opening_common_shares: ShareQuantity,
    /// Common shares issued as a par stock dividend absorbing leasehold surplus.
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub stock_dividend_shares: ShareQuantity,
    /// Net earnings reported to common stockholders (including leasehold appreciation).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_earnings: Money,
    /// Leasehold appraisal appreciation credited directly to current reported earnings.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub leasehold_appreciation_credited_to_income: NonNegativeMoney,
    /// Aggregate par value of common stock issued as stock dividends.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_dividend_par_capitalized: NonNegativeMoney,
    /// Original historical cost basis of the leaseholds.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub historical_leasehold_cost: NonNegativeMoney,
    /// Appraised leasehold valuation (`>= historical_leasehold_cost`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub appraised_leasehold_value: NonNegativeMoney,
    /// Cumulative leasehold appreciation already booked in prior periods.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub prior_booked_appreciation: NonNegativeMoney,
    /// Actual leasehold amortization charged against current operating income.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub actual_leasehold_amortization_charged: NonNegativeMoney,
    /// Remaining contractual lease life in years (`> 0`).
    pub remaining_lease_years: u64,
}

/// Typed validation errors for [`LeaseholdAppreciationArtificeAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidLeaseholdAppreciationArtificeAudit {
    /// Monetary amounts used inconsistent currencies.
    CurrencyMismatch {
        /// Currency established by `reported_earnings`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// Opening common share count was zero.
    ZeroOpeningCommonShares,
    /// Remaining lease life was zero.
    ZeroRemainingLeaseYears,
    /// Appraised leasehold value was below historical cost.
    AppraisedValueBelowCost,
    /// Cumulative booked appreciation exceeded the appraisal write-up above historical cost.
    BookedExceedsAppraisalWriteup,
}

impl fmt::Display for InvalidLeaseholdAppreciationArtificeAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroOpeningCommonShares => {
                write!(f, "opening common share count must be strictly positive")
            }
            Self::ZeroRemainingLeaseYears => {
                write!(f, "remaining lease life must be strictly positive")
            }
            Self::AppraisedValueBelowCost => {
                write!(
                    f,
                    "appraised leasehold value cannot be below historical leasehold cost"
                )
            }
            Self::BookedExceedsAppraisalWriteup => {
                write!(
                    f,
                    "cumulative booked leasehold appreciation cannot exceed appraisal write-up above historical cost"
                )
            }
        }
    }
}

impl std::error::Error for InvalidLeaseholdAppreciationArtificeAudit {}

/// Verified Ch. 33 leasehold appreciation artifice and reverse appraisal
/// amortization audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeaseholdAppreciationArtificeAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_common_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    appraisal_writeup_above_cost: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unbooked_appraisal_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    appraisal_absorption_discrepancy: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    required_appraisal_amortization: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    omitted_appraisal_amortization: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cost_basis_corrected_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    appraisal_amortized_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_appraisal_consistent_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cost_basis_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pre_dividend_cost_basis_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    appraisal_amortized_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_overstatement_per_share: ExactRational,
    leasehold_appreciation_padded: bool,
    appraisal_amortization_undercharged: bool,
    reverse_sign_paradox_active: bool,
    unexplained_stock_dividend_gap_detected: bool,
    masked_cost_basis_loss: bool,
    masked_appraisal_basis_loss: bool,
}

impl LeaseholdAppreciationArtificeAudit {
    /// Evaluates a Ch. 33 leasehold appreciation artifice audit using the
    /// verified `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidLeaseholdAppreciationArtificeAudit`] on currency
    /// mismatch, zero opening shares, zero remaining lease life, appraisal
    /// below cost, or cumulative booked appreciation exceeding appraised value.
    pub fn try_new(
        input: &LeaseholdAppreciationArtificeInput,
    ) -> Result<Self, InvalidLeaseholdAppreciationArtificeAudit> {
        let currency = input.reported_earnings.currency();
        for actual in [
            input.leasehold_appreciation_credited_to_income.currency(),
            input.stock_dividend_par_capitalized.currency(),
            input.historical_leasehold_cost.currency(),
            input.appraised_leasehold_value.currency(),
            input.prior_booked_appreciation.currency(),
            input.actual_leasehold_amortization_charged.currency(),
        ] {
            if actual != currency {
                return Err(
                    InvalidLeaseholdAppreciationArtificeAudit::CurrencyMismatch {
                        expected: currency,
                        actual,
                    },
                );
            }
        }
        if input.opening_common_shares.amount().is_zero() {
            return Err(InvalidLeaseholdAppreciationArtificeAudit::ZeroOpeningCommonShares);
        }
        if input.remaining_lease_years == 0 {
            return Err(InvalidLeaseholdAppreciationArtificeAudit::ZeroRemainingLeaseYears);
        }

        let open_sh_dec = canonical_decimal(input.opening_common_shares.amount());
        let div_sh_dec = canonical_decimal(input.stock_dividend_shares.amount());
        let s_scale = open_sh_dec.scale().max(div_sh_dec.scale());

        let rep_dec = canonical_decimal(input.reported_earnings.amount());
        let app_inc_dec =
            canonical_decimal(input.leasehold_appreciation_credited_to_income.amount());
        let par_cap_dec = canonical_decimal(input.stock_dividend_par_capitalized.amount());
        let cost_dec = canonical_decimal(input.historical_leasehold_cost.amount());
        let app_val_dec = canonical_decimal(input.appraised_leasehold_value.amount());
        let prior_dec = canonical_decimal(input.prior_booked_appreciation.amount());
        let amort_dec = canonical_decimal(input.actual_leasehold_amortization_charged.amount());

        let m_scale = rep_dec
            .scale()
            .max(app_inc_dec.scale())
            .max(par_cap_dec.scale())
            .max(cost_dec.scale())
            .max(app_val_dec.scale())
            .max(prior_dec.scale())
            .max(amort_dec.scale());

        if let Some(audit) = Self::try_kernel_fast_path(
            currency,
            open_sh_dec,
            div_sh_dec,
            rep_dec,
            app_inc_dec,
            par_cap_dec,
            cost_dec,
            app_val_dec,
            prior_dec,
            amort_dec,
            input.remaining_lease_years,
            m_scale,
            s_scale,
        )? {
            return Ok(audit);
        }

        Self::evaluate_bigint_fallback(
            currency,
            open_sh_dec,
            div_sh_dec,
            rep_dec,
            app_inc_dec,
            par_cap_dec,
            cost_dec,
            app_val_dec,
            prior_dec,
            amort_dec,
            input.remaining_lease_years,
            m_scale,
            s_scale,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_kernel_fast_path(
        currency: Currency,
        open_sh_dec: Decimal,
        div_sh_dec: Decimal,
        rep_dec: Decimal,
        app_inc_dec: Decimal,
        par_cap_dec: Decimal,
        cost_dec: Decimal,
        app_val_dec: Decimal,
        prior_dec: Decimal,
        amort_dec: Decimal,
        remaining_lease_years: u64,
        m_scale: u32,
        s_scale: u32,
    ) -> Result<Option<Self>, InvalidLeaseholdAppreciationArtificeAudit> {
        let Some(open_sh) = decimal_to_scaled_u128(open_sh_dec, s_scale) else {
            return Ok(None);
        };
        let Some(div_sh) = decimal_to_scaled_u128(div_sh_dec, s_scale) else {
            return Ok(None);
        };
        let Some(rep) = decimal_to_scaled_i128(rep_dec, m_scale) else {
            return Ok(None);
        };
        let Some(app_inc) = decimal_to_scaled_u128(app_inc_dec, m_scale) else {
            return Ok(None);
        };
        let Some(par_cap) = decimal_to_scaled_u128(par_cap_dec, m_scale) else {
            return Ok(None);
        };
        let Some(cost) = decimal_to_scaled_u128(cost_dec, m_scale) else {
            return Ok(None);
        };
        let Some(app_val) = decimal_to_scaled_u128(app_val_dec, m_scale) else {
            return Ok(None);
        };
        let Some(prior) = decimal_to_scaled_u128(prior_dec, m_scale) else {
            return Ok(None);
        };
        let Some(amort) = decimal_to_scaled_u128(amort_dec, m_scale) else {
            return Ok(None);
        };

        let kernel_input = KernelLeaseholdAppreciationInput {
            opening_common_shares: open_sh,
            stock_dividend_shares: div_sh,
            reported_earnings: rep,
            leasehold_appreciation_credited_to_income: app_inc,
            stock_dividend_par_capitalized: par_cap,
            historical_leasehold_cost: cost,
            appraised_leasehold_value: app_val,
            prior_booked_appreciation: prior,
            actual_leasehold_amortization_charged: amort,
            remaining_lease_years: u128::from(remaining_lease_years),
        };

        match evaluate_leasehold_appreciation_artifice(kernel_input) {
            Ok(out) => Ok(Some(Self::from_kernel_output(
                currency, &out, m_scale, s_scale,
            ))),
            Err(LeaseholdAppreciationKernelError::ZeroOpeningCommonShares) => {
                Err(InvalidLeaseholdAppreciationArtificeAudit::ZeroOpeningCommonShares)
            }
            Err(LeaseholdAppreciationKernelError::ZeroRemainingLeaseYears) => {
                Err(InvalidLeaseholdAppreciationArtificeAudit::ZeroRemainingLeaseYears)
            }
            Err(LeaseholdAppreciationKernelError::AppraisedValueBelowCost) => {
                Err(InvalidLeaseholdAppreciationArtificeAudit::AppraisedValueBelowCost)
            }
            Err(LeaseholdAppreciationKernelError::BookedExceedsAppraisalWriteup) => {
                Err(InvalidLeaseholdAppreciationArtificeAudit::BookedExceedsAppraisalWriteup)
            }
            Err(LeaseholdAppreciationKernelError::Overflow) => Ok(None),
        }
    }

    fn from_kernel_output(
        currency: Currency,
        out: &KernelLeaseholdAppreciationAudit,
        m_scale: u32,
        s_scale: u32,
    ) -> Self {
        Self {
            currency,
            ending_common_shares: scaled_u128_to_exact(out.ending_common_shares, s_scale),
            appraisal_writeup_above_cost: scaled_u128_to_exact(
                out.appraisal_writeup_above_cost,
                m_scale,
            ),
            unbooked_appraisal_balance: scaled_u128_to_exact(
                out.unbooked_appraisal_balance,
                m_scale,
            ),
            appraisal_absorption_discrepancy: scaled_i128_to_exact(
                out.appraisal_absorption_discrepancy,
                m_scale,
            ),
            required_appraisal_amortization: scaled_rat_u128_to_exact(
                out.required_appraisal_amortization,
                m_scale,
            ),
            omitted_appraisal_amortization: scaled_rat_u128_to_exact(
                out.omitted_appraisal_amortization,
                m_scale,
            ),
            cost_basis_corrected_earnings: scaled_i128_to_exact(
                out.cost_basis_corrected_earnings,
                m_scale,
            ),
            appraisal_amortized_earnings: scaled_rat_i128_to_exact(
                out.appraisal_amortized_earnings,
                m_scale,
            ),
            total_appraisal_consistent_overstatement: scaled_rat_u128_to_exact(
                out.total_appraisal_consistent_overstatement,
                m_scale,
            ),
            reported_eps: kernel_eps_i128_to_exact(out.reported_eps, m_scale, s_scale),
            cost_basis_eps: kernel_eps_i128_to_exact(out.cost_basis_eps, m_scale, s_scale),
            pre_dividend_cost_basis_eps: kernel_eps_i128_to_exact(
                out.pre_dividend_cost_basis_eps,
                m_scale,
                s_scale,
            ),
            appraisal_amortized_eps: kernel_eps_i128_to_exact(
                out.appraisal_amortized_eps,
                m_scale,
                s_scale,
            ),
            total_overstatement_per_share: kernel_eps_u128_to_exact(
                out.total_overstatement_per_share,
                m_scale,
                s_scale,
            ),
            leasehold_appreciation_padded: out.leasehold_appreciation_padded,
            appraisal_amortization_undercharged: out.appraisal_amortization_undercharged,
            reverse_sign_paradox_active: out.reverse_sign_paradox_active,
            unexplained_stock_dividend_gap_detected: out.unexplained_stock_dividend_gap_detected,
            masked_cost_basis_loss: out.masked_cost_basis_loss,
            masked_appraisal_basis_loss: out.masked_appraisal_basis_loss,
        }
    }

    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn evaluate_bigint_fallback(
        currency: Currency,
        open_sh_dec: Decimal,
        div_sh_dec: Decimal,
        rep_dec: Decimal,
        app_inc_dec: Decimal,
        par_cap_dec: Decimal,
        cost_dec: Decimal,
        app_val_dec: Decimal,
        prior_dec: Decimal,
        amort_dec: Decimal,
        remaining_lease_years: u64,
        m_scale: u32,
        s_scale: u32,
    ) -> Result<Self, InvalidLeaseholdAppreciationArtificeAudit> {
        let open_sh = decimal_to_bigint_scaled(open_sh_dec, s_scale);
        let div_sh = decimal_to_bigint_scaled(div_sh_dec, s_scale);
        let rep = decimal_to_bigint_scaled(rep_dec, m_scale);
        let app_inc = decimal_to_bigint_scaled(app_inc_dec, m_scale);
        let par_cap = decimal_to_bigint_scaled(par_cap_dec, m_scale);
        let cost = decimal_to_bigint_scaled(cost_dec, m_scale);
        let app_val = decimal_to_bigint_scaled(app_val_dec, m_scale);
        let prior = decimal_to_bigint_scaled(prior_dec, m_scale);
        let amort = decimal_to_bigint_scaled(amort_dec, m_scale);

        if app_val < cost {
            return Err(InvalidLeaseholdAppreciationArtificeAudit::AppraisedValueBelowCost);
        }
        let writeup = &app_val - &cost;
        let total_booked = &prior + &app_inc;
        if total_booked > writeup {
            return Err(InvalidLeaseholdAppreciationArtificeAudit::BookedExceedsAppraisalWriteup);
        }

        let m_den = pow10_bigint(m_scale);
        let s_den = pow10_bigint(s_scale);
        let years_bi = BigInt::from(remaining_lease_years);
        let end_sh = &open_sh + &div_sh;

        let unbooked = &writeup - &total_booked;
        let discrepancy = &par_cap - &app_inc;
        let cost_corr = &rep - &app_inc;

        let charged_total = &amort * &years_bi;
        let omitted_num = if app_val > charged_total {
            &app_val - &charged_total
        } else {
            BigInt::zero()
        };
        let app_earn_num = &cost_corr * &years_bi - &omitted_num;
        let tot_over_num = &app_inc * &years_bi + &omitted_num;

        let leasehold_appreciation_padded = !app_inc.is_zero();
        let appraisal_amortization_undercharged = !omitted_num.is_zero();
        let reverse_sign_paradox_active =
            leasehold_appreciation_padded && appraisal_amortization_undercharged;
        let unexplained_stock_dividend_gap_detected = par_cap != app_inc;
        let masked_cost_basis_loss = !rep.is_negative() && cost_corr.is_negative();
        let masked_appraisal_basis_loss = !rep.is_negative() && app_earn_num.is_negative();

        Ok(Self {
            currency,
            ending_common_shares: ExactRational::new_reduced(end_sh.clone(), s_den.clone()),
            appraisal_writeup_above_cost: ExactRational::new_reduced(writeup, m_den.clone()),
            unbooked_appraisal_balance: ExactRational::new_reduced(unbooked, m_den.clone()),
            appraisal_absorption_discrepancy: ExactRational::new_reduced(
                discrepancy,
                m_den.clone(),
            ),
            required_appraisal_amortization: ExactRational::new_reduced(
                app_val,
                &years_bi * &m_den,
            ),
            omitted_appraisal_amortization: ExactRational::new_reduced(
                omitted_num,
                &years_bi * &m_den,
            ),
            cost_basis_corrected_earnings: ExactRational::new_reduced(
                cost_corr.clone(),
                m_den.clone(),
            ),
            appraisal_amortized_earnings: ExactRational::new_reduced(
                app_earn_num.clone(),
                &years_bi * &m_den,
            ),
            total_appraisal_consistent_overstatement: ExactRational::new_reduced(
                tot_over_num.clone(),
                &years_bi * &m_den,
            ),
            reported_eps: ExactRational::new_reduced(rep * &s_den, &end_sh * &m_den),
            cost_basis_eps: ExactRational::new_reduced(&cost_corr * &s_den, &end_sh * &m_den),
            pre_dividend_cost_basis_eps: ExactRational::new_reduced(
                cost_corr * &s_den,
                open_sh * &m_den,
            ),
            appraisal_amortized_eps: ExactRational::new_reduced(
                app_earn_num * &s_den,
                &end_sh * &years_bi * &m_den,
            ),
            total_overstatement_per_share: ExactRational::new_reduced(
                tot_over_num * s_den,
                end_sh * years_bi * m_den,
            ),
            leasehold_appreciation_padded,
            appraisal_amortization_undercharged,
            reverse_sign_paradox_active,
            unexplained_stock_dividend_gap_detected,
            masked_cost_basis_loss,
            masked_appraisal_basis_loss,
        })
    }

    /// Reporting currency shared by all monetary inputs and outputs.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Ending common shares (`opening_common_shares + stock_dividend_shares`).
    #[must_use]
    pub fn ending_common_shares_ratio_string(&self) -> String {
        self.ending_common_shares.to_ratio_string()
    }

    /// Total appraisal write-up above historical leasehold cost.
    #[must_use]
    pub fn appraisal_writeup_above_cost_ratio_string(&self) -> String {
        self.appraisal_writeup_above_cost.to_ratio_string()
    }

    /// Unbooked leasehold appraisal reserve remaining after this period.
    #[must_use]
    pub fn unbooked_appraisal_balance_ratio_string(&self) -> String {
        self.unbooked_appraisal_balance.to_ratio_string()
    }

    /// Discrepancy between stock-dividend par capitalized and credited appreciation.
    #[must_use]
    pub fn appraisal_absorption_discrepancy_ratio_string(&self) -> String {
        self.appraisal_absorption_discrepancy.to_ratio_string()
    }

    /// Annual straight-line amortization required on the appraised leasehold value.
    #[must_use]
    pub fn required_appraisal_amortization_ratio_string(&self) -> String {
        self.required_appraisal_amortization.to_ratio_string()
    }

    /// Annual appraisal amortization omitted from the income account.
    #[must_use]
    pub fn omitted_appraisal_amortization_ratio_string(&self) -> String {
        self.omitted_appraisal_amortization.to_ratio_string()
    }

    /// Cost-basis corrected earnings excluding credited leasehold appreciation.
    #[must_use]
    pub fn cost_basis_corrected_earnings_ratio_string(&self) -> String {
        self.cost_basis_corrected_earnings.to_ratio_string()
    }

    /// Appraisal-consistent earnings after deducting omitted appraisal amortization.
    #[must_use]
    pub fn appraisal_amortized_earnings_ratio_string(&self) -> String {
        self.appraisal_amortized_earnings.to_ratio_string()
    }

    /// Combined two-layer earnings overstatement (`credited + omitted_amortization`).
    #[must_use]
    pub fn total_appraisal_consistent_overstatement_ratio_string(&self) -> String {
        self.total_appraisal_consistent_overstatement
            .to_ratio_string()
    }

    /// Reported EPS on ending common shares.
    #[must_use]
    pub fn reported_eps_ratio_string(&self) -> String {
        self.reported_eps.to_ratio_string()
    }

    /// Cost-basis corrected EPS on ending common shares.
    #[must_use]
    pub fn cost_basis_eps_ratio_string(&self) -> String {
        self.cost_basis_eps.to_ratio_string()
    }

    /// Cost-basis corrected EPS on pre-dividend opening common shares.
    #[must_use]
    pub fn pre_dividend_cost_basis_eps_ratio_string(&self) -> String {
        self.pre_dividend_cost_basis_eps.to_ratio_string()
    }

    /// Appraisal-amortized EPS on ending common shares.
    #[must_use]
    pub fn appraisal_amortized_eps_ratio_string(&self) -> String {
        self.appraisal_amortized_eps.to_ratio_string()
    }

    /// Combined two-layer overstatement per ending share.
    #[must_use]
    pub fn total_overstatement_per_share_ratio_string(&self) -> String {
        self.total_overstatement_per_share.to_ratio_string()
    }

    /// True iff leasehold appreciation was credited directly to income.
    #[must_use]
    pub const fn leasehold_appreciation_padded(&self) -> bool {
        self.leasehold_appreciation_padded
    }

    /// True iff appraisal amortization was undercharged.
    #[must_use]
    pub const fn appraisal_amortization_undercharged(&self) -> bool {
        self.appraisal_amortization_undercharged
    }

    /// True iff both layers of Graham and Dodd's Point 6 reversal are active.
    #[must_use]
    pub const fn reverse_sign_paradox_active(&self) -> bool {
        self.reverse_sign_paradox_active
    }

    /// True iff stock-dividend par capitalized differed from credited appreciation.
    #[must_use]
    pub const fn unexplained_stock_dividend_gap_detected(&self) -> bool {
        self.unexplained_stock_dividend_gap_detected
    }

    /// True iff reported earnings were non-negative while cost-basis earnings were negative.
    #[must_use]
    pub const fn masked_cost_basis_loss(&self) -> bool {
        self.masked_cost_basis_loss
    }

    /// True iff reported earnings were non-negative while appraisal-amortized earnings were negative.
    #[must_use]
    pub const fn masked_appraisal_basis_loss(&self) -> bool {
        self.masked_appraisal_basis_loss
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(n: i64) -> Money {
        Money::new(Decimal::from(n), Currency::USD)
    }

    fn nn_usd(n: u64) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(Decimal::from(n), Currency::USD)).unwrap()
    }

    fn shares(n: u64) -> ShareQuantity {
        ShareQuantity::new(Decimal::from(n)).unwrap()
    }

    #[test]
    fn united_cigar_stores_1925_reverse_sign_paradox_and_gap() {
        let input = LeaseholdAppreciationArtificeInput {
            opening_common_shares: shares(1_410_000),
            stock_dividend_shares: shares(70_500),
            reported_earnings: usd(8_813_000),
            leasehold_appreciation_credited_to_income: nn_usd(1_295_000),
            stock_dividend_par_capitalized: nn_usd(1_737_770),
            historical_leasehold_cost: nn_usd(0),
            appraised_leasehold_value: nn_usd(20_000_000),
            prior_booked_appreciation: nn_usd(1_248_000),
            actual_leasehold_amortization_charged: nn_usd(0),
            remaining_lease_years: 20,
        };

        let audit = LeaseholdAppreciationArtificeAudit::try_new(&input).expect("UCS 1925 valid");
        assert_eq!(audit.currency(), Currency::USD);
        assert!(audit.reverse_sign_paradox_active());
        assert!(audit.unexplained_stock_dividend_gap_detected());
        assert!(audit.appraisal_amortized_earnings < audit.cost_basis_corrected_earnings);
        assert!(
            audit.cost_basis_corrected_earnings
                < ExactRational::from_decimal(Decimal::from(8_813_000))
        );
        assert_eq!(
            audit.appraisal_absorption_discrepancy_ratio_string(),
            "442770"
        );
        assert_eq!(
            audit.total_appraisal_consistent_overstatement_ratio_string(),
            "2295000"
        );

        let fallback = LeaseholdAppreciationArtificeAudit::evaluate_bigint_fallback(
            Currency::USD,
            input.opening_common_shares.amount(),
            input.stock_dividend_shares.amount(),
            input.reported_earnings.amount(),
            input.leasehold_appreciation_credited_to_income.amount(),
            input.stock_dividend_par_capitalized.amount(),
            input.historical_leasehold_cost.amount(),
            input.appraised_leasehold_value.amount(),
            input.prior_booked_appreciation.amount(),
            input.actual_leasehold_amortization_charged.amount(),
            input.remaining_lease_years,
            0,
            0,
        )
        .expect("fallback matches");
        assert_eq!(audit, fallback);
    }

    #[test]
    fn json_rejects_lossy_share_and_money_decimals() {
        let lossy_shares = r#"{"opening_common_shares":"1.00000000000000000000000000001","stock_dividend_shares":"0","reported_earnings":{"amount":"100","currency":"USD"},"leasehold_appreciation_credited_to_income":{"amount":"0","currency":"USD"},"stock_dividend_par_capitalized":{"amount":"0","currency":"USD"},"historical_leasehold_cost":{"amount":"0","currency":"USD"},"appraised_leasehold_value":{"amount":"0","currency":"USD"},"prior_booked_appreciation":{"amount":"0","currency":"USD"},"actual_leasehold_amortization_charged":{"amount":"0","currency":"USD"},"remaining_lease_years":10}"#;
        assert!(serde_json::from_str::<LeaseholdAppreciationArtificeInput>(lossy_shares).is_err());
    }

    #[test]
    fn mixed_scale_overflow_triggers_bigint_fallback_automatically() {
        let huge = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("9999999999999999999999999999").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let tiny = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let input = LeaseholdAppreciationArtificeInput {
            opening_common_shares: shares(100),
            stock_dividend_shares: shares(0),
            reported_earnings: Money::new(huge.amount(), Currency::USD),
            leasehold_appreciation_credited_to_income: tiny,
            stock_dividend_par_capitalized: tiny,
            historical_leasehold_cost: nn_usd(0),
            appraised_leasehold_value: huge,
            prior_booked_appreciation: nn_usd(0),
            actual_leasehold_amortization_charged: nn_usd(0),
            remaining_lease_years: 10,
        };
        let audit = LeaseholdAppreciationArtificeAudit::try_new(&input).expect("BigInt fallback");
        assert!(audit.reverse_sign_paradox_active());
        assert!(!audit.unexplained_stock_dividend_gap_detected());
    }

    #[test]
    fn nonzero_cost_writeup_exhaustion_excess_and_fractional_scales() {
        let exact = LeaseholdAppreciationArtificeInput {
            opening_common_shares: ShareQuantity::new(Decimal::from_str_exact("2.5").unwrap())
                .unwrap(),
            stock_dividend_shares: ShareQuantity::new(Decimal::from_str_exact("0.5").unwrap())
                .unwrap(),
            reported_earnings: Money::new(Decimal::from_str_exact("12.50").unwrap(), Currency::USD),
            leasehold_appreciation_credited_to_income: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("2.00").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            stock_dividend_par_capitalized: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("2.00").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            historical_leasehold_cost: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("8.00").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            appraised_leasehold_value: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("10.00").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            prior_booked_appreciation: nn_usd(0),
            actual_leasehold_amortization_charged: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("0.50").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            remaining_lease_years: 4,
        };
        let audit = LeaseholdAppreciationArtificeAudit::try_new(&exact).expect("valid fractional");
        assert_eq!(audit.ending_common_shares_ratio_string(), "3");
        assert_eq!(audit.appraisal_writeup_above_cost_ratio_string(), "2");
        assert_eq!(audit.unbooked_appraisal_balance_ratio_string(), "0");
        // required amort = 10/4 = 5/2; actual = 1/2 => omitted = 2; cost_corr = 10.5 = 21/2;
        // appraisal_amortized = 21/2 - 2 = 17/2; eps on 3 shares = 17/6.
        assert_eq!(audit.required_appraisal_amortization_ratio_string(), "5/2");
        assert_eq!(audit.omitted_appraisal_amortization_ratio_string(), "2");
        assert_eq!(audit.cost_basis_corrected_earnings_ratio_string(), "21/2");
        assert_eq!(audit.appraisal_amortized_earnings_ratio_string(), "17/2");
        assert_eq!(audit.appraisal_amortized_eps_ratio_string(), "17/6");
        assert_eq!(audit.pre_dividend_cost_basis_eps_ratio_string(), "21/5");

        let excess = LeaseholdAppreciationArtificeInput {
            prior_booked_appreciation: NonNegativeMoney::try_from(Money::new(
                Decimal::from_str_exact("0.01").unwrap(),
                Currency::USD,
            ))
            .unwrap(),
            ..exact
        };
        assert_eq!(
            LeaseholdAppreciationArtificeAudit::try_new(&excess),
            Err(InvalidLeaseholdAppreciationArtificeAudit::BookedExceedsAppraisalWriteup)
        );
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            open_sh in 1u64..1_000_000,
            div_sh in 0u64..500_000,
            rep in -10_000_000i64..10_000_000,
            app_val in 0u64..20_000_000,
            cost_pct in 0u64..=100,
            prior_pct in 0u64..=50,
            curr_pct in 0u64..=50,
            par_cap in 0u64..10_000_000,
            amort in 0u64..2_000_000,
            years in 1u64..=50,
        ) {
            let cost = (app_val * cost_pct) / 100;
            let writeup = app_val - cost;
            let prior = (writeup * prior_pct) / 100;
            let app_inc = (writeup * curr_pct) / 100;
            let input = LeaseholdAppreciationArtificeInput {
                opening_common_shares: shares(open_sh),
                stock_dividend_shares: shares(div_sh),
                reported_earnings: usd(rep),
                leasehold_appreciation_credited_to_income: nn_usd(app_inc),
                stock_dividend_par_capitalized: nn_usd(par_cap),
                historical_leasehold_cost: nn_usd(cost),
                appraised_leasehold_value: nn_usd(app_val),
                prior_booked_appreciation: nn_usd(prior),
                actual_leasehold_amortization_charged: nn_usd(amort),
                remaining_lease_years: years,
            };
            let fast = LeaseholdAppreciationArtificeAudit::try_new(&input).unwrap();
            let slow = LeaseholdAppreciationArtificeAudit::evaluate_bigint_fallback(
                Currency::USD,
                input.opening_common_shares.amount(),
                input.stock_dividend_shares.amount(),
                input.reported_earnings.amount(),
                input.leasehold_appreciation_credited_to_income.amount(),
                input.stock_dividend_par_capitalized.amount(),
                input.historical_leasehold_cost.amount(),
                input.appraised_leasehold_value.amount(),
                input.prior_booked_appreciation.amount(),
                input.actual_leasehold_amortization_charged.amount(),
                input.remaining_lease_years,
                0,
                0,
            ).unwrap();
            prop_assert_eq!(fast, slow);
        }
    }
}

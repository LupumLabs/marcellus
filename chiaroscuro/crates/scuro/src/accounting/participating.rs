//! Participating senior security two-class dividend and earnings allocation
//! waterfall (Graham and Dodd, *Security Analysis*, Ch. 23, pp. 303-306:
//! Westinghouse Electric & Manufacturing 7% Participating Preferred, White Rock
//! Mineral Springs 5% Second Preferred, Bayuk Cigars 7% Limited Preferred).

use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::participating::{KernelParticipatingTerms, evaluate_participating_allocation};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_u128, non_negative_decimal_to_u128_rational};
use crate::{Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity};

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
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
    NonNegativeMoney::new(raw.amount, raw.currency).map_err(D::Error::custom)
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

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_rational_to_exact(value: RationalU128, decimal_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(decimal_scale),
    )
}

/// Optional per-share cap on extra participating payouts above the preferred
/// priority dividend.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ParticipatingCap {
    /// Unlimited participation alongside common (e.g., Westinghouse Electric,
    /// White Rock Mineral Springs Second Preferred).
    Unlimited,
    /// Extra participating payout per preferred share capped at
    /// `max_extra_per_preferred` (`0` models straight non-participating
    /// preferred; `$1` models Bayuk Cigars 7% + 1% preferred).
    Capped {
        max_extra_per_preferred: NonNegativeMoney,
    },
}

impl<'de> Deserialize<'de> for ParticipatingCap {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawCap {
            kind: String,
            #[serde(default, deserialize_with = "deserialize_opt_exact_non_negative_money")]
            max_extra_per_preferred: Option<NonNegativeMoney>,
        }

        let raw = RawCap::deserialize(deserializer)?;
        match raw.kind.as_str() {
            "unlimited" => {
                if raw.max_extra_per_preferred.is_some() {
                    return Err(D::Error::custom(
                        "unlimited participating cap must not specify max_extra_per_preferred",
                    ));
                }
                Ok(Self::Unlimited)
            }
            "capped" => {
                let max_extra_per_preferred = raw
                    .max_extra_per_preferred
                    .ok_or_else(|| D::Error::missing_field("max_extra_per_preferred"))?;
                Ok(Self::Capped {
                    max_extra_per_preferred,
                })
            }
            other => Err(D::Error::unknown_variant(other, &["unlimited", "capped"])),
        }
    }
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
    let opt = Option::<RawMoney>::deserialize(deserializer)?;
    opt.map(|raw| NonNegativeMoney::new(raw.amount, raw.currency).map_err(D::Error::custom))
        .transpose()
}

/// Caller-supplied contractual terms and distributable pool for
/// [`ParticipatingSeniorAllocation::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ParticipatingSeniorInput {
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub preferred_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub prior_dividend_per_preferred: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub common_catchup_per_share: NonNegativeMoney,
    /// Per-share participation weight of preferred relative to common (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub participation_ratio: Decimal,
    pub extra_cap: ParticipatingCap,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub distributable_pool: NonNegativeMoney,
}

/// Exact rational two-class allocation of a distributable pool between a
/// participating senior issue and common stock.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ParticipatingSeniorAllocation {
    currency: Currency,
    distributable_pool: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    preferred_prior_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_catchup_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    surplus_pool: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    preferred_extra_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_extra_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_preferred_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_common_payout: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    preferred_per_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_per_share: ExactRational,
    cap_binding: bool,
}

/// Why a [`ParticipatingSeniorAllocation`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidParticipatingAllocation {
    #[error("preferred shares must be strictly positive")]
    ZeroPreferredShares,
    #[error("common shares must be strictly positive")]
    ZeroCommonShares,
    #[error("participation ratio must be strictly positive")]
    NonPositiveParticipationRatio,
    #[error("participating allocation monetary inputs must share one currency")]
    CurrencyMismatch(#[from] MoneyError),
}

impl ParticipatingSeniorAllocation {
    /// Construct an exact participating senior security allocation.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::participating` and falls
    /// back to arbitrary-precision `BigInt` exact rationals if intermediate
    /// common-scale integer products exceed `u128`.
    ///
    /// # Errors
    /// Returns [`InvalidParticipatingAllocation`] on zero share counts,
    /// non-positive participation ratio, or mismatched currencies.
    pub fn try_new(
        input: &ParticipatingSeniorInput,
    ) -> Result<Self, InvalidParticipatingAllocation> {
        validate_input(input)?;
        if let Some(via_kernel) = try_allocation_via_kernel(input) {
            return Ok(via_kernel);
        }
        Ok(evaluate_allocation_exact(input))
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn distributable_pool(&self) -> NonNegativeMoney {
        self.distributable_pool
    }

    #[must_use]
    pub const fn is_cap_binding(&self) -> bool {
        self.cap_binding
    }

    #[must_use]
    pub fn preferred_prior_payout_ratio_string(&self) -> String {
        self.preferred_prior_payout.to_ratio_string()
    }

    #[must_use]
    pub fn common_catchup_payout_ratio_string(&self) -> String {
        self.common_catchup_payout.to_ratio_string()
    }

    #[must_use]
    pub fn surplus_pool_ratio_string(&self) -> String {
        self.surplus_pool.to_ratio_string()
    }

    #[must_use]
    pub fn preferred_extra_payout_ratio_string(&self) -> String {
        self.preferred_extra_payout.to_ratio_string()
    }

    #[must_use]
    pub fn common_extra_payout_ratio_string(&self) -> String {
        self.common_extra_payout.to_ratio_string()
    }

    #[must_use]
    pub fn total_preferred_payout_ratio_string(&self) -> String {
        self.total_preferred_payout.to_ratio_string()
    }

    #[must_use]
    pub fn total_common_payout_ratio_string(&self) -> String {
        self.total_common_payout.to_ratio_string()
    }

    #[must_use]
    pub fn preferred_per_share_ratio_string(&self) -> String {
        self.preferred_per_share.to_ratio_string()
    }

    #[must_use]
    pub fn common_per_share_ratio_string(&self) -> String {
        self.common_per_share.to_ratio_string()
    }

    /// Exact unrounded comparison of preferred per-share payout vs. common
    /// per-share payout (Westinghouse Electric dominance check, Ch. 23, p. 305).
    #[must_use]
    pub fn cmp_preferred_vs_common_per_share(&self) -> Ordering {
        self.preferred_per_share.cmp(&self.common_per_share)
    }

    /// Exact unrounded check that `total_preferred_payout + total_common_payout
    /// == distributable_pool`.
    #[must_use]
    pub fn conserves_pool(&self) -> bool {
        let total = self.total_preferred_payout.add(&self.total_common_payout);
        let expected = ExactRational::from_decimal(self.distributable_pool.amount());
        total == expected
    }
}

fn validate_input(input: &ParticipatingSeniorInput) -> Result<(), InvalidParticipatingAllocation> {
    if input.preferred_shares.amount().is_zero() {
        return Err(InvalidParticipatingAllocation::ZeroPreferredShares);
    }
    if input.common_shares.amount().is_zero() {
        return Err(InvalidParticipatingAllocation::ZeroCommonShares);
    }
    if input.participation_ratio <= Decimal::ZERO {
        return Err(InvalidParticipatingAllocation::NonPositiveParticipationRatio);
    }

    let currency = input.distributable_pool.currency();
    let check_ccy = |other: Currency| -> Result<(), InvalidParticipatingAllocation> {
        Money::zero(currency).checked_add(Money::zero(other))?;
        Ok(())
    };
    check_ccy(input.prior_dividend_per_preferred.currency())?;
    check_ccy(input.common_catchup_per_share.currency())?;
    if let ParticipatingCap::Capped {
        max_extra_per_preferred,
    } = input.extra_cap
    {
        check_ccy(max_extra_per_preferred.currency())?;
    }
    Ok(())
}

pub(crate) fn try_allocation_via_kernel(
    input: &ParticipatingSeniorInput,
) -> Option<ParticipatingSeniorAllocation> {
    let share_scale = input
        .preferred_shares
        .amount()
        .scale()
        .max(input.common_shares.amount().scale());
    let mut rate_scale = input
        .prior_dividend_per_preferred
        .amount()
        .scale()
        .max(input.common_catchup_per_share.amount().scale());
    if let ParticipatingCap::Capped {
        max_extra_per_preferred,
    } = input.extra_cap
    {
        rate_scale = rate_scale.max(max_extra_per_preferred.amount().scale());
    }
    let pool_scale = input
        .distributable_pool
        .amount()
        .scale()
        .max(share_scale.checked_add(rate_scale)?);
    let adj_rate_scale = pool_scale.checked_sub(share_scale)?;

    let preferred_shares = decimal_to_scaled_u128(input.preferred_shares.amount(), share_scale)?;
    let common_shares = decimal_to_scaled_u128(input.common_shares.amount(), share_scale)?;
    let prior_dividend_per_preferred =
        decimal_to_scaled_u128(input.prior_dividend_per_preferred.amount(), adj_rate_scale)?;
    let common_catchup_per_share =
        decimal_to_scaled_u128(input.common_catchup_per_share.amount(), adj_rate_scale)?;
    let (participation_ratio_num, participation_ratio_den) =
        non_negative_decimal_to_u128_rational(input.participation_ratio)?;
    let extra_cap_per_preferred = match input.extra_cap {
        ParticipatingCap::Unlimited => None,
        ParticipatingCap::Capped {
            max_extra_per_preferred,
        } => Some(decimal_to_scaled_u128(
            max_extra_per_preferred.amount(),
            adj_rate_scale,
        )?),
    };
    let distributable_pool = decimal_to_scaled_u128(input.distributable_pool.amount(), pool_scale)?;

    let kernel_alloc = evaluate_participating_allocation(
        KernelParticipatingTerms {
            preferred_shares,
            common_shares,
            prior_dividend_per_preferred,
            common_catchup_per_share,
            participation_ratio_num,
            participation_ratio_den,
            extra_cap_per_preferred,
        },
        distributable_pool,
    )
    .ok()?;

    Some(ParticipatingSeniorAllocation {
        currency: input.distributable_pool.currency(),
        distributable_pool: input.distributable_pool,
        preferred_prior_payout: ExactRational::new_reduced(
            BigInt::from(kernel_alloc.preferred_prior_payout),
            pow10_bigint(pool_scale),
        ),
        common_catchup_payout: ExactRational::new_reduced(
            BigInt::from(kernel_alloc.common_catchup_payout),
            pow10_bigint(pool_scale),
        ),
        surplus_pool: ExactRational::new_reduced(
            BigInt::from(kernel_alloc.surplus_pool),
            pow10_bigint(pool_scale),
        ),
        preferred_extra_payout: kernel_rational_to_exact(
            kernel_alloc.preferred_extra_payout,
            pool_scale,
        ),
        common_extra_payout: kernel_rational_to_exact(kernel_alloc.common_extra_payout, pool_scale),
        total_preferred_payout: kernel_rational_to_exact(
            kernel_alloc.total_preferred_payout,
            pool_scale,
        ),
        total_common_payout: kernel_rational_to_exact(kernel_alloc.total_common_payout, pool_scale),
        preferred_per_share: kernel_rational_to_exact(
            kernel_alloc.preferred_per_share,
            adj_rate_scale,
        ),
        common_per_share: kernel_rational_to_exact(kernel_alloc.common_per_share, adj_rate_scale),
        cap_binding: kernel_alloc.cap_binding,
    })
}

pub(crate) fn evaluate_allocation_exact(
    input: &ParticipatingSeniorInput,
) -> ParticipatingSeniorAllocation {
    let pref_shares = ExactRational::from_decimal(input.preferred_shares.amount());
    let comm_shares = ExactRational::from_decimal(input.common_shares.amount());
    let prior_rate = ExactRational::from_decimal(input.prior_dividend_per_preferred.amount());
    let catchup_rate = ExactRational::from_decimal(input.common_catchup_per_share.amount());
    let ratio = ExactRational::from_decimal(input.participation_ratio);
    let pool = ExactRational::from_decimal(input.distributable_pool.amount());

    let full_pref_prior = pref_shares.mul(&prior_rate);
    let preferred_prior_payout = if pool < full_pref_prior {
        pool.clone()
    } else {
        full_pref_prior
    };
    let rem_after_prior = pool.sub(&preferred_prior_payout);

    let full_comm_catchup = comm_shares.mul(&catchup_rate);
    let common_catchup_payout = if rem_after_prior < full_comm_catchup {
        rem_after_prior.clone()
    } else {
        full_comm_catchup
    };
    let surplus_pool = rem_after_prior.sub(&common_catchup_payout);

    let (preferred_extra_payout, common_extra_payout, cap_binding) = if surplus_pool.is_zero() {
        (ExactRational::zero(), ExactRational::zero(), false)
    } else {
        let pref_weight = pref_shares.mul(&ratio);
        let total_weight = pref_weight.add(&comm_shares);
        let uncapped_pref = surplus_pool
            .mul(&pref_weight)
            .div(&total_weight)
            .unwrap_or_else(ExactRational::zero);
        match input.extra_cap {
            ParticipatingCap::Unlimited => {
                let comm_extra = surplus_pool.sub(&uncapped_pref);
                (uncapped_pref, comm_extra, false)
            }
            ParticipatingCap::Capped {
                max_extra_per_preferred,
            } => {
                let max_extra = pref_shares.mul(&ExactRational::from_decimal(
                    max_extra_per_preferred.amount(),
                ));
                if uncapped_pref > max_extra {
                    let comm_extra = surplus_pool.sub(&max_extra);
                    (max_extra, comm_extra, true)
                } else {
                    let comm_extra = surplus_pool.sub(&uncapped_pref);
                    (uncapped_pref, comm_extra, false)
                }
            }
        }
    };

    let total_preferred_payout = preferred_prior_payout.add(&preferred_extra_payout);
    let total_common_payout = common_catchup_payout.add(&common_extra_payout);
    let preferred_per_share = total_preferred_payout
        .div(&pref_shares)
        .unwrap_or_else(ExactRational::zero);
    let common_per_share = total_common_payout
        .div(&comm_shares)
        .unwrap_or_else(ExactRational::zero);

    ParticipatingSeniorAllocation {
        currency: input.distributable_pool.currency(),
        distributable_pool: input.distributable_pool,
        preferred_prior_payout,
        common_catchup_payout,
        surplus_pool,
        preferred_extra_payout,
        common_extra_payout,
        total_preferred_payout,
        total_common_payout,
        preferred_per_share,
        common_per_share,
        cap_binding,
    }
}

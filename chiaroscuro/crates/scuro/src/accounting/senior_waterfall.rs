use std::cmp::Ordering;

use num_bigint::BigUint;
use rust_decimal::Decimal;
use scuro_kernel::waterfall::{
    KernelCoverageOutcome, MAX_SENIOR_CLAIM_TIERS as KERNEL_MAX_SENIOR_CLAIM_TIERS,
    evaluate_waterfall as kernel_evaluate_waterfall,
};
use scuro_kernel::wide::{RatioOrdering, cmp_u128_ratio};
use serde::{Deserialize, Serialize};

use super::kernel_bridge::{
    decimal_add_sub_scale, decimal_to_scaled_i128, decimal_to_scaled_u128,
    scaled_i128_to_decimal_at_scale, scaled_u128_to_decimal_at_scale,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum number of seniority tiers admitted in one coverage waterfall.
pub const MAX_SENIOR_CLAIM_TIERS: usize = KERNEL_MAX_SENIOR_CLAIM_TIERS;

/// Classification of a periodic prior claim ahead of common equity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SeniorClaimKind {
    FixedInterest,
    LeaseEquivalent,
    SubsidiaryPreferredDividend,
    PriorPreferredDividend,
    JuniorPreferredDividend,
    OtherPriorCharge,
    SubsidiaryFixedInterest,
    UnderfundedPensionCharge,
    CumulativePreferredArrears,
}

/// One periodic obligation tier in seniority order (most senior first).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SeniorClaimTier {
    pub kind: SeniorClaimKind,
    pub periodic_charge: NonNegativeMoney,
}

/// Exact non-negative overall-basis coverage ratio (`earnings / cumulative_charges`).
///
/// [`Self::cmp_multiple`] compares dimensionless coverage multiples using exact
/// arbitrary-precision cross-multiplication over the underlying base-10
/// rationals, so comparisons never round or overflow. Structural equality
/// (`PartialEq`/`Eq`) preserves the exact numerator, denominator, and currency.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CoverageRatio {
    earnings: NonNegativeMoney,
    cumulative_charges: NonNegativeMoney,
}

impl CoverageRatio {
    #[must_use]
    pub const fn earnings(self) -> NonNegativeMoney {
        self.earnings
    }

    #[must_use]
    pub const fn cumulative_charges(self) -> NonNegativeMoney {
        self.cumulative_charges
    }

    /// True when earnings equal or exceed cumulative senior charges (`>= 1x`).
    #[must_use]
    pub fn is_fully_covered(self) -> bool {
        self.earnings.amount() >= self.cumulative_charges.amount()
    }

    /// Shortfall below `1x` coverage, if positive earnings do not fully cover
    /// cumulative charges.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact difference cannot be represented.
    pub fn shortfall(self) -> Result<Option<NonNegativeMoney>, MoneyError> {
        if self.is_fully_covered() {
            return Ok(None);
        }
        let gap = self
            .cumulative_charges
            .money()
            .checked_sub(self.earnings.money())?;
        Ok(Some(NonNegativeMoney::try_from(gap).unwrap_or_else(|_| {
            NonNegativeMoney::zero(self.earnings.currency())
        })))
    }

    /// Compare two dimensionless coverage multiples exactly without rounding
    /// or overflow.
    #[must_use]
    pub fn cmp_multiple(self, other: Self) -> Ordering {
        // Fast path: Charon/Aeneas-verified 256-bit cross-multiplication when
        // both earnings and charges share representable common scales.
        let l_scale = self
            .earnings
            .amount()
            .scale()
            .max(self.cumulative_charges.amount().scale());
        let r_scale = other
            .earnings
            .amount()
            .scale()
            .max(other.cumulative_charges.amount().scale());
        if let (Some(le), Some(lc), Some(re), Some(rc)) = (
            decimal_to_scaled_u128(self.earnings.amount(), l_scale),
            decimal_to_scaled_u128(self.cumulative_charges.amount(), l_scale),
            decimal_to_scaled_u128(other.earnings.amount(), r_scale),
            decimal_to_scaled_u128(other.cumulative_charges.amount(), r_scale),
        ) {
            return match cmp_u128_ratio(le, lc, re, rc) {
                RatioOrdering::Less => Ordering::Less,
                RatioOrdering::Equal => Ordering::Equal,
                RatioOrdering::Greater => Ordering::Greater,
            };
        }

        let (ln, ld) = positive_decimal_fraction(self.earnings.amount());
        let (lc, lcm) = positive_decimal_fraction(self.cumulative_charges.amount());
        let (rn, rd) = positive_decimal_fraction(other.earnings.amount());
        let (rc, rcm) = positive_decimal_fraction(other.cumulative_charges.amount());

        // Compare (ln / ld) / (lc / lcm) vs (rn / rd) / (rc / rcm)
        // <=> (ln * lcm) / (ld * lc) vs (rn * rcm) / (rd * rc)
        let lhs = ln * lcm * rd * rc;
        let rhs = rn * rcm * ld * lc;
        lhs.cmp(&rhs)
    }

    /// Decimal quotient rounded by `Decimal::checked_div` for display or
    /// reporting when an approximate multiple is desired.
    #[must_use]
    pub fn approximate_multiple(self) -> Option<Decimal> {
        self.earnings
            .amount()
            .checked_div(self.cumulative_charges.amount())
    }
}

/// Overall-basis coverage classification at one seniority tier.
///
/// Negative earnings never produce a numeric ratio: per Graham and Dodd
/// (Ch. 37), "deficit 5x" vs. "deficit 2x" inverts monotonicity and is
/// mathematically invalid as an ordinal measure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum CoverageOutcome {
    NoPriorCharges {
        earnings: Money,
    },
    NonNegativeEarnings(CoverageRatio),
    OperatingDeficit {
        earnings: Money,
        cumulative_charges: NonNegativeMoney,
        shortfall: NonNegativeMoney,
    },
}

impl CoverageOutcome {
    #[must_use]
    pub fn ratio(self) -> Option<CoverageRatio> {
        match self {
            Self::NonNegativeEarnings(ratio) => Some(ratio),
            Self::NoPriorCharges { .. } | Self::OperatingDeficit { .. } => None,
        }
    }

    #[must_use]
    pub fn is_fully_covered(self) -> bool {
        match self {
            Self::NoPriorCharges { earnings } => earnings.amount() >= Decimal::ZERO,
            Self::NonNegativeEarnings(ratio) => ratio.is_fully_covered(),
            Self::OperatingDeficit { .. } => false,
        }
    }
}

/// Overall-basis evaluation of one tier in a [`SeniorClaimWaterfall`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct SeniorClaimTierEvaluation {
    tier: SeniorClaimTier,
    cumulative_charges: NonNegativeMoney,
    residual_after_tier: Money,
    coverage: CoverageOutcome,
}

impl SeniorClaimTierEvaluation {
    #[must_use]
    pub const fn tier(&self) -> SeniorClaimTier {
        self.tier
    }

    #[must_use]
    pub const fn cumulative_charges(&self) -> NonNegativeMoney {
        self.cumulative_charges
    }

    #[must_use]
    pub const fn residual_after_tier(&self) -> Money {
        self.residual_after_tier
    }

    #[must_use]
    pub const fn coverage(&self) -> CoverageOutcome {
        self.coverage
    }
}

/// Total-deductions (overall-basis) coverage waterfall for senior claims.
///
/// Each tier's coverage divides earnings before charges by cumulative charges
/// from the most senior tier through that tier, making the fallacious
/// prior-deductions calculation unrepresentable. When earnings are non-negative,
/// tier coverage ratios are guaranteed monotonically non-increasing down the
/// seniority stack.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SeniorClaimWaterfall {
    earnings_before_charges: Money,
    tiers: Box<[SeniorClaimTierEvaluation]>,
    total_prior_charges: NonNegativeMoney,
    balance_for_common: Money,
    overall_coverage: CoverageOutcome,
}

impl SeniorClaimWaterfall {
    /// Evaluate an ordered stack of senior periodic charges against
    /// `earnings_before_charges`.
    ///
    /// # Errors
    /// Returns [`InvalidSeniorClaimWaterfall::TooManyTiers`] when more than
    /// [`MAX_SENIOR_CLAIM_TIERS`] tiers are supplied, or
    /// [`InvalidSeniorClaimWaterfall::Arithmetic`] on currency mismatch,
    /// overflow, or exactness failure.
    pub fn try_new(
        earnings_before_charges: Money,
        tiers: impl IntoIterator<Item = SeniorClaimTier>,
    ) -> Result<Self, InvalidSeniorClaimWaterfall> {
        let currency = earnings_before_charges.currency();
        let mut tier_list = Vec::new();
        for tier in tiers {
            if tier_list.len() >= MAX_SENIOR_CLAIM_TIERS {
                return Err(InvalidSeniorClaimWaterfall::TooManyTiers {
                    limit: MAX_SENIOR_CLAIM_TIERS,
                });
            }
            // Enforce currency coherence up front.
            let _ = earnings_before_charges
                .checked_cmp(tier.periodic_charge.money())
                .map_err(MoneyError::from)?;
            tier_list.push(tier);
        }

        // Fast path: delegate directly to the Charon/Aeneas-verified kernel
        // when all monetary inputs share a common scale representable in i128/u128.
        if let Some(waterfall) = try_waterfall_via_kernel(earnings_before_charges, &tier_list) {
            return Ok(waterfall);
        }

        let mut evaluations = Vec::with_capacity(tier_list.len());
        let mut cumulative_charges = NonNegativeMoney::zero(currency);

        for tier in tier_list {
            let next_cumulative = cumulative_charges
                .money()
                .checked_add(tier.periodic_charge.money())?;
            cumulative_charges = NonNegativeMoney::try_from(next_cumulative)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            let residual_after_tier =
                earnings_before_charges.checked_sub(cumulative_charges.money())?;
            let coverage = classify_coverage(earnings_before_charges, cumulative_charges)?;

            evaluations.push(SeniorClaimTierEvaluation {
                tier,
                cumulative_charges,
                residual_after_tier,
                coverage,
            });
        }

        let balance_for_common = earnings_before_charges.checked_sub(cumulative_charges.money())?;
        let overall_coverage = classify_coverage(earnings_before_charges, cumulative_charges)?;

        Ok(Self {
            earnings_before_charges,
            tiers: evaluations.into_boxed_slice(),
            total_prior_charges: cumulative_charges,
            balance_for_common,
            overall_coverage,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.earnings_before_charges.currency()
    }

    #[must_use]
    pub const fn earnings_before_charges(&self) -> Money {
        self.earnings_before_charges
    }

    #[must_use]
    pub fn tiers(&self) -> &[SeniorClaimTierEvaluation] {
        &self.tiers
    }

    #[must_use]
    pub const fn total_prior_charges(&self) -> NonNegativeMoney {
        self.total_prior_charges
    }

    #[must_use]
    pub const fn balance_for_common(&self) -> Money {
        self.balance_for_common
    }

    #[must_use]
    pub const fn overall_coverage(&self) -> CoverageOutcome {
        self.overall_coverage
    }
}

/// Why a senior-claim waterfall could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSeniorClaimWaterfall {
    #[error("senior claim waterfall exceeds the limit of {limit} tiers")]
    TooManyTiers { limit: usize },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

pub(crate) fn classify_coverage(
    earnings_before_charges: Money,
    cumulative_charges: NonNegativeMoney,
) -> Result<CoverageOutcome, MoneyError> {
    if cumulative_charges.amount().is_zero() {
        return Ok(CoverageOutcome::NoPriorCharges {
            earnings: earnings_before_charges,
        });
    }
    if let Ok(non_negative_earnings) = NonNegativeMoney::try_from(earnings_before_charges) {
        Ok(CoverageOutcome::NonNegativeEarnings(CoverageRatio {
            earnings: non_negative_earnings,
            cumulative_charges,
        }))
    } else {
        let shortfall = cumulative_charges
            .money()
            .checked_sub(earnings_before_charges)?;
        let shortfall = NonNegativeMoney::try_from(shortfall)
            .unwrap_or_else(|_| NonNegativeMoney::zero(earnings_before_charges.currency()));
        Ok(CoverageOutcome::OperatingDeficit {
            earnings: earnings_before_charges,
            cumulative_charges,
            shortfall,
        })
    }
}

fn positive_decimal_fraction(value: Decimal) -> (BigUint, BigUint) {
    let numerator = BigUint::from(value.mantissa().unsigned_abs());
    let denominator = BigUint::from(10_u8).pow(value.scale());
    (numerator, denominator)
}

pub(crate) fn kernel_outcome_to_scuro(
    outcome: KernelCoverageOutcome,
    earnings_before_charges: Money,
    cumulative_charges: NonNegativeMoney,
    source_scale: u32,
) -> Option<CoverageOutcome> {
    let currency = earnings_before_charges.currency();
    match outcome {
        KernelCoverageOutcome::NoPriorCharges { .. } => Some(CoverageOutcome::NoPriorCharges {
            earnings: earnings_before_charges,
        }),
        KernelCoverageOutcome::NonNegativeEarnings { .. } => {
            Some(CoverageOutcome::NonNegativeEarnings(CoverageRatio {
                earnings: NonNegativeMoney::try_from(earnings_before_charges).ok()?,
                cumulative_charges,
            }))
        }
        KernelCoverageOutcome::OperatingDeficit { shortfall, .. } => {
            let shortfall_scale = decimal_add_sub_scale(
                cumulative_charges.amount(),
                earnings_before_charges.amount(),
            );
            let s_dec = scaled_u128_to_decimal_at_scale(shortfall, source_scale, shortfall_scale)?;
            Some(CoverageOutcome::OperatingDeficit {
                earnings: earnings_before_charges,
                cumulative_charges,
                shortfall: NonNegativeMoney::new(s_dec, currency).ok()?,
            })
        }
    }
}

fn try_waterfall_via_kernel(
    earnings_before_charges: Money,
    tiers: &[SeniorClaimTier],
) -> Option<SeniorClaimWaterfall> {
    let currency = earnings_before_charges.currency();
    let mut scale = earnings_before_charges.amount().scale();
    for tier in tiers {
        scale = scale.max(tier.periodic_charge.amount().scale());
    }
    let scaled_earnings = decimal_to_scaled_i128(earnings_before_charges.amount(), scale)?;
    let mut scaled_charges = Vec::with_capacity(tiers.len());
    for tier in tiers {
        scaled_charges.push(decimal_to_scaled_u128(
            tier.periodic_charge.amount(),
            scale,
        )?);
    }

    let kernel_wf = kernel_evaluate_waterfall(scaled_earnings, &scaled_charges).ok()?;
    let mut evaluations = Vec::with_capacity(tiers.len());
    let mut running_cumulative = NonNegativeMoney::zero(currency);
    for (&tier, eval) in tiers.iter().zip(kernel_wf.tiers.iter()) {
        let next_cum_scale =
            decimal_add_sub_scale(running_cumulative.amount(), tier.periodic_charge.amount());
        let cumulative_charges = NonNegativeMoney::new(
            scaled_u128_to_decimal_at_scale(eval.cumulative_charges, scale, next_cum_scale)?,
            currency,
        )
        .ok()?;
        let residual_scale = decimal_add_sub_scale(
            earnings_before_charges.amount(),
            cumulative_charges.amount(),
        );
        let residual_after_tier = Money::new(
            scaled_i128_to_decimal_at_scale(eval.residual_after_tier, scale, residual_scale)?,
            currency,
        );
        let coverage = kernel_outcome_to_scuro(
            eval.coverage,
            earnings_before_charges,
            cumulative_charges,
            scale,
        )?;
        evaluations.push(SeniorClaimTierEvaluation {
            tier,
            cumulative_charges,
            residual_after_tier,
            coverage,
        });
        running_cumulative = cumulative_charges;
    }

    let total_prior_charges = running_cumulative;
    let balance_scale = decimal_add_sub_scale(
        earnings_before_charges.amount(),
        total_prior_charges.amount(),
    );
    let balance_for_common = Money::new(
        scaled_i128_to_decimal_at_scale(kernel_wf.balance_for_common, scale, balance_scale)?,
        currency,
    );
    let overall_coverage = kernel_outcome_to_scuro(
        kernel_wf.overall_coverage,
        earnings_before_charges,
        total_prior_charges,
        scale,
    )?;

    Some(SeniorClaimWaterfall {
        earnings_before_charges,
        tiers: evaluations.into_boxed_slice(),
        total_prior_charges,
        balance_for_common,
        overall_coverage,
    })
}

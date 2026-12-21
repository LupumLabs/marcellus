use rust_decimal::Decimal;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use super::{
    CoverageOutcome, InvalidSeniorClaimWaterfall, SeniorClaimKind, SeniorClaimTier,
    SeniorClaimWaterfall, inclusive_period_days, is_annual_period_duration,
};
use crate::{Currency, EconomicPeriod, Money, MoneyError, NonNegativeMoney};

/// Maximum annual periods admitted in one [`DeleveragingTrajectory`].
pub const MAX_LEVERAGE_TRAJECTORY_YEARS: usize = 64;

/// Maximum consecutive years configurable for [`ZombieStreakThreshold`].
pub const MAX_ZOMBIE_STREAK_YEARS: u8 = 64;

/// Reporting regime governing operating-lease recognition on the balance sheet.
///
/// Multi-decade histories spanning 2019 cross the ASC 842 / IFRS 16 boundary,
/// where operating leases moved onto the balance sheet as right-of-use assets
/// and lease liabilities. Encoding the regime explicitly prevents downstream
/// models from mistaking an accounting-standard transition for a real leverage
/// or PP&E expansion.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LeaseAccountingRegime {
    PreCapitalizationOffBalanceSheet,
    CapitalizedAsc842Ifrs16,
}

/// Caller-supplied inputs for constructing a [`CorporateStructureLayer`].
///
/// Captures Graham and Dodd's holding-company, subsidiary, LIFO, and preferred
/// arrearage distinctions (Ch. 15, Ch. 32-33, Ch. 42, Ch. 48), Geoff Gannon's
/// restricted-cash, owned-land, lease, and pension adjustments, and Verdad
/// Capital's cross-shareholding (*mochiai*) and structural-subordination
/// separation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorporateStructureLayerInput {
    pub unrestricted_cash: NonNegativeMoney,
    pub restricted_cash: NonNegativeMoney,
    pub cross_shareholdings_and_investments: NonNegativeMoney,
    pub equity_method_investments: NonNegativeMoney,
    pub non_depreciable_land: NonNegativeMoney,
    pub lifo_reserve: NonNegativeMoney,
    pub right_of_use_assets: NonNegativeMoney,
    pub lease_liabilities: NonNegativeMoney,
    pub lease_regime: LeaseAccountingRegime,
    pub subsidiary_debt: NonNegativeMoney,
    pub parent_debt: NonNegativeMoney,
    pub underfunded_pension_liability: NonNegativeMoney,
    pub non_controlling_interest: NonNegativeMoney,
    pub preferred_equity_effective_par: NonNegativeMoney,
    pub cumulative_preferred_arrears: NonNegativeMoney,
}

/// Validated, single-currency corporate ownership and claim-layer snapshot.
///
/// Enforces exact checked totals across spendable vs. restricted cash,
/// non-operating cross-shareholdings and affiliate stakes, structurally senior
/// subsidiary debt and minority claims, debt-like lease and pension claims,
/// and cumulative preferred arrearages ahead of common equity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CorporateStructureLayer {
    currency: Currency,
    unrestricted_cash: NonNegativeMoney,
    restricted_cash: NonNegativeMoney,
    cross_shareholdings_and_investments: NonNegativeMoney,
    equity_method_investments: NonNegativeMoney,
    non_depreciable_land: NonNegativeMoney,
    lifo_reserve: NonNegativeMoney,
    right_of_use_assets: NonNegativeMoney,
    lease_liabilities: NonNegativeMoney,
    lease_regime: LeaseAccountingRegime,
    subsidiary_debt: NonNegativeMoney,
    parent_debt: NonNegativeMoney,
    underfunded_pension_liability: NonNegativeMoney,
    non_controlling_interest: NonNegativeMoney,
    preferred_equity_effective_par: NonNegativeMoney,
    cumulative_preferred_arrears: NonNegativeMoney,
    total_cash_and_restricted: NonNegativeMoney,
    total_non_operating_investments: NonNegativeMoney,
    total_financial_debt: NonNegativeMoney,
    total_debt_and_debt_like_claims: NonNegativeMoney,
    total_prior_equity_claims: NonNegativeMoney,
    net_debt: Money,
    net_debt_ex_cross_shareholdings: Money,
}

impl CorporateStructureLayer {
    /// Validate currency coherence and exact totals for one corporate-structure
    /// snapshot.
    ///
    /// # Errors
    /// Returns [`CorporateStructureError`] if any monetary fields mix
    /// currencies or exact arithmetic overflows.
    pub fn try_new(input: CorporateStructureLayerInput) -> Result<Self, CorporateStructureError> {
        let currency = input.unrestricted_cash.currency();
        let reference = Money::zero(currency);
        for value in [
            input.restricted_cash,
            input.cross_shareholdings_and_investments,
            input.equity_method_investments,
            input.non_depreciable_land,
            input.lifo_reserve,
            input.right_of_use_assets,
            input.lease_liabilities,
            input.subsidiary_debt,
            input.parent_debt,
            input.underfunded_pension_liability,
            input.non_controlling_interest,
            input.preferred_equity_effective_par,
            input.cumulative_preferred_arrears,
        ] {
            let _ = value
                .money()
                .checked_cmp(reference)
                .map_err(MoneyError::from)?;
        }

        let total_cash_and_restricted =
            sum_non_negative(currency, &[input.unrestricted_cash, input.restricted_cash])?;
        let total_non_operating_investments = sum_non_negative(
            currency,
            &[
                input.cross_shareholdings_and_investments,
                input.equity_method_investments,
            ],
        )?;
        let total_financial_debt =
            sum_non_negative(currency, &[input.subsidiary_debt, input.parent_debt])?;
        let total_debt_and_debt_like_claims = sum_non_negative(
            currency,
            &[
                total_financial_debt,
                input.lease_liabilities,
                input.underfunded_pension_liability,
            ],
        )?;
        let total_prior_equity_claims = sum_non_negative(
            currency,
            &[
                input.non_controlling_interest,
                input.preferred_equity_effective_par,
                input.cumulative_preferred_arrears,
            ],
        )?;
        let net_debt = total_debt_and_debt_like_claims
            .money()
            .checked_sub(input.unrestricted_cash.money())?;
        let net_debt_ex_cross_shareholdings =
            net_debt.checked_sub(input.cross_shareholdings_and_investments.money())?;

        Ok(Self {
            currency,
            unrestricted_cash: input.unrestricted_cash,
            restricted_cash: input.restricted_cash,
            cross_shareholdings_and_investments: input.cross_shareholdings_and_investments,
            equity_method_investments: input.equity_method_investments,
            non_depreciable_land: input.non_depreciable_land,
            lifo_reserve: input.lifo_reserve,
            right_of_use_assets: input.right_of_use_assets,
            lease_liabilities: input.lease_liabilities,
            lease_regime: input.lease_regime,
            subsidiary_debt: input.subsidiary_debt,
            parent_debt: input.parent_debt,
            underfunded_pension_liability: input.underfunded_pension_liability,
            non_controlling_interest: input.non_controlling_interest,
            preferred_equity_effective_par: input.preferred_equity_effective_par,
            cumulative_preferred_arrears: input.cumulative_preferred_arrears,
            total_cash_and_restricted,
            total_non_operating_investments,
            total_financial_debt,
            total_debt_and_debt_like_claims,
            total_prior_equity_claims,
            net_debt,
            net_debt_ex_cross_shareholdings,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn unrestricted_cash(&self) -> NonNegativeMoney {
        self.unrestricted_cash
    }

    #[must_use]
    pub const fn restricted_cash(&self) -> NonNegativeMoney {
        self.restricted_cash
    }

    #[must_use]
    pub const fn cross_shareholdings_and_investments(&self) -> NonNegativeMoney {
        self.cross_shareholdings_and_investments
    }

    #[must_use]
    pub const fn equity_method_investments(&self) -> NonNegativeMoney {
        self.equity_method_investments
    }

    #[must_use]
    pub const fn non_depreciable_land(&self) -> NonNegativeMoney {
        self.non_depreciable_land
    }

    #[must_use]
    pub const fn lifo_reserve(&self) -> NonNegativeMoney {
        self.lifo_reserve
    }

    #[must_use]
    pub const fn right_of_use_assets(&self) -> NonNegativeMoney {
        self.right_of_use_assets
    }

    #[must_use]
    pub const fn lease_liabilities(&self) -> NonNegativeMoney {
        self.lease_liabilities
    }

    #[must_use]
    pub const fn lease_regime(&self) -> LeaseAccountingRegime {
        self.lease_regime
    }

    #[must_use]
    pub const fn subsidiary_debt(&self) -> NonNegativeMoney {
        self.subsidiary_debt
    }

    #[must_use]
    pub const fn parent_debt(&self) -> NonNegativeMoney {
        self.parent_debt
    }

    #[must_use]
    pub const fn underfunded_pension_liability(&self) -> NonNegativeMoney {
        self.underfunded_pension_liability
    }

    #[must_use]
    pub const fn non_controlling_interest(&self) -> NonNegativeMoney {
        self.non_controlling_interest
    }

    #[must_use]
    pub const fn preferred_equity_effective_par(&self) -> NonNegativeMoney {
        self.preferred_equity_effective_par
    }

    #[must_use]
    pub const fn cumulative_preferred_arrears(&self) -> NonNegativeMoney {
        self.cumulative_preferred_arrears
    }

    #[must_use]
    pub const fn total_cash_and_restricted(&self) -> NonNegativeMoney {
        self.total_cash_and_restricted
    }

    #[must_use]
    pub const fn total_non_operating_investments(&self) -> NonNegativeMoney {
        self.total_non_operating_investments
    }

    #[must_use]
    pub const fn total_financial_debt(&self) -> NonNegativeMoney {
        self.total_financial_debt
    }

    #[must_use]
    pub const fn total_debt_and_debt_like_claims(&self) -> NonNegativeMoney {
        self.total_debt_and_debt_like_claims
    }

    #[must_use]
    pub const fn total_prior_equity_claims(&self) -> NonNegativeMoney {
        self.total_prior_equity_claims
    }

    /// Net debt deducting only unrestricted cash from financial debt, lease
    /// liabilities, and underfunded pensions. Negative values indicate net cash.
    #[must_use]
    pub const fn net_debt(&self) -> Money {
        self.net_debt
    }

    /// Net debt deducting unrestricted cash and marketable cross-shareholdings
    /// (Verdad Capital's bloated-balance-sheet / *mochiai* lens).
    #[must_use]
    pub const fn net_debt_ex_cross_shareholdings(&self) -> Money {
        self.net_debt_ex_cross_shareholdings
    }

    /// Whether common dividends are legally unimpeded by cumulative preferred
    /// arrearages (Graham and Dodd, Ch. 15 & Ch. 42).
    #[must_use]
    pub fn common_dividend_permitted(&self) -> bool {
        self.cumulative_preferred_arrears.amount().is_zero()
    }

    /// Share of consolidated senior financial and equity claims sitting at the
    /// subsidiary level (`(subsidiary_debt + non_controlling_interest) /
    /// (total_financial_debt + total_prior_equity_claims)`), quantifying
    /// structural subordination (Graham and Dodd, Ch. 48; Verdad *oyako-jojo*).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact addition overflows.
    pub fn structural_subordination_share(&self) -> Result<Option<Decimal>, MoneyError> {
        let subsidiary_claims = self
            .subsidiary_debt
            .money()
            .checked_add(self.non_controlling_interest.money())?;
        let total_claims = self
            .total_financial_debt
            .money()
            .checked_add(self.total_prior_equity_claims.money())?;
        if total_claims.amount().is_zero() {
            return Ok(None);
        }
        Ok(subsidiary_claims
            .amount()
            .checked_div(total_claims.amount())
            .map(|d| d.normalize()))
    }

    /// Share of total assets held in idle/non-operating liquid reserves and
    /// investment stakes (`(unrestricted_cash + cross_shareholdings +
    /// equity_method_investments) / total_assets`), capturing Verdad Capital's
    /// bloated-balance-sheet concentration.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn non_operating_asset_share(
        &self,
        total_assets: NonNegativeMoney,
    ) -> Result<Option<Decimal>, MoneyError> {
        let idle_assets = self
            .unrestricted_cash
            .money()
            .checked_add(self.total_non_operating_investments.money())?;
        let _ = total_assets.money().checked_cmp(idle_assets)?;
        if total_assets.amount().is_zero() {
            return Ok(None);
        }
        Ok(idle_assets
            .amount()
            .checked_div(total_assets.amount())
            .map(|d| d.normalize()))
    }

    /// Depreciable net PP&E after stripping non-depreciable owned land
    /// (`total_net_ppe - non_depreciable_land`).
    ///
    /// # Errors
    /// Returns [`CorporateStructureError::LandExceedsNetPpe`] if owned land
    /// exceeds reported net PP&E, or [`CorporateStructureError::Arithmetic`] on
    /// currency mismatch.
    pub fn depreciable_net_ppe(
        &self,
        total_net_ppe: NonNegativeMoney,
    ) -> Result<NonNegativeMoney, CorporateStructureError> {
        let diff = total_net_ppe
            .money()
            .checked_sub(self.non_depreciable_land.money())?;
        NonNegativeMoney::try_from(diff).map_err(|_| CorporateStructureError::LandExceedsNetPpe)
    }

    /// Inventory carrying value restored to FIFO/replacement basis by adding
    /// back the LIFO reserve (Graham and Dodd, Ch. 32).
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn fifo_restored_inventory(
        &self,
        reported_inventory: NonNegativeMoney,
    ) -> Result<NonNegativeMoney, MoneyError> {
        let sum = reported_inventory
            .money()
            .checked_add(self.lifo_reserve.money())?;
        Ok(NonNegativeMoney::try_from(sum)
            .unwrap_or_else(|_| NonNegativeMoney::zero(self.currency)))
    }
}

impl Serialize for CorporateStructureLayer {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        CorporateStructureLayerInput {
            unrestricted_cash: self.unrestricted_cash,
            restricted_cash: self.restricted_cash,
            cross_shareholdings_and_investments: self.cross_shareholdings_and_investments,
            equity_method_investments: self.equity_method_investments,
            non_depreciable_land: self.non_depreciable_land,
            lifo_reserve: self.lifo_reserve,
            right_of_use_assets: self.right_of_use_assets,
            lease_liabilities: self.lease_liabilities,
            lease_regime: self.lease_regime,
            subsidiary_debt: self.subsidiary_debt,
            parent_debt: self.parent_debt,
            underfunded_pension_liability: self.underfunded_pension_liability,
            non_controlling_interest: self.non_controlling_interest,
            preferred_equity_effective_par: self.preferred_equity_effective_par,
            cumulative_preferred_arrears: self.cumulative_preferred_arrears,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for CorporateStructureLayer {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let input = CorporateStructureLayerInput::deserialize(deserializer)?;
        Self::try_new(input).map_err(D::Error::custom)
    }
}

/// Why a [`CorporateStructureLayer`] or derived adjustment was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CorporateStructureError {
    #[error("non-depreciable land cannot exceed total net property, plant, and equipment")]
    LandExceedsNetPpe,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Validated consecutive-year threshold (`1..=64`) for classifying an
/// interest-coverage zombie firm.
///
/// Keeps the zombie streak cutoff an explicit caller parameter rather than an
/// ambient constant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct ZombieStreakThreshold(u8);

impl ZombieStreakThreshold {
    /// Construct a validated zombie streak threshold in `1..=64`.
    ///
    /// # Errors
    /// Returns [`InvalidZombieStreakThreshold`] when `years` is zero or above
    /// [`MAX_ZOMBIE_STREAK_YEARS`].
    pub const fn try_new(years: u8) -> Result<Self, InvalidZombieStreakThreshold> {
        if years == 0 || years > MAX_ZOMBIE_STREAK_YEARS {
            Err(InvalidZombieStreakThreshold {
                max: MAX_ZOMBIE_STREAK_YEARS,
            })
        } else {
            Ok(Self(years))
        }
    }

    #[must_use]
    pub const fn years(self) -> usize {
        self.0 as usize
    }
}

impl<'de> Deserialize<'de> for ZombieStreakThreshold {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = u8::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

/// A [`ZombieStreakThreshold`] fell outside `1..=64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("zombie streak threshold must lie in 1..={max}")]
pub struct InvalidZombieStreakThreshold {
    pub max: u8,
}

/// One annual balance-sheet leverage, cash-flow coverage, and asset-growth
/// observation for Verdad Capital deleveraging and capital-discipline analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnnualCapitalDisciplineObservation {
    pub period: EconomicPeriod,
    pub beginning_total_assets: NonNegativeMoney,
    pub ending_total_assets: NonNegativeMoney,
    pub beginning_net_debt: Money,
    pub ending_net_debt: Money,
    pub ending_gross_debt: NonNegativeMoney,
    pub ebitda: Money,
    pub recurring_ebit: Money,
    pub capital_expenditures: NonNegativeMoney,
    pub cash_interest_paid: NonNegativeMoney,
    pub free_cash_flow_before_financing: Money,
}

/// Qualitative-safe net-debt-to-EBITDA classification.
///
/// Prevents sign-flipped negative leverage ratios when a firm holds net cash
/// (`ending_net_debt <= 0`) or generates non-positive EBITDA (`ebitda <= 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum LeverageRegime {
    NetCash {
        net_cash_surplus: NonNegativeMoney,
        ebitda: Money,
    },
    LeveragedCovered {
        net_debt: NonNegativeMoney,
        ebitda: NonNegativeMoney,
        #[serde(with = "rust_decimal::serde::str")]
        net_debt_to_ebitda: Decimal,
    },
    LeveragedNonPositiveEbitda {
        net_debt: NonNegativeMoney,
        ebitda: Money,
    },
}

/// Structural capital-allocation and balance-sheet discipline regime inspired
/// by Verdad Capital's leveraged-value, asset-growth, and zombie-firm research.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub enum CapitalDisciplineRegime {
    /// Positive gross debt paired with a sustained trailing streak where
    /// recurring EBIT failed to cover cash interest (`>= threshold` years).
    InterestCoverageZombie { consecutive_sub_1x_years: usize },
    /// Positive net debt actively paid down in the latest period while
    /// generating positive `EBITDA - CapEx`.
    DeleveragingCashHarvester,
    /// Net-cash balance sheet generating positive `EBITDA - CapEx`.
    SelfFundedNetCash,
    /// Net debt increased alongside balance-sheet asset expansion.
    LeveragedCapitalExpander,
    /// Does not fall cleanly into the four canonical regimes above.
    MixedOrTransitional,
}

/// Chronological multi-year deleveraging, cash-flow coverage, and asset-growth
/// summary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DeleveragingTrajectory {
    currency: Currency,
    period_count: usize,
    latest_net_debt_paydown: Money,
    cumulative_net_debt_paydown: Money,
    consecutive_deleveraging_years: usize,
    consecutive_sub_1x_interest_years: usize,
    latest_ending_gross_debt: NonNegativeMoney,
    latest_ebitda_less_capex: Money,
    latest_cash_flow_coverage: CoverageOutcome,
    latest_fcf_to_gross_debt: Option<Decimal>,
    latest_asset_growth: Option<Decimal>,
    latest_assets_expanded: bool,
    leverage_regime: LeverageRegime,
}

impl DeleveragingTrajectory {
    /// Summarize a chronological, non-overlapping sequence of `1..=64` annual
    /// capital-discipline observations.
    ///
    /// # Errors
    /// Returns [`InvalidDeleveragingTrajectory`] when empty, above
    /// [`MAX_LEVERAGE_TRAJECTORY_YEARS`], non-annual, overlapping/out-of-order,
    /// mixed-currency, or overflowing exact arithmetic.
    pub fn try_new(
        observations: impl IntoIterator<Item = AnnualCapitalDisciplineObservation>,
    ) -> Result<Self, InvalidDeleveragingTrajectory> {
        let items = collect_and_validate_observations(observations)?;
        let currency = items[0].ending_gross_debt.currency();
        let mut paydown_terms = Vec::with_capacity(items.len() * 2);
        let mut consecutive_deleveraging_years = 0_usize;
        let mut consecutive_sub_1x_interest_years = 0_usize;

        for (idx, obs) in items.iter().enumerate() {
            if idx > 0 && items[idx - 1].period.end().next_day() != Some(obs.period.start()) {
                // Missing fiscal years break contiguous multi-year streaks.
                consecutive_deleveraging_years = 0;
                consecutive_sub_1x_interest_years = 0;
            }
            paydown_terms.push(obs.beginning_net_debt);
            paydown_terms.push(-obs.ending_net_debt);
            if obs.beginning_net_debt.amount() > obs.ending_net_debt.amount() {
                consecutive_deleveraging_years += 1;
            } else {
                consecutive_deleveraging_years = 0;
            }
            let sub_1x_with_debt = !obs.ending_gross_debt.amount().is_zero()
                && !obs.cash_interest_paid.amount().is_zero()
                && obs.recurring_ebit.amount() < obs.cash_interest_paid.amount();
            if sub_1x_with_debt {
                consecutive_sub_1x_interest_years += 1;
            } else {
                consecutive_sub_1x_interest_years = 0;
            }
        }
        let cumulative_net_debt_paydown = Money::checked_sum(Money::zero(currency), paydown_terms)?;

        let latest = items[items.len() - 1];
        let latest_net_debt_paydown = latest
            .beginning_net_debt
            .checked_sub(latest.ending_net_debt)?;
        let latest_ebitda_less_capex = latest
            .ebitda
            .checked_sub(latest.capital_expenditures.money())?;
        let coverage_waterfall = SeniorClaimWaterfall::try_new(
            latest_ebitda_less_capex,
            [SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: latest.cash_interest_paid,
            }],
        )
        .map_err(|err| match err {
            InvalidSeniorClaimWaterfall::Arithmetic(money_err) => {
                InvalidDeleveragingTrajectory::Arithmetic(money_err)
            }
            InvalidSeniorClaimWaterfall::TooManyTiers { .. } => {
                unreachable!("single-tier waterfall cannot exceed MAX_SENIOR_CLAIM_TIERS")
            }
        })?;

        let latest_fcf_to_gross_debt = if latest.ending_gross_debt.amount().is_zero() {
            None
        } else {
            let ratio = latest
                .free_cash_flow_before_financing
                .amount()
                .checked_div(latest.ending_gross_debt.amount())
                .ok_or(MoneyError::Overflow { currency })?
                .normalize();
            Some(ratio)
        };
        let latest_assets_expanded =
            latest.ending_total_assets.amount() > latest.beginning_total_assets.amount();
        let latest_asset_growth = if latest.beginning_total_assets.amount().is_zero() {
            None
        } else {
            let asset_delta = latest
                .ending_total_assets
                .money()
                .checked_sub(latest.beginning_total_assets.money())?;
            let ratio = asset_delta
                .amount()
                .checked_div(latest.beginning_total_assets.amount())
                .ok_or(MoneyError::Overflow { currency })?
                .normalize();
            Some(ratio)
        };
        let leverage_regime =
            classify_leverage_regime(currency, latest.ending_net_debt, latest.ebitda)?;

        Ok(Self {
            currency,
            period_count: items.len(),
            latest_net_debt_paydown,
            cumulative_net_debt_paydown,
            consecutive_deleveraging_years,
            consecutive_sub_1x_interest_years,
            latest_ending_gross_debt: latest.ending_gross_debt,
            latest_ebitda_less_capex,
            latest_cash_flow_coverage: coverage_waterfall.overall_coverage(),
            latest_fcf_to_gross_debt,
            latest_asset_growth,
            latest_assets_expanded,
            leverage_regime,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    /// Latest-year net debt reduction (`beginning_net_debt - ending_net_debt`).
    /// Positive values mean debt was paid down or net cash expanded.
    #[must_use]
    pub const fn latest_net_debt_paydown(&self) -> Money {
        self.latest_net_debt_paydown
    }

    #[must_use]
    pub const fn cumulative_net_debt_paydown(&self) -> Money {
        self.cumulative_net_debt_paydown
    }

    #[must_use]
    pub const fn consecutive_deleveraging_years(&self) -> usize {
        self.consecutive_deleveraging_years
    }

    #[must_use]
    pub const fn consecutive_sub_1x_interest_years(&self) -> usize {
        self.consecutive_sub_1x_interest_years
    }

    #[must_use]
    pub const fn latest_ending_gross_debt(&self) -> NonNegativeMoney {
        self.latest_ending_gross_debt
    }

    #[must_use]
    pub const fn latest_ebitda_less_capex(&self) -> Money {
        self.latest_ebitda_less_capex
    }

    #[must_use]
    pub const fn latest_cash_flow_coverage(&self) -> CoverageOutcome {
        self.latest_cash_flow_coverage
    }

    #[must_use]
    pub const fn latest_fcf_to_gross_debt(&self) -> Option<Decimal> {
        self.latest_fcf_to_gross_debt
    }

    #[must_use]
    pub const fn latest_asset_growth(&self) -> Option<Decimal> {
        self.latest_asset_growth
    }

    #[must_use]
    pub const fn leverage_regime(&self) -> LeverageRegime {
        self.leverage_regime
    }

    /// Classify the firm's capital-discipline regime under an explicit
    /// caller-supplied [`ZombieStreakThreshold`].
    #[must_use]
    pub fn classify_discipline(
        &self,
        zombie_threshold: ZombieStreakThreshold,
    ) -> CapitalDisciplineRegime {
        if !self.latest_ending_gross_debt.amount().is_zero()
            && self.consecutive_sub_1x_interest_years >= zombie_threshold.years()
        {
            return CapitalDisciplineRegime::InterestCoverageZombie {
                consecutive_sub_1x_years: self.consecutive_sub_1x_interest_years,
            };
        }

        let positive_cash_ebitda = self.latest_ebitda_less_capex.amount() > Decimal::ZERO;
        match self.leverage_regime {
            LeverageRegime::NetCash { .. } if positive_cash_ebitda => {
                CapitalDisciplineRegime::SelfFundedNetCash
            }
            LeverageRegime::LeveragedCovered { .. }
            | LeverageRegime::LeveragedNonPositiveEbitda { .. }
                if self.latest_net_debt_paydown.amount() > Decimal::ZERO
                    && positive_cash_ebitda =>
            {
                CapitalDisciplineRegime::DeleveragingCashHarvester
            }
            LeverageRegime::LeveragedCovered { .. }
            | LeverageRegime::LeveragedNonPositiveEbitda { .. }
                if self.latest_net_debt_paydown.amount() < Decimal::ZERO
                    && self.latest_assets_expanded =>
            {
                CapitalDisciplineRegime::LeveragedCapitalExpander
            }
            _ => CapitalDisciplineRegime::MixedOrTransitional,
        }
    }
}

/// Why a [`DeleveragingTrajectory`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDeleveragingTrajectory {
    #[error("deleveraging trajectory requires at least one annual observation")]
    EmptyHistory,
    #[error("deleveraging trajectory exceeds the maximum of {limit} annual periods")]
    TooManyYears { limit: usize },
    #[error("period {period:?} has {days} inclusive days, outside the annual 364..=371 day range")]
    NonAnnualPeriod { period: EconomicPeriod, days: i64 },
    #[error("periods must be strictly ascending and non-overlapping ({previous:?} vs {next:?})")]
    NonAscendingPeriods {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error("ending net debt cannot exceed ending gross debt for period {period:?}")]
    NetDebtExceedsGrossDebt { period: EconomicPeriod },
    #[error("contiguous fiscal periods have discontinuous net debt ({previous:?} vs {next:?})")]
    DiscontinuousNetDebt {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error("contiguous fiscal periods have discontinuous total assets ({previous:?} vs {next:?})")]
    DiscontinuousTotalAssets {
        previous: EconomicPeriod,
        next: EconomicPeriod,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

fn sum_non_negative(
    currency: Currency,
    items: &[NonNegativeMoney],
) -> Result<NonNegativeMoney, MoneyError> {
    let total = Money::checked_sum(Money::zero(currency), items.iter().map(|item| item.money()))?;
    Ok(NonNegativeMoney::try_from(total).unwrap_or_else(|_| NonNegativeMoney::zero(currency)))
}

fn collect_and_validate_observations(
    observations: impl IntoIterator<Item = AnnualCapitalDisciplineObservation>,
) -> Result<Vec<AnnualCapitalDisciplineObservation>, InvalidDeleveragingTrajectory> {
    let mut items = Vec::new();
    for obs in observations {
        if items.len() >= MAX_LEVERAGE_TRAJECTORY_YEARS {
            return Err(InvalidDeleveragingTrajectory::TooManyYears {
                limit: MAX_LEVERAGE_TRAJECTORY_YEARS,
            });
        }
        items.push(obs);
    }
    if items.is_empty() {
        return Err(InvalidDeleveragingTrajectory::EmptyHistory);
    }

    let currency = items[0].ending_gross_debt.currency();
    let reference = Money::zero(currency);
    for (idx, obs) in items.iter().enumerate() {
        for money in [
            obs.beginning_total_assets.money(),
            obs.ending_total_assets.money(),
            obs.beginning_net_debt,
            obs.ending_net_debt,
            obs.ending_gross_debt.money(),
            obs.ebitda,
            obs.recurring_ebit,
            obs.capital_expenditures.money(),
            obs.cash_interest_paid.money(),
            obs.free_cash_flow_before_financing,
        ] {
            let _ = money.checked_cmp(reference).map_err(MoneyError::from)?;
        }
        if obs.ending_net_debt.amount() > obs.ending_gross_debt.amount() {
            return Err(InvalidDeleveragingTrajectory::NetDebtExceedsGrossDebt {
                period: obs.period,
            });
        }
        let days = inclusive_period_days(obs.period);
        if !is_annual_period_duration(days) {
            return Err(InvalidDeleveragingTrajectory::NonAnnualPeriod {
                period: obs.period,
                days,
            });
        }
        if idx > 0 {
            let prev = items[idx - 1];
            if obs.period.start() <= prev.period.end() {
                return Err(InvalidDeleveragingTrajectory::NonAscendingPeriods {
                    previous: prev.period,
                    next: obs.period,
                });
            }
            if prev.period.end().next_day() == Some(obs.period.start()) {
                if obs.beginning_net_debt != prev.ending_net_debt {
                    return Err(InvalidDeleveragingTrajectory::DiscontinuousNetDebt {
                        previous: prev.period,
                        next: obs.period,
                    });
                }
                if obs.beginning_total_assets != prev.ending_total_assets {
                    return Err(InvalidDeleveragingTrajectory::DiscontinuousTotalAssets {
                        previous: prev.period,
                        next: obs.period,
                    });
                }
            }
        }
    }
    Ok(items)
}

fn classify_leverage_regime(
    currency: Currency,
    ending_net_debt: Money,
    ebitda: Money,
) -> Result<LeverageRegime, MoneyError> {
    if ending_net_debt.amount() <= Decimal::ZERO {
        let surplus = Money::zero(currency).checked_sub(ending_net_debt)?;
        let net_cash_surplus = NonNegativeMoney::try_from(surplus)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        return Ok(LeverageRegime::NetCash {
            net_cash_surplus,
            ebitda,
        });
    }

    let net_debt = NonNegativeMoney::try_from(ending_net_debt)
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
    if ebitda.amount() > Decimal::ZERO {
        let ebitda_nn =
            NonNegativeMoney::try_from(ebitda).unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let ratio = net_debt
            .amount()
            .checked_div(ebitda_nn.amount())
            .ok_or(MoneyError::Overflow { currency })?
            .normalize();
        Ok(LeverageRegime::LeveragedCovered {
            net_debt,
            ebitda: ebitda_nn,
            net_debt_to_ebitda: ratio,
        })
    } else {
        Ok(LeverageRegime::LeveragedNonPositiveEbitda { net_debt, ebitda })
    }
}

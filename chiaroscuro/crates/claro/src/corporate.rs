use scuro::{
    Basis, CorporateStructureLayer, Currency, Decimal, FirmId, FiscalPeriod, KnowledgeTime,
    LeaseAccountingRegime, LiquidationRealizationSchedule, LiquidationValuationError,
    MAX_ANNUAL_PERIOD_DAYS, MIN_ANNUAL_PERIOD_DAYS, Money, MoneyError, NonNegativeMoney,
    RealizationFactor, ZombieStreakThreshold,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::distribution::{
    checked_decimal_add_rounded, checked_decimal_mul, checked_decimal_sub_rounded,
    clamp_non_negative, nearest_rank, round_money_mul,
};
use crate::transition::checked_sum;
use crate::{
    AdmissiblePeriodTransition, FirmFundamentalState, FundamentalTrajectory,
    InadmissibleTransition, InvalidValuationLens, PeriodFlowProposal, TerminalFloorPolicy,
    TrajectoryEnsemble, TrajectoryStatus,
};

/// Contractual cumulative preferred dividend covenant and unpaid arrearage
/// balance tracked alongside [`FirmFundamentalState`] (Graham and Dodd, Ch. 14
/// and Ch. 48).
///
/// Enforces the cumulative preferred dividend stopper: whenever contractual
/// preferred entitlements plus prior arrears are not paid in full, any positive
/// common dividend or common share repurchase is rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CumulativePreferredCovenant {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    periodic_preferred_entitlement: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    accrued_arrears: NonNegativeMoney,
}

impl<'de> Deserialize<'de> for CumulativePreferredCovenant {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawCovenant {
            #[serde(with = "crate::exact_decimal::non_negative_money")]
            periodic_preferred_entitlement: NonNegativeMoney,
            #[serde(with = "crate::exact_decimal::non_negative_money")]
            accrued_arrears: NonNegativeMoney,
        }
        let raw = RawCovenant::deserialize(deserializer)?;
        Self::try_new(raw.periodic_preferred_entitlement, raw.accrued_arrears)
            .map_err(D::Error::custom)
    }
}

fn ensure_same_currency(expected: Currency, actual: Currency) -> Result<(), MoneyError> {
    if expected == actual {
        Ok(())
    } else {
        Money::zero(expected).checked_add(Money::zero(actual))?;
        Ok(())
    }
}

impl CumulativePreferredCovenant {
    /// Construct a validated cumulative preferred covenant in one currency.
    ///
    /// # Errors
    /// Returns [`MoneyError::CurrencyMismatch`] when entitlement and arrears
    /// currencies differ.
    pub fn try_new(
        periodic_preferred_entitlement: NonNegativeMoney,
        accrued_arrears: NonNegativeMoney,
    ) -> Result<Self, MoneyError> {
        ensure_same_currency(
            periodic_preferred_entitlement.currency(),
            accrued_arrears.currency(),
        )?;
        Ok(Self {
            periodic_preferred_entitlement,
            accrued_arrears,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.periodic_preferred_entitlement.currency()
    }

    #[must_use]
    pub const fn periodic_preferred_entitlement(self) -> NonNegativeMoney {
        self.periodic_preferred_entitlement
    }

    #[must_use]
    pub const fn accrued_arrears(self) -> NonNegativeMoney {
        self.accrued_arrears
    }

    /// Apply `proposal` over `period` while enforcing the cumulative preferred
    /// dividend stopper and exact double-entry balance-sheet articulation.
    ///
    /// # Errors
    /// Returns [`PreferredCovenantError`] when currencies mismatch, preferred
    /// dividends exceed total contractual obligation due, common dividends or
    /// share repurchases occur while preferred arrears remain unpaid, or the
    /// underlying [`AdmissiblePeriodTransition`] is inadmissible.
    pub fn apply_transition(
        self,
        beginning: &FirmFundamentalState,
        period: FiscalPeriod,
        proposal: PeriodFlowProposal,
    ) -> Result<PreferredCovenantTransition, PreferredCovenantError> {
        let currency = beginning.currency();
        ensure_same_currency(currency, self.currency())?;
        for actual in [
            proposal.preferred_dividends_paid.currency(),
            proposal.common_dividends_paid.currency(),
            proposal.net_common_equity_issuance.currency(),
        ] {
            ensure_same_currency(currency, actual)?;
        }

        let total_due_money = self
            .accrued_arrears
            .money()
            .checked_add(self.periodic_preferred_entitlement.money())?;
        let total_due = NonNegativeMoney::try_from(total_due_money)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        if proposal.preferred_dividends_paid.amount() > total_due.amount() {
            return Err(PreferredCovenantError::PreferredOverpayment {
                paid: proposal.preferred_dividends_paid,
                due: total_due,
            });
        }
        let unpaid_money = total_due
            .money()
            .checked_sub(proposal.preferred_dividends_paid.money())?;
        let ending_arrears = NonNegativeMoney::try_from(unpaid_money)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));

        let has_common_distribution = proposal.common_dividends_paid.amount() > Decimal::ZERO
            || proposal.net_common_equity_issuance.amount() < Decimal::ZERO;
        if ending_arrears.amount() > Decimal::ZERO && has_common_distribution {
            return Err(
                PreferredCovenantError::CommonDistributionBlockedByPreferredArrears {
                    unpaid_arrears: ending_arrears,
                },
            );
        }

        let transition = AdmissiblePeriodTransition::try_apply(beginning, period, proposal)?;
        let ending_covenant = Self {
            periodic_preferred_entitlement: self.periodic_preferred_entitlement,
            accrued_arrears: ending_arrears,
        };
        Ok(PreferredCovenantTransition {
            transition,
            ending_covenant,
        })
    }
}

/// Admissible transition paired with its updated [`CumulativePreferredCovenant`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct PreferredCovenantTransition {
    transition: AdmissiblePeriodTransition,
    ending_covenant: CumulativePreferredCovenant,
}

impl PreferredCovenantTransition {
    #[must_use]
    pub const fn transition(&self) -> &AdmissiblePeriodTransition {
        &self.transition
    }

    #[must_use]
    pub const fn ending_covenant(&self) -> CumulativePreferredCovenant {
        self.ending_covenant
    }
}

/// Why a cumulative-preferred-guarded transition was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum PreferredCovenantError {
    #[error(
        "preferred dividends paid ({}) exceed contractual entitlement plus arrears ({})",
        paid.amount(),
        due.amount()
    )]
    PreferredOverpayment {
        paid: NonNegativeMoney,
        due: NonNegativeMoney,
    },
    #[error(
        "common dividends or repurchases are blocked while cumulative preferred arrears of {} remain unpaid",
        unpaid_arrears.amount()
    )]
    CommonDistributionBlockedByPreferredArrears { unpaid_arrears: NonNegativeMoney },
    #[error(transparent)]
    Transition(#[from] InadmissibleTransition),
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Whether a projected [`FirmFundamentalState::cash_assets()`] balance already
/// excludes restricted cash or combines restricted and unrestricted cash.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RestrictedCashConvention {
    /// `cash_assets()` already represents unrestricted cash only (matching
    /// canonical `scuro` / `clero` / `claro` hydration from `CashAssets` and
    /// separate `RestrictedCash`), so no duplicate restricted-cash carve-out is
    /// deducted from `cash_assets()`.
    ExcludedFromCashAssets,
    /// `cash_assets()` combines unrestricted and restricted cash, so
    /// `restricted_cash_encumbrance` must be carved out of `cash_assets()`
    /// before surplus-cash and going-concern liquidation calculations.
    IncludedInCashAssets,
}

/// Where ASC 842 / IFRS 16 capitalized lease liabilities are recorded on the
/// projected [`FirmFundamentalState`] balance sheet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CapitalizedLeaseBalanceSheetPlacement {
    /// Capitalized lease liabilities are already included inside
    /// `short_term_debt()` and/or `long_term_debt()`, requiring no incremental
    /// enterprise or liquidation deduction.
    IncludedInFinancialDebt,
    /// Capitalized lease liabilities are recorded inside
    /// `other_non_current_liabilities()` (already deducted in balance-sheet
    /// liquidation, but omitted from `short_term_debt() + long_term_debt()`
    /// in enterprise prior claims).
    RecordedInOtherNonCurrentLiabilities,
}

/// Where underfunded pension liabilities are recorded on the projected
/// [`FirmFundamentalState`] balance sheet.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PensionLiabilityBalanceSheetPlacement {
    /// Underfunded pension liabilities are not yet included in
    /// `other_non_current_liabilities()`, so they are deducted from both
    /// enterprise value and adjusted liquidation value.
    OffBalanceSheetIncremental,
    /// Underfunded pension liabilities are already recorded inside
    /// `other_non_current_liabilities()` (already deducted in balance-sheet
    /// liquidation, but omitted from `short_term_debt() + long_term_debt()`
    /// in enterprise prior claims).
    RecordedInOtherNonCurrentLiabilities,
}

/// Named-field specification for [`TerminalStructureAdjustments`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TerminalStructureAdjustmentsSpec {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub non_operating_investments: NonNegativeMoney,
    /// Non-lease financial debt (`subsidiary_debt + parent_debt`) asserted to
    /// be covered inside balance-sheet `short_term_debt() + long_term_debt()`
    /// (net of any liquidity-insolvency settlement `cash_shortfall`).
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub covered_financial_debt: NonNegativeMoney,
    /// Senior equity claims (`non_controlling_interest + preferred_equity_effective_par`)
    /// asserted to be covered inside balance-sheet `prior_equity_claims()`.
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub covered_prior_equity_claims: NonNegativeMoney,
    /// Capitalized lease liabilities claimed to live inside balance-sheet
    /// `short_term_debt() + long_term_debt()` (net of any insolvency
    /// `cash_shortfall`); validated jointly with `covered_financial_debt`
    /// without double-deducting.
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub financial_debt_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub off_balance_sheet_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub other_non_current_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub off_balance_sheet_pension_liability: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub other_non_current_pension_liability: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub cumulative_preferred_arrears: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub restricted_cash_encumbrance: NonNegativeMoney,
}

/// Incremental corporate-structure adjustments layered onto a projected
/// [`FirmFundamentalState`] without double-counting balance-sheet debt,
/// aggregate `prior_equity_claims`, or `other_non_current_liabilities`.
///
/// Retains covered financial-debt claims, covered prior-equity claims, and
/// explicit balance-sheet placement for capitalized leases and underfunded
/// pensions so contradictory overlays fail closed on both going-concern and
/// insolvent trajectories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TerminalStructureAdjustments {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    non_operating_investments: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    covered_financial_debt: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    covered_prior_equity_claims: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    financial_debt_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    off_balance_sheet_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    other_non_current_lease_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    off_balance_sheet_pension_liability: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    other_non_current_pension_liability: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    cumulative_preferred_arrears: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    restricted_cash_encumbrance: NonNegativeMoney,
}

impl<'de> Deserialize<'de> for TerminalStructureAdjustments {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = TerminalStructureAdjustmentsSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

impl TerminalStructureAdjustments {
    /// Construct validated single-currency terminal corporate adjustments.
    ///
    /// # Errors
    /// Returns [`MoneyError::CurrencyMismatch`] when any field currency differs.
    pub fn try_new(spec: TerminalStructureAdjustmentsSpec) -> Result<Self, MoneyError> {
        let expected = spec.non_operating_investments.currency();
        for actual in [
            spec.covered_financial_debt.currency(),
            spec.covered_prior_equity_claims.currency(),
            spec.financial_debt_lease_liabilities.currency(),
            spec.off_balance_sheet_lease_liabilities.currency(),
            spec.other_non_current_lease_liabilities.currency(),
            spec.off_balance_sheet_pension_liability.currency(),
            spec.other_non_current_pension_liability.currency(),
            spec.cumulative_preferred_arrears.currency(),
            spec.restricted_cash_encumbrance.currency(),
        ] {
            ensure_same_currency(expected, actual)?;
        }
        Ok(Self {
            non_operating_investments: spec.non_operating_investments,
            covered_financial_debt: spec.covered_financial_debt,
            covered_prior_equity_claims: spec.covered_prior_equity_claims,
            financial_debt_lease_liabilities: spec.financial_debt_lease_liabilities,
            off_balance_sheet_lease_liabilities: spec.off_balance_sheet_lease_liabilities,
            other_non_current_lease_liabilities: spec.other_non_current_lease_liabilities,
            off_balance_sheet_pension_liability: spec.off_balance_sheet_pension_liability,
            other_non_current_pension_liability: spec.other_non_current_pension_liability,
            cumulative_preferred_arrears: spec.cumulative_preferred_arrears,
            restricted_cash_encumbrance: spec.restricted_cash_encumbrance,
        })
    }

    /// Derive incremental and covered-balance validation adjustments from a
    /// validated `scuro` [`CorporateStructureLayer`] using explicit
    /// cash-inclusion, capitalized-lease placement, and pension-placement
    /// conventions so no claim or cash balance is double-counted, dropped, or
    /// unvalidated.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact addition of `non_controlling_interest`
    /// and `preferred_equity_effective_par` exceeds `Decimal` precision.
    pub fn from_corporate_structure_layer(
        layer: &CorporateStructureLayer,
        cash_convention: RestrictedCashConvention,
        lease_placement: CapitalizedLeaseBalanceSheetPlacement,
        pension_placement: PensionLiabilityBalanceSheetPlacement,
    ) -> Result<Self, MoneyError> {
        let currency = layer.currency();
        let zero = NonNegativeMoney::zero(currency);
        let covered_prior_equity_claims = clamp_non_negative(checked_sum(
            layer.non_controlling_interest().money(),
            [layer.preferred_equity_effective_par().money()],
        )?);
        let (
            financial_debt_lease_liabilities,
            off_balance_sheet_lease_liabilities,
            other_non_current_lease_liabilities,
        ) = match (layer.lease_regime(), lease_placement) {
            (LeaseAccountingRegime::PreCapitalizationOffBalanceSheet, _) => {
                (zero, layer.lease_liabilities(), zero)
            }
            (
                LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
                CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
            ) => (layer.lease_liabilities(), zero, zero),
            (
                LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
                CapitalizedLeaseBalanceSheetPlacement::RecordedInOtherNonCurrentLiabilities,
            ) => (zero, zero, layer.lease_liabilities()),
        };
        let (off_balance_sheet_pension_liability, other_non_current_pension_liability) =
            match pension_placement {
                PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental => {
                    (layer.underfunded_pension_liability(), zero)
                }
                PensionLiabilityBalanceSheetPlacement::RecordedInOtherNonCurrentLiabilities => {
                    (zero, layer.underfunded_pension_liability())
                }
            };
        let restricted_cash_encumbrance = match cash_convention {
            RestrictedCashConvention::ExcludedFromCashAssets => zero,
            RestrictedCashConvention::IncludedInCashAssets => layer.restricted_cash(),
        };
        Ok(Self {
            non_operating_investments: layer.total_non_operating_investments(),
            covered_financial_debt: layer.total_financial_debt(),
            covered_prior_equity_claims,
            financial_debt_lease_liabilities,
            off_balance_sheet_lease_liabilities,
            other_non_current_lease_liabilities,
            off_balance_sheet_pension_liability,
            other_non_current_pension_liability,
            cumulative_preferred_arrears: layer.cumulative_preferred_arrears(),
            restricted_cash_encumbrance,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.non_operating_investments.currency()
    }

    #[must_use]
    pub const fn non_operating_investments(self) -> NonNegativeMoney {
        self.non_operating_investments
    }

    #[must_use]
    pub const fn covered_financial_debt(self) -> NonNegativeMoney {
        self.covered_financial_debt
    }

    #[must_use]
    pub const fn covered_prior_equity_claims(self) -> NonNegativeMoney {
        self.covered_prior_equity_claims
    }

    #[must_use]
    pub const fn financial_debt_lease_liabilities(self) -> NonNegativeMoney {
        self.financial_debt_lease_liabilities
    }

    #[must_use]
    pub const fn off_balance_sheet_lease_liabilities(self) -> NonNegativeMoney {
        self.off_balance_sheet_lease_liabilities
    }

    #[must_use]
    pub const fn other_non_current_lease_liabilities(self) -> NonNegativeMoney {
        self.other_non_current_lease_liabilities
    }

    #[must_use]
    pub const fn off_balance_sheet_pension_liability(self) -> NonNegativeMoney {
        self.off_balance_sheet_pension_liability
    }

    #[must_use]
    pub const fn other_non_current_pension_liability(self) -> NonNegativeMoney {
        self.other_non_current_pension_liability
    }

    #[must_use]
    pub const fn cumulative_preferred_arrears(self) -> NonNegativeMoney {
        self.cumulative_preferred_arrears
    }

    #[must_use]
    pub const fn restricted_cash_encumbrance(self) -> NonNegativeMoney {
        self.restricted_cash_encumbrance
    }

    pub(crate) fn with_simulated_preferred_arrears(
        base: Option<Self>,
        terminal_arrears: NonNegativeMoney,
    ) -> Result<Option<Self>, MoneyError> {
        match base {
            None => {
                if terminal_arrears.amount().is_zero() {
                    Ok(None)
                } else {
                    let zero = NonNegativeMoney::zero(terminal_arrears.currency());
                    Ok(Some(Self {
                        non_operating_investments: zero,
                        covered_financial_debt: zero,
                        covered_prior_equity_claims: zero,
                        financial_debt_lease_liabilities: zero,
                        off_balance_sheet_lease_liabilities: zero,
                        other_non_current_lease_liabilities: zero,
                        off_balance_sheet_pension_liability: zero,
                        other_non_current_pension_liability: zero,
                        cumulative_preferred_arrears: terminal_arrears,
                        restricted_cash_encumbrance: zero,
                    }))
                }
            }
            Some(mut adj) => {
                ensure_same_currency(adj.currency(), terminal_arrears.currency())?;
                adj.cumulative_preferred_arrears = terminal_arrears;
                Ok(Some(adj))
            }
        }
    }
}

/// Which capital-structure-neutral operating flow [`EnterpriseValuationLens`]
/// capitalizes into operating enterprise value.
///
/// Every variant excludes one-off `non_operating_cash_items`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum OperatingEarningPowerMetric {
    RecurringEbit,
    PreTaxOwnerEarnings,
    EbitdaLessCapex,
}

impl OperatingEarningPowerMetric {
    pub(crate) fn select(
        self,
        transition: &AdmissiblePeriodTransition,
    ) -> Result<Money, MoneyError> {
        match self {
            Self::RecurringEbit => Ok(transition.recurring_ebit()),
            Self::PreTaxOwnerEarnings => transition.pre_tax_owner_earnings(),
            Self::EbitdaLessCapex => transition.ebitda_less_capex(),
        }
    }
}

/// Named-field specification for [`EnterpriseValuationLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnterpriseValuationLensSpec {
    pub operating_metric: OperatingEarningPowerMetric,
    #[serde(with = "crate::exact_decimal")]
    pub enterprise_multiplier: Decimal,
    #[serde(with = "crate::exact_decimal")]
    pub discount_factor_per_period: Decimal,
    /// Minimum non-creditable operating till-cash ratio against terminal
    /// revenue (`surplus_unrestricted_cash = max(0, unrestricted_cash - required_operating_cash)`).
    /// Limits surplus-cash credit to cash above this floor without charging a
    /// synthetic funding deficit when terminal cash operates below the ratio.
    pub operating_cash_to_revenue_ratio: RealizationFactor,
    /// Retained realization fraction in `0..=1` multiplied directly by surplus
    /// unrestricted cash (`RealizationFactor::ONE` credits 100% of surplus
    /// cash with no agency discount; `RealizationFactor::ZERO` assigns zero
    /// equity value to retained surplus cash; e.g. `0.50` applies a 50%
    /// retention discount).
    pub surplus_cash_agency_haircut: RealizationFactor,
    pub non_operating_investment_realization: RealizationFactor,
    pub liquidation_schedule: LiquidationRealizationSchedule,
    pub terminal_floor_policy: TerminalFloorPolicy,
}

/// Explicit enterprise-first appraisal lens separating operating enterprise
/// value, required operating cash, agency-discounted surplus cash (Graham and
/// Dodd, Ch. 29 and Ch. 44), realized *mochiai* non-operating investments, and
/// full senior claim deductions (Geoff Gannon and Verdad Capital).
///
/// No valuation multiple, discount factor, till-cash ratio, or agency haircut
/// is hard-coded; callers supply every parameter explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct EnterpriseValuationLens {
    operating_metric: OperatingEarningPowerMetric,
    #[serde(with = "crate::exact_decimal")]
    enterprise_multiplier: Decimal,
    #[serde(with = "crate::exact_decimal")]
    discount_factor_per_period: Decimal,
    operating_cash_to_revenue_ratio: RealizationFactor,
    surplus_cash_agency_haircut: RealizationFactor,
    non_operating_investment_realization: RealizationFactor,
    liquidation_schedule: LiquidationRealizationSchedule,
    terminal_floor_policy: TerminalFloorPolicy,
}

impl<'de> Deserialize<'de> for EnterpriseValuationLens {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = EnterpriseValuationLensSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

impl EnterpriseValuationLens {
    /// Construct a validated enterprise valuation lens.
    ///
    /// Requires `enterprise_multiplier > 0` and
    /// `0 < discount_factor_per_period <= 1`.
    ///
    /// # Errors
    /// Returns [`InvalidValuationLens`] when multiplier or discount factor
    /// violates its domain.
    pub fn try_new(spec: EnterpriseValuationLensSpec) -> Result<Self, InvalidValuationLens> {
        if spec.enterprise_multiplier <= Decimal::ZERO {
            return Err(InvalidValuationLens::NonPositiveMultiplier);
        }
        if spec.discount_factor_per_period <= Decimal::ZERO
            || spec.discount_factor_per_period > Decimal::ONE
        {
            return Err(InvalidValuationLens::InvalidDiscountFactor);
        }
        Ok(Self {
            operating_metric: spec.operating_metric,
            enterprise_multiplier: spec.enterprise_multiplier,
            discount_factor_per_period: spec.discount_factor_per_period,
            operating_cash_to_revenue_ratio: spec.operating_cash_to_revenue_ratio,
            surplus_cash_agency_haircut: spec.surplus_cash_agency_haircut,
            non_operating_investment_realization: spec.non_operating_investment_realization,
            liquidation_schedule: spec.liquidation_schedule,
            terminal_floor_policy: spec.terminal_floor_policy,
        })
    }

    #[must_use]
    pub const fn operating_metric(self) -> OperatingEarningPowerMetric {
        self.operating_metric
    }

    #[must_use]
    pub const fn enterprise_multiplier(self) -> Decimal {
        self.enterprise_multiplier
    }

    #[must_use]
    pub const fn discount_factor_per_period(self) -> Decimal {
        self.discount_factor_per_period
    }

    #[must_use]
    pub const fn operating_cash_to_revenue_ratio(self) -> RealizationFactor {
        self.operating_cash_to_revenue_ratio
    }

    #[must_use]
    pub const fn surplus_cash_agency_haircut(self) -> RealizationFactor {
        self.surplus_cash_agency_haircut
    }

    #[must_use]
    pub const fn non_operating_investment_realization(self) -> RealizationFactor {
        self.non_operating_investment_realization
    }

    #[must_use]
    pub const fn liquidation_schedule(self) -> LiquidationRealizationSchedule {
        self.liquidation_schedule
    }

    #[must_use]
    pub const fn terminal_floor_policy(self) -> TerminalFloorPolicy {
        self.terminal_floor_policy
    }
}

/// Enterprise-first valuation summary for one [`FundamentalTrajectory`].
///
/// Going-concern earning-power fields (`average_operating_earning_power`,
/// `operating_enterprise_value`, `total_prior_claims`, and
/// `enterprise_implied_terminal_equity`) are `Some(...)` only when the
/// trajectory is [`TrajectoryStatus::GoingConcern`] and the lens policy
/// evaluates earning power (`EarningPowerOnly` or
/// `MaxOfEarningPowerAndLiquidation`). They are `None` on
/// [`TrajectoryStatus::LiquidityInsolvency`] or
/// [`TerminalFloorPolicy::LiquidationFloorOnly`] paths so unused earning-power
/// multiplications cannot reject representable liquidation settlements.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct EnterpriseTrajectoryValuation {
    status: TrajectoryStatus,
    pv_common_cash_distributions: Money,
    average_operating_earning_power: Option<Money>,
    operating_enterprise_value: Option<NonNegativeMoney>,
    required_operating_cash: NonNegativeMoney,
    surplus_unrestricted_cash: NonNegativeMoney,
    realized_surplus_cash: NonNegativeMoney,
    realized_non_operating_investments: NonNegativeMoney,
    total_prior_claims: Option<NonNegativeMoney>,
    enterprise_implied_terminal_equity: Option<NonNegativeMoney>,
    adjusted_terminal_liquidating_value: Money,
    intrinsic_equity_value: NonNegativeMoney,
}

impl EnterpriseTrajectoryValuation {
    /// Value `trajectory` under `lens` with optional incremental and
    /// claim-coverage [`TerminalStructureAdjustments`].
    ///
    /// On both [`TrajectoryStatus::GoingConcern`] and
    /// [`TrajectoryStatus::LiquidityInsolvency`] paths, validates that
    /// balance-sheet financial debt (net of any insolvency settlement
    /// `cash_shortfall`), `prior_equity_claims`, and
    /// `other_non_current_liabilities` cover all declared in-balance claims.
    /// Operating earning-power averaging and enterprise-multiple capitalization
    /// are deferred and run only on going-concern paths whose
    /// [`TerminalFloorPolicy`] requires earning power. On going-concern paths,
    /// fails closed with
    /// [`EnterpriseValuationError::RestrictedCashExceedsTotalCash`] if
    /// `restricted_cash_encumbrance` exceeds `terminal_state.cash_assets()`.
    /// On insolvency paths, fails closed with
    /// [`EnterpriseValuationError::RestrictedCashIncompatibleWithInsolvencySettlement`]
    /// if `restricted_cash_encumbrance` is nonzero, and reconciles base
    /// liquidation, non-operating investments, incremental prior claims, and
    /// failed-period common cash flows in one wide sum before rounding and
    /// flooring settlement equity.
    ///
    /// # Errors
    /// Returns [`EnterpriseValuationError`] on currency mismatch, contradictory
    /// claim-coverage or restricted-cash overlays, liquidation error, or
    /// arithmetic overflow.
    pub fn evaluate(
        trajectory: &FundamentalTrajectory,
        lens: EnterpriseValuationLens,
        adjustments: Option<TerminalStructureAdjustments>,
    ) -> Result<Self, EnterpriseValuationError> {
        let currency = trajectory.initial_state().currency();
        let adj = resolve_terminal_adjustments(currency, adjustments)?;
        let needs_earning_power = matches!(trajectory.status(), TrajectoryStatus::GoingConcern)
            && !matches!(
                lens.terminal_floor_policy,
                TerminalFloorPolicy::LiquidationFloorOnly
            );
        let (pv_distributions, mut discount, average_operating_earning_power) =
            discount_and_average_operating_power(trajectory, lens, currency, needs_earning_power)?;

        let operating_enterprise_value = average_operating_earning_power
            .map(|avg| -> Result<NonNegativeMoney, MoneyError> {
                if avg.amount() <= Decimal::ZERO {
                    Ok(NonNegativeMoney::zero(currency))
                } else {
                    Ok(clamp_non_negative(round_money_mul(
                        avg,
                        lens.enterprise_multiplier,
                        currency,
                    )?))
                }
            })
            .transpose()?;

        let terminal_components = compute_terminal_enterprise_components(
            trajectory,
            lens,
            adj,
            operating_enterprise_value,
            currency,
        )?;
        let (base_liq, adjusted_terminal_liquidating_value) = compute_adjusted_liquidation(
            trajectory,
            lens,
            adj,
            terminal_components.realized_non_operating_investments,
            terminal_components.incremental_prior_claims,
            currency,
        )?;

        let terminal_equity = match trajectory.status() {
            TrajectoryStatus::LiquidityInsolvency { .. } => {
                discount =
                    checked_decimal_mul(discount, lens.discount_factor_per_period, currency)?;
                let failed_common_flow = trajectory
                    .settlement_net_common_cash_distribution()
                    .unwrap_or_else(|| Money::zero(currency));
                // Accumulate base liquidation, realized non-operating investments,
                // incremental prior claims, and failed-period common cash flow in
                // one wide sum before rounding so large offsetting common flows
                // preserve exact settlement conservation.
                let signed_settlement = sum_decimals_rounded(
                    [
                        base_liq.amount(),
                        terminal_components
                            .realized_non_operating_investments
                            .amount(),
                        -terminal_components.incremental_prior_claims.amount(),
                        failed_common_flow.amount(),
                    ],
                    currency,
                )?;
                clamp_non_negative(signed_settlement)
            }
            TrajectoryStatus::GoingConcern => {
                let liq_equity = clamp_non_negative(adjusted_terminal_liquidating_value);
                match (
                    lens.terminal_floor_policy,
                    terminal_components.enterprise_implied_terminal_equity,
                ) {
                    (TerminalFloorPolicy::LiquidationFloorOnly, _) | (_, None) => liq_equity,
                    (TerminalFloorPolicy::EarningPowerOnly, Some(ep_equity)) => ep_equity,
                    (TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation, Some(ep_equity)) => {
                        if ep_equity.amount() >= liq_equity.amount() {
                            ep_equity
                        } else {
                            liq_equity
                        }
                    }
                }
            }
        };

        let pv_terminal = round_money_mul(terminal_equity.money(), discount, currency)?;
        let total_value_amt =
            checked_decimal_add_rounded(pv_distributions.amount(), pv_terminal.amount(), currency)?;
        let intrinsic_equity_value = clamp_non_negative(Money::new(total_value_amt, currency));

        Ok(Self {
            status: trajectory.status(),
            pv_common_cash_distributions: pv_distributions,
            average_operating_earning_power,
            operating_enterprise_value,
            required_operating_cash: terminal_components.required_operating_cash,
            surplus_unrestricted_cash: terminal_components.surplus_unrestricted_cash,
            realized_surplus_cash: terminal_components.realized_surplus_cash,
            realized_non_operating_investments: terminal_components
                .realized_non_operating_investments,
            total_prior_claims: terminal_components.total_prior_claims,
            enterprise_implied_terminal_equity: terminal_components
                .enterprise_implied_terminal_equity,
            adjusted_terminal_liquidating_value,
            intrinsic_equity_value,
        })
    }

    #[must_use]
    pub const fn status(self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn pv_common_cash_distributions(self) -> Money {
        self.pv_common_cash_distributions
    }

    #[must_use]
    pub const fn average_operating_earning_power(self) -> Option<Money> {
        self.average_operating_earning_power
    }

    #[must_use]
    pub const fn operating_enterprise_value(self) -> Option<NonNegativeMoney> {
        self.operating_enterprise_value
    }

    #[must_use]
    pub const fn required_operating_cash(self) -> NonNegativeMoney {
        self.required_operating_cash
    }

    #[must_use]
    pub const fn surplus_unrestricted_cash(self) -> NonNegativeMoney {
        self.surplus_unrestricted_cash
    }

    #[must_use]
    pub const fn realized_surplus_cash(self) -> NonNegativeMoney {
        self.realized_surplus_cash
    }

    #[must_use]
    pub const fn realized_non_operating_investments(self) -> NonNegativeMoney {
        self.realized_non_operating_investments
    }

    #[must_use]
    pub const fn total_prior_claims(self) -> Option<NonNegativeMoney> {
        self.total_prior_claims
    }

    #[must_use]
    pub const fn enterprise_implied_terminal_equity(self) -> Option<NonNegativeMoney> {
        self.enterprise_implied_terminal_equity
    }

    #[must_use]
    pub const fn adjusted_terminal_liquidating_value(self) -> Money {
        self.adjusted_terminal_liquidating_value
    }

    #[must_use]
    pub const fn intrinsic_equity_value(self) -> NonNegativeMoney {
        self.intrinsic_equity_value
    }
}

/// Distributional intrinsic-value summary produced by [`EnterpriseValuationLens`]
/// across a coherent [`TrajectoryEnsemble`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnterpriseIntrinsicValueDistribution {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    sample_count: usize,
    going_concern_count: usize,
    insolvent_count: usize,
    minimum: NonNegativeMoney,
    p10: NonNegativeMoney,
    p25: NonNegativeMoney,
    median: NonNegativeMoney,
    p75: NonNegativeMoney,
    p90: NonNegativeMoney,
    maximum: NonNegativeMoney,
    interquartile_range: NonNegativeMoney,
    full_range: NonNegativeMoney,
    operating_ev_median: Option<NonNegativeMoney>,
    adjusted_liquidating_value_median: Money,
}

impl EnterpriseIntrinsicValueDistribution {
    /// Summarize `ensemble` under `lens` and optional incremental
    /// [`TerminalStructureAdjustments`].
    ///
    /// # Errors
    /// Returns [`EnterpriseValuationError`] if any trajectory fails enterprise
    /// appraisal.
    pub fn from_ensemble(
        ensemble: &TrajectoryEnsemble,
        lens: EnterpriseValuationLens,
        adjustments: Option<TerminalStructureAdjustments>,
    ) -> Result<Self, EnterpriseValuationError> {
        let mut valuations = Vec::with_capacity(ensemble.trajectories().len());
        for trajectory in ensemble.trajectories() {
            valuations.push(EnterpriseTrajectoryValuation::evaluate(
                trajectory,
                lens,
                adjustments,
            )?);
        }
        Self::from_valuations(ensemble, &valuations)
    }

    pub(crate) fn from_valuations(
        ensemble: &TrajectoryEnsemble,
        valuations: &[EnterpriseTrajectoryValuation],
    ) -> Result<Self, EnterpriseValuationError> {
        let currency = ensemble.currency();
        let n = valuations.len();
        let mut equity_values = Vec::with_capacity(n);
        let mut ev_values = Vec::with_capacity(n);
        let mut liq_values = Vec::with_capacity(n);
        let mut going_concern_count = 0_usize;
        let mut insolvent_count = 0_usize;

        for &val in valuations {
            if matches!(val.status(), TrajectoryStatus::GoingConcern) {
                going_concern_count += 1;
            } else {
                insolvent_count += 1;
            }
            equity_values.push(val.intrinsic_equity_value());
            if let Some(ev) = val.operating_enterprise_value() {
                ev_values.push(ev);
            }
            liq_values.push(val.adjusted_terminal_liquidating_value());
        }

        equity_values.sort_by_key(|v| v.amount());
        ev_values.sort_by_key(|v| v.amount());
        liq_values.sort_by_key(|v| v.amount());

        let minimum = equity_values[0];
        let p10 = nearest_rank(&equity_values, 10);
        let p25 = nearest_rank(&equity_values, 25);
        let median = nearest_rank(&equity_values, 50);
        let p75 = nearest_rank(&equity_values, 75);
        let p90 = nearest_rank(&equity_values, 90);
        let maximum = equity_values[equity_values.len() - 1];

        let iqr_amt = checked_decimal_sub_rounded(p75.amount(), p25.amount(), currency)?;
        let interquartile_range = clamp_non_negative(Money::new(iqr_amt, currency));
        let full_amt = checked_decimal_sub_rounded(maximum.amount(), minimum.amount(), currency)?;
        let full_range = clamp_non_negative(Money::new(full_amt, currency));
        let operating_ev_median = if ev_values.is_empty() {
            None
        } else {
            Some(nearest_rank(&ev_values, 50))
        };

        Ok(Self {
            firm: ensemble.firm().clone(),
            cutoff: ensemble.cutoff(),
            currency,
            basis: ensemble.basis(),
            sample_count: n,
            going_concern_count,
            insolvent_count,
            minimum,
            p10,
            p25,
            median,
            p75,
            p90,
            maximum,
            interquartile_range,
            full_range,
            operating_ev_median,
            adjusted_liquidating_value_median: nearest_rank(&liq_values, 50),
        })
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub const fn sample_count(&self) -> usize {
        self.sample_count
    }

    #[must_use]
    pub const fn going_concern_count(&self) -> usize {
        self.going_concern_count
    }

    #[must_use]
    pub const fn insolvent_count(&self) -> usize {
        self.insolvent_count
    }

    #[must_use]
    pub const fn minimum(&self) -> NonNegativeMoney {
        self.minimum
    }

    #[must_use]
    pub const fn p10(&self) -> NonNegativeMoney {
        self.p10
    }

    #[must_use]
    pub const fn p25(&self) -> NonNegativeMoney {
        self.p25
    }

    #[must_use]
    pub const fn median(&self) -> NonNegativeMoney {
        self.median
    }

    #[must_use]
    pub const fn p75(&self) -> NonNegativeMoney {
        self.p75
    }

    #[must_use]
    pub const fn p90(&self) -> NonNegativeMoney {
        self.p90
    }

    #[must_use]
    pub const fn maximum(&self) -> NonNegativeMoney {
        self.maximum
    }

    #[must_use]
    pub const fn interquartile_range(&self) -> NonNegativeMoney {
        self.interquartile_range
    }

    #[must_use]
    pub const fn full_range(&self) -> NonNegativeMoney {
        self.full_range
    }

    /// Median operating enterprise value across going-concern paths whose
    /// policy evaluated operating earning power; `None` when no path evaluated
    /// operating EV (e.g. `LiquidationFloorOnly` or all-insolvent ensembles).
    #[must_use]
    pub const fn operating_ev_median(&self) -> Option<NonNegativeMoney> {
        self.operating_ev_median
    }

    #[must_use]
    pub const fn adjusted_liquidating_value_median(&self) -> Money {
        self.adjusted_liquidating_value_median
    }
}

/// Why enterprise-first valuation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum EnterpriseValuationError {
    #[error(
        "restricted cash encumbrance ({}) exceeds terminal total cash ({})",
        restricted.amount(),
        total_cash.amount()
    )]
    RestrictedCashExceedsTotalCash {
        restricted: NonNegativeMoney,
        total_cash: NonNegativeMoney,
    },
    #[error(
        "nonzero included-cash restricted encumbrance ({}) is incompatible with liquidity-insolvency settlement because settlement exhausts cash_assets uniformly",
        restricted.amount()
    )]
    RestrictedCashIncompatibleWithInsolvencySettlement { restricted: NonNegativeMoney },
    #[error(
        "claimed financial debt and included leases ({}) exceed terminal pre-settlement financial debt ({})",
        claimed.amount(),
        financial_debt.amount()
    )]
    FinancialDebtClaimsExceedBalance {
        claimed: NonNegativeMoney,
        financial_debt: NonNegativeMoney,
    },
    #[error(
        "claimed prior equity claims ({}) exceed terminal prior equity claims ({})",
        claimed.amount(),
        prior_equity_claims.amount()
    )]
    PriorEquityClaimsExceedBalance {
        claimed: NonNegativeMoney,
        prior_equity_claims: NonNegativeMoney,
    },
    #[error(
        "other-non-current lease and pension claims ({}) exceed terminal other non-current liabilities ({})",
        claimed.amount(),
        other_non_current_liabilities.amount()
    )]
    OtherNonCurrentClaimsExceedBalance {
        claimed: NonNegativeMoney,
        other_non_current_liabilities: NonNegativeMoney,
    },
    #[error(transparent)]
    Liquidation(#[from] LiquidationValuationError),
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Why annual capital-discipline or zombie-regime diagnostics failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CapitalDisciplineError {
    #[error(
        "capital-discipline summary requires annual fiscal periods ({MIN_ANNUAL_PERIOD_DAYS}..={MAX_ANNUAL_PERIOD_DAYS} days); period {period:?} spans {duration_days} days"
    )]
    NonAnnualPeriod {
        period: FiscalPeriod,
        duration_days: i64,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Verdad Capital deleveraging, owner-earnings, and zombie-regime diagnostics
/// for one [`FundamentalTrajectory`].
///
/// Consecutive deleveraging and sub-1x interest-coverage streaks require
/// contiguous fiscal periods (`prev.end().next_day() == Some(curr.start())`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TrajectoryDeleveragingSummary {
    status: TrajectoryStatus,
    completed_periods: usize,
    cumulative_net_debt_paydown: Money,
    cumulative_ebitda_less_capex: Money,
    cumulative_pre_tax_owner_earnings: Money,
    deleveraging_periods: usize,
    max_consecutive_deleveraging_periods: usize,
    terminal_consecutive_deleveraging_periods: usize,
    max_consecutive_sub_1x_interest_periods: usize,
    entered_zombie_regime: bool,
    net_deleveraged: bool,
}

impl TrajectoryDeleveragingSummary {
    /// Summarize cumulative deleveraging, cash generation, and zombie-firm
    /// incidence over an annual `trajectory` using an explicit
    /// [`ZombieStreakThreshold`].
    ///
    /// # Errors
    /// Returns [`CapitalDisciplineError::NonAnnualPeriod`] if any completed
    /// transition period or insolvency `failed_period` falls outside annual
    /// duration bounds (`MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS`), or
    /// [`CapitalDisciplineError::Arithmetic`] if exact cumulative totals
    /// overflow `Decimal`.
    pub fn from_trajectory(
        trajectory: &FundamentalTrajectory,
        zombie_threshold: ZombieStreakThreshold,
    ) -> Result<Self, CapitalDisciplineError> {
        let currency = trajectory.initial_state().currency();
        let transitions = trajectory.transitions();

        let mut paydown_terms = Vec::with_capacity(transitions.len());
        let mut ebitda_capex_terms = Vec::with_capacity(transitions.len());
        let mut pre_tax_oe_terms = Vec::with_capacity(transitions.len());

        let mut deleveraging_periods = 0_usize;
        let mut curr_delev_streak = 0_usize;
        let mut max_delev_streak = 0_usize;
        let mut curr_zombie_streak = 0_usize;
        let mut max_zombie_streak = 0_usize;

        for (idx, step) in transitions.iter().enumerate() {
            let period = step.period();
            validate_annual_period(period)?;
            let contiguous =
                idx > 0 && transitions[idx - 1].period().end().next_day() == Some(period.start());
            let net_debt_paydown = step.net_debt_paydown()?;
            let ebitda_less_capex = step.ebitda_less_capex()?;
            let pre_tax_owner_earnings = step.pre_tax_owner_earnings()?;
            paydown_terms.push(net_debt_paydown.amount());
            ebitda_capex_terms.push(ebitda_less_capex.amount());
            pre_tax_oe_terms.push(pre_tax_owner_earnings.amount());

            if net_debt_paydown.amount() > Decimal::ZERO {
                deleveraging_periods += 1;
                curr_delev_streak = if contiguous { curr_delev_streak + 1 } else { 1 };
                max_delev_streak = max_delev_streak.max(curr_delev_streak);
            } else {
                curr_delev_streak = 0;
            }

            let ending = step.ending();
            let has_debt = ending.short_term_debt().amount() > Decimal::ZERO
                || ending.long_term_debt().amount() > Decimal::ZERO;
            let interest = step.proposal().fixed_interest_expense.amount();
            let sub_1x =
                has_debt && interest > Decimal::ZERO && step.recurring_ebit().amount() < interest;
            if sub_1x {
                curr_zombie_streak = if contiguous {
                    curr_zombie_streak + 1
                } else {
                    1
                };
                max_zombie_streak = max_zombie_streak.max(curr_zombie_streak);
            } else {
                curr_zombie_streak = 0;
            }
        }

        if let TrajectoryStatus::LiquidityInsolvency { failed_period, .. } = trajectory.status() {
            validate_annual_period(failed_period)?;
        }

        let cumulative_net_debt_paydown = sum_decimals_money(&paydown_terms, currency)?;
        let cumulative_ebitda_less_capex = sum_decimals_money(&ebitda_capex_terms, currency)?;
        let cumulative_pre_tax_owner_earnings = sum_decimals_money(&pre_tax_oe_terms, currency)?;

        Ok(Self {
            status: trajectory.status(),
            completed_periods: transitions.len(),
            cumulative_net_debt_paydown,
            cumulative_ebitda_less_capex,
            cumulative_pre_tax_owner_earnings,
            deleveraging_periods,
            max_consecutive_deleveraging_periods: max_delev_streak,
            terminal_consecutive_deleveraging_periods: curr_delev_streak,
            max_consecutive_sub_1x_interest_periods: max_zombie_streak,
            entered_zombie_regime: max_zombie_streak >= zombie_threshold.years(),
            net_deleveraged: cumulative_net_debt_paydown.amount() > Decimal::ZERO,
        })
    }

    #[must_use]
    pub const fn status(self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn completed_periods(self) -> usize {
        self.completed_periods
    }

    #[must_use]
    pub const fn cumulative_net_debt_paydown(self) -> Money {
        self.cumulative_net_debt_paydown
    }

    #[must_use]
    pub const fn cumulative_ebitda_less_capex(self) -> Money {
        self.cumulative_ebitda_less_capex
    }

    #[must_use]
    pub const fn cumulative_pre_tax_owner_earnings(self) -> Money {
        self.cumulative_pre_tax_owner_earnings
    }

    #[must_use]
    pub const fn deleveraging_periods(self) -> usize {
        self.deleveraging_periods
    }

    #[must_use]
    pub const fn max_consecutive_deleveraging_periods(self) -> usize {
        self.max_consecutive_deleveraging_periods
    }

    #[must_use]
    pub const fn terminal_consecutive_deleveraging_periods(self) -> usize {
        self.terminal_consecutive_deleveraging_periods
    }

    #[must_use]
    pub const fn max_consecutive_sub_1x_interest_periods(self) -> usize {
        self.max_consecutive_sub_1x_interest_periods
    }

    #[must_use]
    pub const fn entered_zombie_regime(self) -> bool {
        self.entered_zombie_regime
    }

    #[must_use]
    pub const fn net_deleveraged(self) -> bool {
        self.net_deleveraged
    }
}

/// Distributional capital-discipline and deleveraging summary across a
/// [`TrajectoryEnsemble`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnsembleCapitalDisciplineDistribution {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    sample_count: usize,
    going_concern_count: usize,
    insolvent_count: usize,
    net_deleveraged_count: usize,
    zombie_path_count: usize,
    p10_cumulative_net_debt_paydown: Money,
    median_cumulative_net_debt_paydown: Money,
    p90_cumulative_net_debt_paydown: Money,
    median_cumulative_ebitda_less_capex: Money,
    median_cumulative_pre_tax_owner_earnings: Money,
}

impl EnsembleCapitalDisciplineDistribution {
    /// Summarize deleveraging, cash generation, and zombie-regime incidence
    /// across an annual `ensemble` under an explicit [`ZombieStreakThreshold`].
    ///
    /// # Errors
    /// Returns [`CapitalDisciplineError`] if any trajectory contains a
    /// non-annual fiscal period or overflows `Decimal`.
    pub fn from_ensemble(
        ensemble: &TrajectoryEnsemble,
        zombie_threshold: ZombieStreakThreshold,
    ) -> Result<Self, CapitalDisciplineError> {
        let n = ensemble.trajectories().len();
        let mut paydowns = Vec::with_capacity(n);
        let mut ebitda_capex = Vec::with_capacity(n);
        let mut pre_tax_oe = Vec::with_capacity(n);
        let mut going_concern_count = 0_usize;
        let mut insolvent_count = 0_usize;
        let mut net_deleveraged_count = 0_usize;
        let mut zombie_path_count = 0_usize;

        for trajectory in ensemble.trajectories() {
            let summary =
                TrajectoryDeleveragingSummary::from_trajectory(trajectory, zombie_threshold)?;
            if matches!(summary.status(), TrajectoryStatus::GoingConcern) {
                going_concern_count += 1;
            } else {
                insolvent_count += 1;
            }
            if summary.net_deleveraged() {
                net_deleveraged_count += 1;
            }
            if summary.entered_zombie_regime() {
                zombie_path_count += 1;
            }
            paydowns.push(summary.cumulative_net_debt_paydown());
            ebitda_capex.push(summary.cumulative_ebitda_less_capex());
            pre_tax_oe.push(summary.cumulative_pre_tax_owner_earnings());
        }

        paydowns.sort_by_key(|v| v.amount());
        ebitda_capex.sort_by_key(|v| v.amount());
        pre_tax_oe.sort_by_key(|v| v.amount());

        Ok(Self {
            firm: ensemble.firm().clone(),
            cutoff: ensemble.cutoff(),
            currency: ensemble.currency(),
            basis: ensemble.basis(),
            sample_count: n,
            going_concern_count,
            insolvent_count,
            net_deleveraged_count,
            zombie_path_count,
            p10_cumulative_net_debt_paydown: nearest_rank(&paydowns, 10),
            median_cumulative_net_debt_paydown: nearest_rank(&paydowns, 50),
            p90_cumulative_net_debt_paydown: nearest_rank(&paydowns, 90),
            median_cumulative_ebitda_less_capex: nearest_rank(&ebitda_capex, 50),
            median_cumulative_pre_tax_owner_earnings: nearest_rank(&pre_tax_oe, 50),
        })
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub const fn sample_count(&self) -> usize {
        self.sample_count
    }

    #[must_use]
    pub const fn going_concern_count(&self) -> usize {
        self.going_concern_count
    }

    #[must_use]
    pub const fn insolvent_count(&self) -> usize {
        self.insolvent_count
    }

    #[must_use]
    pub const fn net_deleveraged_count(&self) -> usize {
        self.net_deleveraged_count
    }

    #[must_use]
    pub const fn zombie_path_count(&self) -> usize {
        self.zombie_path_count
    }

    #[must_use]
    pub const fn p10_cumulative_net_debt_paydown(&self) -> Money {
        self.p10_cumulative_net_debt_paydown
    }

    #[must_use]
    pub const fn median_cumulative_net_debt_paydown(&self) -> Money {
        self.median_cumulative_net_debt_paydown
    }

    #[must_use]
    pub const fn p90_cumulative_net_debt_paydown(&self) -> Money {
        self.p90_cumulative_net_debt_paydown
    }

    #[must_use]
    pub const fn median_cumulative_ebitda_less_capex(&self) -> Money {
        self.median_cumulative_ebitda_less_capex
    }

    #[must_use]
    pub const fn median_cumulative_pre_tax_owner_earnings(&self) -> Money {
        self.median_cumulative_pre_tax_owner_earnings
    }
}

pub(crate) fn validate_annual_period(period: FiscalPeriod) -> Result<(), CapitalDisciplineError> {
    let duration_days = period.end().days_since(period.start()) + 1;
    if !(MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&duration_days) {
        return Err(CapitalDisciplineError::NonAnnualPeriod {
            period,
            duration_days,
        });
    }
    Ok(())
}

pub(crate) fn resolve_terminal_adjustments(
    currency: Currency,
    adjustments: Option<TerminalStructureAdjustments>,
) -> Result<TerminalStructureAdjustments, EnterpriseValuationError> {
    let zero_nn = NonNegativeMoney::zero(currency);
    match adjustments {
        Some(a) => {
            ensure_same_currency(currency, a.currency())?;
            Ok(a)
        }
        None => Ok(TerminalStructureAdjustments {
            non_operating_investments: zero_nn,
            covered_financial_debt: zero_nn,
            covered_prior_equity_claims: zero_nn,
            financial_debt_lease_liabilities: zero_nn,
            off_balance_sheet_lease_liabilities: zero_nn,
            other_non_current_lease_liabilities: zero_nn,
            off_balance_sheet_pension_liability: zero_nn,
            other_non_current_pension_liability: zero_nn,
            cumulative_preferred_arrears: zero_nn,
            restricted_cash_encumbrance: zero_nn,
        }),
    }
}

fn discount_and_average_operating_power(
    trajectory: &FundamentalTrajectory,
    lens: EnterpriseValuationLens,
    currency: Currency,
    needs_earning_power: bool,
) -> Result<(Money, Decimal, Option<Money>), EnterpriseValuationError> {
    let transitions = trajectory.transitions();
    let mut discount = Decimal::ONE;
    let mut discounted_distributions = Vec::with_capacity(transitions.len());
    let mut operating_power_terms = Vec::with_capacity(if needs_earning_power {
        transitions.len()
    } else {
        0
    });

    for transition in transitions {
        discount = checked_decimal_mul(discount, lens.discount_factor_per_period, currency)?;
        let discounted_dist = round_money_mul(
            transition.net_common_cash_distribution(),
            discount,
            currency,
        )?;
        discounted_distributions.push(discounted_dist.amount());
        if needs_earning_power {
            operating_power_terms.push(lens.operating_metric.select(transition)?.amount());
        }
    }

    // Accumulate discounted distributions in one 512-bit sum and round once so
    // offsetting distributions and equity issuances cancel accurately.
    let pv_distributions = sum_decimals_rounded(discounted_distributions, currency)?;

    let average_operating_earning_power = if !needs_earning_power {
        None
    } else if operating_power_terms.is_empty() {
        Some(Money::zero(currency))
    } else {
        // Divide the 512-bit accumulated sum by period count before narrowing
        // to Decimal so overflowing intermediate totals with representable
        // averages (e.g. [Decimal::MAX, Decimal::MAX]) succeed with a single rounding.
        let avg_amt = crate::exact_decimal::rounded_mean_decimals_iter(operating_power_terms)
            .ok_or(MoneyError::Overflow { currency })?;
        Some(Money::new(avg_amt, currency))
    };
    Ok((pv_distributions, discount, average_operating_earning_power))
}

fn validate_terminal_claim_placements(
    trajectory: &FundamentalTrajectory,
    adj: TerminalStructureAdjustments,
    currency: Currency,
) -> Result<(NonNegativeMoney, Money), EnterpriseValuationError> {
    let terminal_state = trajectory.terminal_state();
    let is_going_concern = matches!(trajectory.status(), TrajectoryStatus::GoingConcern);

    // Exclude any synthetic insolvency cash_shortfall added into
    // settlement_state.short_term_debt so unpaid cash deficiencies cannot mask
    // missing pre-existing financial debt or capitalized lease liabilities.
    let pre_settlement_debt_money = match trajectory.status() {
        TrajectoryStatus::GoingConcern => checked_sum(
            terminal_state.short_term_debt().money(),
            [terminal_state.long_term_debt().money()],
        )?,
        TrajectoryStatus::LiquidityInsolvency { cash_shortfall, .. } => checked_sum(
            terminal_state.short_term_debt().money(),
            [
                terminal_state.long_term_debt().money(),
                -cash_shortfall.money(),
            ],
        )?,
    };
    let pre_settlement_debt = clamp_non_negative(pre_settlement_debt_money);
    let claimed_financial_debt = checked_sum(
        adj.covered_financial_debt.money(),
        [adj.financial_debt_lease_liabilities.money()],
    )?;
    if claimed_financial_debt.amount() > pre_settlement_debt.amount() {
        return Err(EnterpriseValuationError::FinancialDebtClaimsExceedBalance {
            claimed: clamp_non_negative(claimed_financial_debt),
            financial_debt: pre_settlement_debt,
        });
    }

    if adj.covered_prior_equity_claims.amount() > terminal_state.prior_equity_claims().amount() {
        return Err(EnterpriseValuationError::PriorEquityClaimsExceedBalance {
            claimed: adj.covered_prior_equity_claims,
            prior_equity_claims: terminal_state.prior_equity_claims(),
        });
    }

    // Validate combined other-non-current lease + pension placement on BOTH
    // going-concern and insolvent paths (settlement preserves this stock).
    let other_non_current_claims = checked_sum(
        adj.other_non_current_lease_liabilities.money(),
        [adj.other_non_current_pension_liability.money()],
    )?;
    if other_non_current_claims.amount() > terminal_state.other_non_current_liabilities().amount() {
        return Err(
            EnterpriseValuationError::OtherNonCurrentClaimsExceedBalance {
                claimed: clamp_non_negative(other_non_current_claims),
                other_non_current_liabilities: terminal_state.other_non_current_liabilities(),
            },
        );
    }

    let unrestricted_cash = if is_going_concern {
        if adj.restricted_cash_encumbrance.amount() > terminal_state.cash_assets().amount() {
            return Err(EnterpriseValuationError::RestrictedCashExceedsTotalCash {
                restricted: adj.restricted_cash_encumbrance,
                total_cash: terminal_state.cash_assets(),
            });
        }
        clamp_non_negative(
            terminal_state
                .cash_assets()
                .money()
                .checked_sub(adj.restricted_cash_encumbrance.money())?,
        )
    } else if adj.restricted_cash_encumbrance.amount() > Decimal::ZERO {
        // Settlement exhausts cash_assets uniformly, so an included-cash
        // restricted encumbrance cannot be reconciled post hoc without
        // overstating insolvent equity recovery.
        return Err(
            EnterpriseValuationError::RestrictedCashIncompatibleWithInsolvencySettlement {
                restricted: adj.restricted_cash_encumbrance,
            },
        );
    } else {
        NonNegativeMoney::zero(currency)
    };
    Ok((unrestricted_cash, other_non_current_claims))
}

struct TerminalEnterpriseComponents {
    required_operating_cash: NonNegativeMoney,
    surplus_unrestricted_cash: NonNegativeMoney,
    realized_surplus_cash: NonNegativeMoney,
    realized_non_operating_investments: NonNegativeMoney,
    incremental_prior_claims: Money,
    total_prior_claims: Option<NonNegativeMoney>,
    enterprise_implied_terminal_equity: Option<NonNegativeMoney>,
}

fn compute_terminal_enterprise_components(
    trajectory: &FundamentalTrajectory,
    lens: EnterpriseValuationLens,
    adj: TerminalStructureAdjustments,
    operating_enterprise_value: Option<NonNegativeMoney>,
    currency: Currency,
) -> Result<TerminalEnterpriseComponents, EnterpriseValuationError> {
    let zero_nn = NonNegativeMoney::zero(currency);
    let terminal_state = trajectory.terminal_state();
    let (unrestricted_cash, other_non_current_claims) =
        validate_terminal_claim_placements(trajectory, adj, currency)?;

    let terminal_revenue = trajectory
        .transitions()
        .last()
        .map_or(zero_nn, |step| step.proposal().revenue);
    let required_operating_cash = clamp_non_negative(round_money_mul(
        terminal_revenue.money(),
        lens.operating_cash_to_revenue_ratio.get(),
        currency,
    )?);
    let surplus_raw = checked_decimal_sub_rounded(
        unrestricted_cash.amount(),
        required_operating_cash.amount(),
        currency,
    )?;
    let surplus_unrestricted_cash = clamp_non_negative(Money::new(surplus_raw, currency));
    let realized_surplus_cash = clamp_non_negative(round_money_mul(
        surplus_unrestricted_cash.money(),
        lens.surplus_cash_agency_haircut.get(),
        currency,
    )?);
    let realized_non_operating_investments = clamp_non_negative(round_money_mul(
        adj.non_operating_investments.money(),
        lens.non_operating_investment_realization.get(),
        currency,
    )?);

    // Off-balance-sheet leases, off-balance-sheet pensions, and preferred
    // arrears are absent from both enterprise debt and balance-sheet liquidation.
    let incremental_prior_claims = checked_sum(
        adj.off_balance_sheet_lease_liabilities.money(),
        [
            adj.off_balance_sheet_pension_liability.money(),
            adj.cumulative_preferred_arrears.money(),
        ],
    )?;

    let (total_prior_claims, enterprise_implied_terminal_equity) =
        if let Some(op_ev) = operating_enterprise_value {
            // Capitalized leases and pensions recorded in other_non_current_liabilities
            // are already deducted in liquidation, so add them only to enterprise claims.
            let total_prior_claims_money = checked_sum(
                terminal_state.short_term_debt().money(),
                [
                    terminal_state.long_term_debt().money(),
                    terminal_state.prior_equity_claims().money(),
                    other_non_current_claims,
                    incremental_prior_claims,
                ],
            )?;
            let total_prior = clamp_non_negative(total_prior_claims_money);

            // Valuation components may already carry rounded 28-digit fractions (e.g.
            // repeating averages like 1/3); combine with single-rounding wide sum.
            let implied_equity = sum_decimals_rounded(
                [
                    op_ev.amount(),
                    realized_surplus_cash.amount(),
                    realized_non_operating_investments.amount(),
                    -total_prior.amount(),
                ],
                currency,
            )?;
            (Some(total_prior), Some(clamp_non_negative(implied_equity)))
        } else {
            (None, None)
        };

    Ok(TerminalEnterpriseComponents {
        required_operating_cash,
        surplus_unrestricted_cash,
        realized_surplus_cash,
        realized_non_operating_investments,
        incremental_prior_claims,
        total_prior_claims,
        enterprise_implied_terminal_equity,
    })
}

fn compute_adjusted_liquidation(
    trajectory: &FundamentalTrajectory,
    lens: EnterpriseValuationLens,
    adj: TerminalStructureAdjustments,
    realized_non_operating_investments: NonNegativeMoney,
    incremental_prior_claims: Money,
    currency: Currency,
) -> Result<(Money, Money), EnterpriseValuationError> {
    let is_going_concern = matches!(trajectory.status(), TrajectoryStatus::GoingConcern);
    let base_liq = trajectory
        .terminal_state()
        .asset_floors()
        .estimated_liquidating_value(lens.liquidation_schedule)?;
    let restricted_liq_deduction = if is_going_concern {
        round_money_mul(
            adj.restricted_cash_encumbrance.money(),
            lens.liquidation_schedule.cash_assets.get(),
            currency,
        )?
    } else {
        Money::zero(currency)
    };
    let adjusted = sum_decimals_rounded(
        [
            base_liq.amount(),
            -restricted_liq_deduction.amount(),
            realized_non_operating_investments.amount(),
            -incremental_prior_claims.amount(),
        ],
        currency,
    )?;
    Ok((base_liq, adjusted))
}

impl TrajectoryEnsemble {
    /// Summarize this ensemble under an enterprise-first
    /// [`EnterpriseValuationLens`] and optional incremental
    /// [`TerminalStructureAdjustments`].
    ///
    /// # Errors
    /// Returns [`EnterpriseValuationError`] if any trajectory fails enterprise
    /// appraisal.
    pub fn enterprise_intrinsic_value_distribution(
        &self,
        lens: EnterpriseValuationLens,
        adjustments: Option<TerminalStructureAdjustments>,
    ) -> Result<EnterpriseIntrinsicValueDistribution, EnterpriseValuationError> {
        EnterpriseIntrinsicValueDistribution::from_ensemble(self, lens, adjustments)
    }

    /// Summarize Verdad Capital deleveraging, cash-generation, and
    /// zombie-regime incidence across this annual ensemble under an explicit
    /// [`ZombieStreakThreshold`].
    ///
    /// # Errors
    /// Returns [`CapitalDisciplineError`] if any trajectory contains a
    /// non-annual fiscal period or overflows `Decimal`.
    pub fn capital_discipline_distribution(
        &self,
        zombie_threshold: ZombieStreakThreshold,
    ) -> Result<EnsembleCapitalDisciplineDistribution, CapitalDisciplineError> {
        EnsembleCapitalDisciplineDistribution::from_ensemble(self, zombie_threshold)
    }
}

pub(crate) fn sum_decimals_money(
    terms: &[Decimal],
    currency: Currency,
) -> Result<Money, MoneyError> {
    let amount =
        crate::exact_decimal::exact_sum_decimals_iter(terms.iter().copied()).map_err(|err| {
            match err {
                crate::exact_decimal::WideSumError::Overflow => MoneyError::Overflow { currency },
                crate::exact_decimal::WideSumError::Inexact => MoneyError::Inexact { currency },
            }
        })?;
    Ok(Money::new(amount, currency))
}

fn sum_decimals_rounded(
    terms: impl IntoIterator<Item = Decimal>,
    currency: Currency,
) -> Result<Money, MoneyError> {
    let amount = crate::exact_decimal::rounded_sum_decimals_iter(terms)
        .ok_or(MoneyError::Overflow { currency })?;
    Ok(Money::new(amount, currency))
}

#[cfg(test)]
#[path = "corporate_tests.rs"]
mod tests;

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fmt;

use rust_decimal::Decimal;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::RealizationFactor;
use super::gannon_quality::{
    ExactRational, deserialize_bounded_realization_factor, deserialize_exact_decimal,
};
use crate::{CivilDate, Currency, FirmId, KnowledgeTime, Money, MoneyError, NonNegativeMoney};

/// Maximum UTF-8 byte length admitted for [`ArchetypeEvidence`].
pub const MAX_ARCHETYPE_EVIDENCE_LEN: usize = 128;

/// Maximum distinct firms admitted in one [`FirmArchetypeRegistry`].
pub const MAX_ARCHETYPE_FIRMS: usize = 16_384;

/// Maximum archetype revisions admitted for a single firm.
pub const MAX_ARCHETYPE_REVISIONS_PER_FIRM: usize = 32;

/// Maximum total archetype revisions admitted in one [`FirmArchetypeRegistry`].
pub const MAX_ARCHETYPE_TOTAL_REVISIONS: usize = 65_536;

/// Structural accounting archetype separating industrial/commercial firms from
/// deposit-taking banks and float-writing insurers (Geoff Gannon; Graham and
/// Dodd, Ch. 49).
///
/// Banks and insurers carry inverted balance sheets where deposits and policy
/// float are liabilities that drive earning power; industrial current ratios,
/// NCAV, and PP&E roll-forwards are invalid across these boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FirmAccountingArchetype {
    IndustrialCommercial,
    Bank,
    Insurer,
}

impl FirmAccountingArchetype {
    /// Whether industrial working-capital and NCAV floors apply to this firm.
    #[must_use]
    pub const fn supports_industrial_asset_floors(self) -> bool {
        matches!(self, Self::IndustrialCommercial)
    }
}

/// Explicit caller policy for firms absent from a [`FirmArchetypeRegistry`].
///
/// Never assumed implicitly: callers choose whether unregistered firms fail
/// closed (`Reject`) or are admitted as industrial/commercial (`TreatAsIndustrial`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnknownArchetypePolicy {
    Reject,
    TreatAsIndustrial,
}

impl UnknownArchetypePolicy {
    /// Whether an optional resolved archetype permits industrial floor
    /// derivation under this policy.
    #[must_use]
    pub const fn permits_industrial_floors(
        self,
        resolved: Option<FirmAccountingArchetype>,
    ) -> bool {
        match resolved {
            Some(archetype) => archetype.supports_industrial_asset_floors(),
            None => matches!(self, Self::TreatAsIndustrial),
        }
    }
}

/// Bounded opaque provenance label citing the filing or taxonomy classification
/// that established a [`FirmArchetypeRevision`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct ArchetypeEvidence(Box<str>);

impl fmt::Debug for ArchetypeEvidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ArchetypeEvidence(<redacted>)")
    }
}

impl ArchetypeEvidence {
    /// Validate a non-empty printable ASCII evidence identifier up to
    /// [`MAX_ARCHETYPE_EVIDENCE_LEN`] bytes without leading or trailing spaces.
    ///
    /// # Errors
    /// Returns [`InvalidArchetypeEvidence`] when empty, oversized, or containing
    /// disallowed bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidArchetypeEvidence> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidArchetypeEvidence::Empty);
        }
        if s.len() > MAX_ARCHETYPE_EVIDENCE_LEN {
            return Err(InvalidArchetypeEvidence::TooLong {
                limit: MAX_ARCHETYPE_EVIDENCE_LEN,
            });
        }
        if s.trim().len() != s.len() || !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return Err(InvalidArchetypeEvidence::InvalidCharacter);
        }
        Ok(Self(s.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for ArchetypeEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Cow::<'de, str>::deserialize(deserializer)?;
        if raw.len() > MAX_ARCHETYPE_EVIDENCE_LEN {
            return Err(D::Error::custom(InvalidArchetypeEvidence::TooLong {
                limit: MAX_ARCHETYPE_EVIDENCE_LEN,
            }));
        }
        Self::try_new(raw.into_owned()).map_err(D::Error::custom)
    }
}

/// Why an [`ArchetypeEvidence`] label was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidArchetypeEvidence {
    #[error("archetype evidence must not be empty")]
    Empty,
    #[error("archetype evidence exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("archetype evidence must be printable ASCII without leading or trailing spaces")]
    InvalidCharacter,
}

/// One bitemporal accounting archetype revision for a firm.
///
/// Separates `effective_date` (when the classification applies economically)
/// from `observed_at` (when the classification became knowable), enforcing
/// `effective_date <= observed_at.utc_date()` to prevent backdated lookahead.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FirmArchetypeRevision {
    firm: FirmId,
    effective_date: CivilDate,
    observed_at: KnowledgeTime,
    archetype: FirmAccountingArchetype,
    evidence: ArchetypeEvidence,
}

impl FirmArchetypeRevision {
    /// Construct a validated bitemporal archetype revision.
    ///
    /// # Errors
    /// Returns [`InvalidArchetypeRegistry::EffectiveDateAfterObservedAt`] when
    /// `effective_date` falls after `observed_at`'s UTC calendar date.
    pub fn try_new(
        firm: FirmId,
        effective_date: CivilDate,
        observed_at: KnowledgeTime,
        archetype: FirmAccountingArchetype,
        evidence: ArchetypeEvidence,
    ) -> Result<Self, InvalidArchetypeRegistry> {
        if effective_date > observed_at.utc_date() {
            return Err(InvalidArchetypeRegistry::EffectiveDateAfterObservedAt {
                effective_date,
                observed_at,
            });
        }
        Ok(Self {
            firm,
            effective_date,
            observed_at,
            archetype,
            evidence,
        })
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn effective_date(&self) -> CivilDate {
        self.effective_date
    }

    #[must_use]
    pub const fn observed_at(&self) -> KnowledgeTime {
        self.observed_at
    }

    #[must_use]
    pub const fn archetype(&self) -> FirmAccountingArchetype {
        self.archetype
    }

    #[must_use]
    pub const fn evidence(&self) -> &ArchetypeEvidence {
        &self.evidence
    }
}

impl<'de> Deserialize<'de> for FirmArchetypeRevision {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawRevision {
            firm: FirmId,
            effective_date: CivilDate,
            observed_at: KnowledgeTime,
            archetype: FirmAccountingArchetype,
            evidence: ArchetypeEvidence,
        }
        let raw = RawRevision::deserialize(deserializer)?;
        Self::try_new(
            raw.firm,
            raw.effective_date,
            raw.observed_at,
            raw.archetype,
            raw.evidence,
        )
        .map_err(D::Error::custom)
    }
}

/// Bitemporal, bounded registry mapping firms to their accounting archetype
/// knowable at any `(as_of, cutoff)` pair.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct FirmArchetypeRegistry {
    by_firm: BTreeMap<FirmId, BTreeMap<(CivilDate, KnowledgeTime), FirmArchetypeRevision>>,
    total_revisions: usize,
}

impl fmt::Debug for FirmArchetypeRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FirmArchetypeRegistry")
            .field("firms", &self.by_firm.len())
            .field("total_revisions", &self.total_revisions)
            .finish_non_exhaustive()
    }
}

impl FirmArchetypeRegistry {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            by_firm: BTreeMap::new(),
            total_revisions: 0,
        }
    }

    /// Insert one bitemporal archetype revision, rejecting conflicting
    /// revisions at the same `(firm, effective_date, observed_at)` coordinate
    /// and enforcing bounded cardinality.
    ///
    /// # Errors
    /// Returns [`InvalidArchetypeRegistry`] if cardinality limits are exceeded
    /// or a conflicting revision already exists.
    pub fn insert(
        &mut self,
        revision: FirmArchetypeRevision,
    ) -> Result<(), InvalidArchetypeRegistry> {
        let key = (revision.effective_date, revision.observed_at);
        if let Some(history) = self.by_firm.get(&revision.firm) {
            if let Some(existing) = history.get(&key) {
                if existing == &revision {
                    return Ok(());
                }
                return Err(InvalidArchetypeRegistry::ConflictingRevision {
                    firm: revision.firm,
                    effective_date: revision.effective_date,
                    observed_at: revision.observed_at,
                });
            }
            if history.len() >= MAX_ARCHETYPE_REVISIONS_PER_FIRM {
                return Err(InvalidArchetypeRegistry::TooManyRevisionsForFirm {
                    limit: MAX_ARCHETYPE_REVISIONS_PER_FIRM,
                });
            }
        } else if self.by_firm.len() >= MAX_ARCHETYPE_FIRMS {
            return Err(InvalidArchetypeRegistry::TooManyFirms {
                limit: MAX_ARCHETYPE_FIRMS,
            });
        }

        if self.total_revisions >= MAX_ARCHETYPE_TOTAL_REVISIONS {
            return Err(InvalidArchetypeRegistry::TooManyTotalRevisions {
                limit: MAX_ARCHETYPE_TOTAL_REVISIONS,
            });
        }

        self.by_firm
            .entry(revision.firm.clone())
            .or_default()
            .insert(key, revision);
        self.total_revisions += 1;
        Ok(())
    }

    /// Resolve the latest accounting archetype effective on or before `as_of`
    /// and knowable on or before `cutoff`.
    #[must_use]
    pub fn archetype_at(
        &self,
        firm: &FirmId,
        as_of: CivilDate,
        cutoff: KnowledgeTime,
    ) -> Option<FirmAccountingArchetype> {
        self.by_firm
            .get(firm)?
            .iter()
            .rfind(|((eff, obs), _)| *eff <= as_of && *obs <= cutoff)
            .map(|(_, rev)| rev.archetype)
    }

    /// Resolve the latest accounting archetype effective and knowable as of
    /// `cutoff`'s UTC calendar date.
    #[must_use]
    pub fn archetype_at_cutoff(
        &self,
        firm: &FirmId,
        cutoff: KnowledgeTime,
    ) -> Option<FirmAccountingArchetype> {
        self.archetype_at(firm, cutoff.utc_date(), cutoff)
    }

    #[must_use]
    pub fn firm_count(&self) -> usize {
        self.by_firm.len()
    }

    #[must_use]
    pub const fn total_revisions(&self) -> usize {
        self.total_revisions
    }

    pub fn iter(&self) -> impl Iterator<Item = &FirmArchetypeRevision> {
        self.by_firm.values().flat_map(BTreeMap::values)
    }
}

impl Serialize for FirmArchetypeRegistry {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.collect_seq(self.iter())
    }
}

impl<'de> Deserialize<'de> for FirmArchetypeRegistry {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct RegistryVisitor;

        impl<'de> Visitor<'de> for RegistryVisitor {
            type Value = FirmArchetypeRegistry;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a bounded sequence of FirmArchetypeRevision records")
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: SeqAccess<'de>,
            {
                let mut registry = FirmArchetypeRegistry::new();
                let mut decoded_elements = 0_usize;
                while let Some(revision) = seq.next_element::<FirmArchetypeRevision>()? {
                    decoded_elements += 1;
                    if decoded_elements > MAX_ARCHETYPE_TOTAL_REVISIONS {
                        return Err(A::Error::custom(
                            InvalidArchetypeRegistry::TooManyTotalRevisions {
                                limit: MAX_ARCHETYPE_TOTAL_REVISIONS,
                            },
                        ));
                    }
                    registry.insert(revision).map_err(A::Error::custom)?;
                }
                Ok(registry)
            }
        }

        deserializer.deserialize_seq(RegistryVisitor)
    }
}

/// Why a [`FirmArchetypeRevision`] or [`FirmArchetypeRegistry`] operation failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidArchetypeRegistry {
    #[error(
        "archetype effective date {effective_date} cannot fall after observed_at {observed_at}"
    )]
    EffectiveDateAfterObservedAt {
        effective_date: CivilDate,
        observed_at: KnowledgeTime,
    },
    #[error("archetype registry exceeds the maximum of {limit} distinct firms")]
    TooManyFirms { limit: usize },
    #[error("firm exceeds the maximum of {limit} archetype revisions")]
    TooManyRevisionsForFirm { limit: usize },
    #[error("archetype registry exceeds the maximum of {limit} total revisions")]
    TooManyTotalRevisions { limit: usize },
    #[error(
        "conflicting archetype revision for {firm:?} effective {effective_date} at {observed_at}"
    )]
    ConflictingRevision {
        firm: FirmId,
        effective_date: CivilDate,
        observed_at: KnowledgeTime,
    },
}

/// Inputs for constructing a validated [`BankFundamentalSnapshot`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BankFundamentalSnapshotInput {
    pub total_deposits: NonNegativeMoney,
    pub core_deposits: NonNegativeMoney,
    pub net_interest_income: Money,
    pub non_interest_income: Money,
    pub non_interest_expense: NonNegativeMoney,
    pub loan_loss_provision: Money,
    pub loan_loss_allowance: NonNegativeMoney,
    pub non_performing_loans: NonNegativeMoney,
    pub tangible_common_equity: Money,
    pub tangible_assets: NonNegativeMoney,
}

/// Price-free fundamental snapshot for deposit-taking banks.
///
/// Reflects Geoff Gannon's banking model: sticky core deposits are the engine
/// of earning power, so cost discipline is measured by
/// `non_interest_expense / total_deposits` rather than industrial expense-to-
/// revenue, paired with capital adequacy (`tangible_common_equity /
/// tangible_assets`) and credit-reserve coverage (`allowance / NPL`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BankFundamentalSnapshot {
    currency: Currency,
    total_deposits: NonNegativeMoney,
    core_deposits: NonNegativeMoney,
    net_interest_income: Money,
    non_interest_income: Money,
    non_interest_expense: NonNegativeMoney,
    pre_provision_net_revenue: Money,
    loan_loss_provision: Money,
    loan_loss_allowance: NonNegativeMoney,
    non_performing_loans: NonNegativeMoney,
    tangible_common_equity: Money,
    tangible_assets: NonNegativeMoney,
}

impl BankFundamentalSnapshot {
    /// Validate bank balance-sheet and credit invariants and derive exact
    /// pre-provision net revenue.
    ///
    /// # Errors
    /// Returns [`InvalidBankSnapshot`] if `core_deposits > total_deposits`,
    /// `tangible_common_equity > tangible_assets`, currencies mismatch, or
    /// arithmetic overflows.
    pub fn try_new(input: BankFundamentalSnapshotInput) -> Result<Self, InvalidBankSnapshot> {
        let currency = input.total_deposits.currency();
        let reference = Money::zero(currency);
        for money in [
            input.core_deposits.money(),
            input.net_interest_income,
            input.non_interest_income,
            input.non_interest_expense.money(),
            input.loan_loss_provision,
            input.loan_loss_allowance.money(),
            input.non_performing_loans.money(),
            input.tangible_common_equity,
            input.tangible_assets.money(),
        ] {
            let _ = money.checked_cmp(reference).map_err(MoneyError::from)?;
        }

        if input.core_deposits.amount() > input.total_deposits.amount() {
            return Err(InvalidBankSnapshot::CoreDepositsExceedTotalDeposits);
        }
        if input.tangible_common_equity.amount() > input.tangible_assets.amount() {
            return Err(InvalidBankSnapshot::TangibleEquityExceedsTangibleAssets);
        }

        let pre_provision_net_revenue = Money::checked_sum(
            input.net_interest_income,
            [
                input.non_interest_income,
                -input.non_interest_expense.money(),
            ],
        )?;

        Ok(Self {
            currency,
            total_deposits: input.total_deposits,
            core_deposits: input.core_deposits,
            net_interest_income: input.net_interest_income,
            non_interest_income: input.non_interest_income,
            non_interest_expense: input.non_interest_expense,
            pre_provision_net_revenue,
            loan_loss_provision: input.loan_loss_provision,
            loan_loss_allowance: input.loan_loss_allowance,
            non_performing_loans: input.non_performing_loans,
            tangible_common_equity: input.tangible_common_equity,
            tangible_assets: input.tangible_assets,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn total_deposits(&self) -> NonNegativeMoney {
        self.total_deposits
    }

    #[must_use]
    pub const fn core_deposits(&self) -> NonNegativeMoney {
        self.core_deposits
    }

    #[must_use]
    pub const fn pre_provision_net_revenue(&self) -> Money {
        self.pre_provision_net_revenue
    }

    #[must_use]
    pub const fn net_interest_income(&self) -> Money {
        self.net_interest_income
    }

    #[must_use]
    pub const fn non_interest_income(&self) -> Money {
        self.non_interest_income
    }

    #[must_use]
    pub const fn non_interest_expense(&self) -> NonNegativeMoney {
        self.non_interest_expense
    }

    #[must_use]
    pub const fn tangible_common_equity(&self) -> Money {
        self.tangible_common_equity
    }

    #[must_use]
    pub const fn tangible_assets(&self) -> NonNegativeMoney {
        self.tangible_assets
    }

    #[must_use]
    pub const fn loan_loss_provision(&self) -> Money {
        self.loan_loss_provision
    }

    #[must_use]
    pub const fn loan_loss_allowance(&self) -> NonNegativeMoney {
        self.loan_loss_allowance
    }

    #[must_use]
    pub const fn non_performing_loans(&self) -> NonNegativeMoney {
        self.non_performing_loans
    }

    /// Gannon's net non-interest expense (`non_interest_expense - non_interest_income`),
    /// capturing branch and operating overhead after fee-income offsets.
    /// Negative values indicate fee income exceeds total operating expenses.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact subtraction overflows.
    pub fn net_non_interest_expense(&self) -> Result<Money, MoneyError> {
        self.non_interest_expense
            .money()
            .checked_sub(self.non_interest_income)
    }

    /// Net non-interest expense as a fraction of total deposits
    /// (`(non_interest_expense - non_interest_income) / total_deposits`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn net_non_interest_expense_to_deposits(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.total_deposits.amount().is_zero() {
            return Ok(None);
        }
        let nnie = self.net_non_interest_expense()?;
        let ratio = ExactRational::from_decimal_ratio(nnie.amount(), self.total_deposits.amount())
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow {
                currency: self.currency,
            })?;
        Ok(Some(ratio))
    }

    /// Gannon's total economic cost of deposit funding:
    /// `(deposit_interest_expense + non_interest_expense - non_interest_income) / total_deposits`.
    ///
    /// Combines cash interest paid with net service/branch overhead per dollar
    /// of deposits so zero-interest checking franchises are compared on a true
    /// all-in funding basis.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn total_economic_cost_of_funds(
        &self,
        deposit_interest_expense: NonNegativeMoney,
    ) -> Result<Option<Decimal>, MoneyError> {
        let _ = deposit_interest_expense
            .money()
            .checked_cmp(Money::zero(self.currency))
            .map_err(MoneyError::from)?;
        if self.total_deposits.amount().is_zero() {
            return Ok(None);
        }
        // Accumulate and divide in exact rational arithmetic so representable
        // ratios whose numerator exceeds Decimal::MAX still succeed cleanly.
        let numerator = ExactRational::from_decimal(deposit_interest_expense.amount())
            .add(&ExactRational::from_decimal(
                self.non_interest_expense.amount(),
            ))
            .sub(&ExactRational::from_decimal(
                self.non_interest_income.amount(),
            ));
        let denom = ExactRational::from_decimal(self.total_deposits.amount());
        let ratio = numerator
            .div(&denom)
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow {
                currency: self.currency,
            })?;
        Ok(Some(ratio))
    }

    /// Gannon's bank cost-efficiency gauge (`non_interest_expense / total_deposits`),
    /// insensitive to short-term interest-rate swings in bank revenue.
    #[must_use]
    pub fn expense_to_deposits(&self) -> Option<Decimal> {
        if self.total_deposits.amount().is_zero() {
            return None;
        }
        self.non_interest_expense
            .amount()
            .checked_div(self.total_deposits.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn core_deposit_share(&self) -> Option<Decimal> {
        if self.total_deposits.amount().is_zero() {
            return None;
        }
        self.core_deposits
            .amount()
            .checked_div(self.total_deposits.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn tangible_equity_to_tangible_assets(&self) -> Option<Decimal> {
        if self.tangible_assets.amount().is_zero() {
            return None;
        }
        self.tangible_common_equity
            .amount()
            .checked_div(self.tangible_assets.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn allowance_to_non_performing_loans(&self) -> Option<Decimal> {
        if self.non_performing_loans.amount().is_zero() {
            return None;
        }
        self.loan_loss_allowance
            .amount()
            .checked_div(self.non_performing_loans.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn provision_to_pre_provision_net_revenue(&self) -> Option<Decimal> {
        if self.pre_provision_net_revenue.amount() <= Decimal::ZERO {
            return None;
        }
        self.loan_loss_provision
            .amount()
            .checked_div(self.pre_provision_net_revenue.amount())
            .map(|d| d.normalize())
    }
}

/// Why a [`BankFundamentalSnapshot`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidBankSnapshot {
    #[error("core deposits cannot exceed total deposits")]
    CoreDepositsExceedTotalDeposits,
    #[error("tangible common equity cannot exceed tangible assets")]
    TangibleEquityExceedsTangibleAssets,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Earning-asset and loan balance-sheet base paired with a
/// [`BankFundamentalSnapshot`] for cyclically adjusted bank earning-power
/// normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BankBalanceSheetEarningBase {
    pub earning_assets: NonNegativeMoney,
    pub gross_loans: NonNegativeMoney,
}

/// Explicit interest-rate and credit-cycle assumptions for Geoff Gannon's
/// cyclically adjusted bank earning-power model (e.g. Frost / Commerce
/// Bancshares: `effective_deposit_rate = max(deposit_rate_floor, policy_rate * deposit_beta)`).
///
/// Zero ambient rate, beta, or credit-loss defaults are embedded.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BankRateRegimeSpec {
    #[serde(with = "rust_decimal::serde::str")]
    policy_rate: Decimal,
    deposit_beta: RealizationFactor,
    #[serde(with = "rust_decimal::serde::str")]
    deposit_rate_floor: Decimal,
    #[serde(with = "rust_decimal::serde::str")]
    normalized_earning_asset_yield: Decimal,
    normalized_credit_loss_rate: RealizationFactor,
}

impl BankRateRegimeSpec {
    /// Construct validated bank rate-regime assumptions.
    ///
    /// # Errors
    /// Returns [`InvalidBankNormalizedEarningPower::NegativeDepositRateFloor`]
    /// if `deposit_rate_floor` is negative.
    pub fn try_new(
        policy_rate: Decimal,
        deposit_beta: RealizationFactor,
        deposit_rate_floor: Decimal,
        normalized_earning_asset_yield: Decimal,
        normalized_credit_loss_rate: RealizationFactor,
    ) -> Result<Self, InvalidBankNormalizedEarningPower> {
        if deposit_rate_floor < Decimal::ZERO {
            return Err(InvalidBankNormalizedEarningPower::NegativeDepositRateFloor);
        }
        Ok(Self {
            policy_rate: policy_rate.normalize(),
            deposit_beta,
            deposit_rate_floor: deposit_rate_floor.normalize(),
            normalized_earning_asset_yield: normalized_earning_asset_yield.normalize(),
            normalized_credit_loss_rate,
        })
    }

    #[must_use]
    pub const fn policy_rate(self) -> Decimal {
        self.policy_rate
    }

    #[must_use]
    pub const fn deposit_beta(self) -> RealizationFactor {
        self.deposit_beta
    }

    #[must_use]
    pub const fn deposit_rate_floor(self) -> Decimal {
        self.deposit_rate_floor
    }

    #[must_use]
    pub const fn normalized_earning_asset_yield(self) -> Decimal {
        self.normalized_earning_asset_yield
    }

    #[must_use]
    pub const fn normalized_credit_loss_rate(self) -> RealizationFactor {
        self.normalized_credit_loss_rate
    }
}

impl<'de> Deserialize<'de> for BankRateRegimeSpec {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawSpec {
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            policy_rate: Decimal,
            #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
            deposit_beta: RealizationFactor,
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            deposit_rate_floor: Decimal,
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            normalized_earning_asset_yield: Decimal,
            #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
            normalized_credit_loss_rate: RealizationFactor,
        }
        let raw = RawSpec::deserialize(deserializer)?;
        Self::try_new(
            raw.policy_rate,
            raw.deposit_beta,
            raw.deposit_rate_floor,
            raw.normalized_earning_asset_yield,
            raw.normalized_credit_loss_rate,
        )
        .map_err(D::Error::custom)
    }
}

/// Cyclically adjusted bank pre-tax earning power under an explicit
/// [`BankRateRegimeSpec`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BankNormalizedEarningPower {
    currency: Currency,
    #[serde(with = "rust_decimal::serde::str")]
    effective_deposit_rate: Decimal,
    normalized_interest_income: Money,
    normalized_deposit_interest_expense: NonNegativeMoney,
    net_non_interest_expense: Money,
    normalized_credit_loss: NonNegativeMoney,
    normalized_pre_tax_earnings: Money,
    loan_to_deposit_ratio: Option<Decimal>,
    total_normalized_cost_of_funds: Option<Decimal>,
    normalized_pre_tax_return_on_deposits: Option<Decimal>,
    normalized_pre_tax_return_on_tangible_equity: Option<Decimal>,
}

impl BankNormalizedEarningPower {
    /// Derive cyclically adjusted bank pre-tax earnings from `snapshot`,
    /// `earning_base`, and `regime`.
    ///
    /// # Errors
    /// Returns [`InvalidBankNormalizedEarningPower`] if currencies mismatch,
    /// `gross_loans > earning_assets`, `earning_assets > tangible_assets`, or
    /// arithmetic overflows `Decimal`.
    pub fn try_new(
        snapshot: &BankFundamentalSnapshot,
        earning_base: BankBalanceSheetEarningBase,
        regime: BankRateRegimeSpec,
    ) -> Result<Self, InvalidBankNormalizedEarningPower> {
        let currency = snapshot.currency();
        let reference = Money::zero(currency);
        let _ = earning_base
            .earning_assets
            .money()
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        let _ = earning_base
            .gross_loans
            .money()
            .checked_cmp(reference)
            .map_err(MoneyError::from)?;
        if earning_base.gross_loans.amount() < snapshot.non_performing_loans().amount() {
            return Err(InvalidBankNormalizedEarningPower::LoansBelowNonPerformingLoans);
        }
        if earning_base.gross_loans.amount() > earning_base.earning_assets.amount() {
            return Err(InvalidBankNormalizedEarningPower::LoansExceedEarningAssets);
        }
        if earning_base.earning_assets.amount() > snapshot.tangible_assets().amount() {
            return Err(InvalidBankNormalizedEarningPower::EarningAssetsExceedTangibleAssets);
        }

        let policy_times_beta = ExactRational::from_decimal(regime.policy_rate)
            .mul(&ExactRational::from_decimal(regime.deposit_beta.get()));
        let floor_rat = ExactRational::from_decimal(regime.deposit_rate_floor);
        let effective_dep_rat = if policy_times_beta > floor_rat {
            policy_times_beta
        } else {
            floor_rat
        };
        let effective_deposit_rate = effective_dep_rat
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;

        let int_inc_rat = ExactRational::from_decimal(earning_base.earning_assets.amount()).mul(
            &ExactRational::from_decimal(regime.normalized_earning_asset_yield),
        );
        let dep_exp_rat =
            ExactRational::from_decimal(snapshot.total_deposits().amount()).mul(&effective_dep_rat);
        let nnie_money = snapshot.net_non_interest_expense()?;
        let nnie_rat = ExactRational::from_decimal(nnie_money.amount());
        let credit_rat = ExactRational::from_decimal(earning_base.gross_loans.amount()).mul(
            &ExactRational::from_decimal(regime.normalized_credit_loss_rate.get()),
        );
        let pre_tax_rat = int_inc_rat
            .sub(&dep_exp_rat)
            .sub(&nnie_rat)
            .sub(&credit_rat);

        let normalized_interest_income =
            Money::new(int_inc_rat.to_exact_decimal(currency)?, currency);
        let dep_exp_dec = dep_exp_rat.to_exact_decimal(currency)?;
        let normalized_deposit_interest_expense =
            NonNegativeMoney::try_from(Money::new(dep_exp_dec, currency))
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let credit_dec = credit_rat.to_exact_decimal(currency)?;
        let normalized_credit_loss = NonNegativeMoney::try_from(Money::new(credit_dec, currency))
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let normalized_pre_tax_earnings = Money::checked_sum(
            normalized_interest_income,
            [
                -normalized_deposit_interest_expense.money(),
                -nnie_money,
                -normalized_credit_loss.money(),
            ],
        )?;

        let (
            loan_to_deposit_ratio,
            total_normalized_cost_of_funds,
            normalized_pre_tax_return_on_deposits,
            normalized_pre_tax_return_on_tangible_equity,
        ) = compute_bank_normalized_ratios(
            snapshot,
            earning_base.gross_loans,
            &dep_exp_rat,
            &nnie_rat,
            &pre_tax_rat,
            currency,
        )?;

        Ok(Self {
            currency,
            effective_deposit_rate,
            normalized_interest_income,
            normalized_deposit_interest_expense,
            net_non_interest_expense: nnie_money,
            normalized_credit_loss,
            normalized_pre_tax_earnings,
            loan_to_deposit_ratio,
            total_normalized_cost_of_funds,
            normalized_pre_tax_return_on_deposits,
            normalized_pre_tax_return_on_tangible_equity,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn effective_deposit_rate(&self) -> Decimal {
        self.effective_deposit_rate
    }

    #[must_use]
    pub const fn normalized_interest_income(&self) -> Money {
        self.normalized_interest_income
    }

    #[must_use]
    pub const fn normalized_deposit_interest_expense(&self) -> NonNegativeMoney {
        self.normalized_deposit_interest_expense
    }

    #[must_use]
    pub const fn net_non_interest_expense(&self) -> Money {
        self.net_non_interest_expense
    }

    #[must_use]
    pub const fn normalized_credit_loss(&self) -> NonNegativeMoney {
        self.normalized_credit_loss
    }

    #[must_use]
    pub const fn normalized_pre_tax_earnings(&self) -> Money {
        self.normalized_pre_tax_earnings
    }

    #[must_use]
    pub const fn loan_to_deposit_ratio(&self) -> Option<Decimal> {
        self.loan_to_deposit_ratio
    }

    #[must_use]
    pub const fn total_normalized_cost_of_funds(&self) -> Option<Decimal> {
        self.total_normalized_cost_of_funds
    }

    #[must_use]
    pub const fn normalized_pre_tax_return_on_deposits(&self) -> Option<Decimal> {
        self.normalized_pre_tax_return_on_deposits
    }

    #[must_use]
    pub const fn normalized_pre_tax_return_on_tangible_equity(&self) -> Option<Decimal> {
        self.normalized_pre_tax_return_on_tangible_equity
    }
}

/// Why a [`BankRateRegimeSpec`] or [`BankNormalizedEarningPower`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidBankNormalizedEarningPower {
    #[error("deposit rate floor cannot be negative")]
    NegativeDepositRateFloor,
    #[error("gross loans cannot be less than non-performing loans")]
    LoansBelowNonPerformingLoans,
    #[error("gross loans cannot exceed earning assets")]
    LoansExceedEarningAssets,
    #[error("earning assets cannot exceed tangible assets")]
    EarningAssetsExceedTangibleAssets,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

type BankNormalizedRatios = (
    Option<Decimal>,
    Option<Decimal>,
    Option<Decimal>,
    Option<Decimal>,
);

fn compute_bank_normalized_ratios(
    snapshot: &BankFundamentalSnapshot,
    gross_loans: NonNegativeMoney,
    dep_exp_rat: &ExactRational,
    nnie_rat: &ExactRational,
    pre_tax_rat: &ExactRational,
    currency: Currency,
) -> Result<BankNormalizedRatios, MoneyError> {
    let deposits_amt = snapshot.total_deposits().amount();
    let (ltd, cof, rod) = if deposits_amt.is_zero() {
        (None, None, None)
    } else {
        let dep_rat = ExactRational::from_decimal(deposits_amt);
        let ltd = ExactRational::from_decimal(gross_loans.amount())
            .div(&dep_rat)
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })?;
        let cof = dep_exp_rat
            .add(nnie_rat)
            .div(&dep_rat)
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })?;
        let rod = pre_tax_rat
            .div(&dep_rat)
            .and_then(|r| r.to_rounded_decimal())
            .ok_or(MoneyError::Overflow { currency })?;
        (Some(ltd), Some(cof), Some(rod))
    };

    let tce_amt = snapshot.tangible_common_equity().amount();
    let rote = if tce_amt > Decimal::ZERO {
        Some(
            pre_tax_rat
                .div(&ExactRational::from_decimal(tce_amt))
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
        )
    } else {
        None
    };
    Ok((ltd, cof, rod, rote))
}

/// Inputs for constructing a validated [`InsurerFundamentalSnapshot`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InsurerFundamentalSnapshotInput {
    pub earned_premiums: NonNegativeMoney,
    pub incurred_losses_and_lae: NonNegativeMoney,
    pub underwriting_expenses: NonNegativeMoney,
    pub unearned_premiums: NonNegativeMoney,
    pub loss_reserves: NonNegativeMoney,
    /// Positive indicates adverse reserve development (prior years were
    /// under-reserved); negative indicates favorable reserve releases.
    pub prior_year_reserve_development: Money,
    pub investment_income: Money,
}

/// Qualitative underwriting result separating underwriting profit, break-even,
/// and underwriting loss.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum UnderwritingOutcome {
    Profit(NonNegativeMoney),
    BreakEven,
    Loss(NonNegativeMoney),
}

/// Price-free fundamental snapshot for property-casualty and specialty insurers.
///
/// Reflects Geoff Gannon's insurance framework: underwriting quality is
/// governed by combined ratio and reserve development, while policy float
/// (`unearned_premiums + loss_reserves`) funds investment earning power at
/// `cost_of_float = -underwriting_profit / policy_float`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct InsurerFundamentalSnapshot {
    currency: Currency,
    earned_premiums: NonNegativeMoney,
    incurred_losses_and_lae: NonNegativeMoney,
    underwriting_expenses: NonNegativeMoney,
    total_underwriting_outflow: NonNegativeMoney,
    unearned_premiums: NonNegativeMoney,
    loss_reserves: NonNegativeMoney,
    policy_float: NonNegativeMoney,
    underwriting_profit: Money,
    underwriting_outcome: UnderwritingOutcome,
    prior_year_reserve_development: Money,
    investment_income: Money,
}

impl InsurerFundamentalSnapshot {
    /// Validate currency coherence and derive exact policy float and
    /// underwriting outcome.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(input: InsurerFundamentalSnapshotInput) -> Result<Self, MoneyError> {
        let currency = input.earned_premiums.currency();
        let policy_float_money = input
            .unearned_premiums
            .money()
            .checked_add(input.loss_reserves.money())?;
        let policy_float = NonNegativeMoney::try_from(policy_float_money)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let total_underwriting_outflow_money = input
            .incurred_losses_and_lae
            .money()
            .checked_add(input.underwriting_expenses.money())?;
        let total_underwriting_outflow =
            NonNegativeMoney::try_from(total_underwriting_outflow_money)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
        let underwriting_profit = input
            .earned_premiums
            .money()
            .checked_sub(total_underwriting_outflow.money())?;

        // Enforce single currency across all remaining fields.
        let _ = underwriting_profit.checked_cmp(policy_float.money())?;
        let _ = underwriting_profit.checked_cmp(input.prior_year_reserve_development)?;
        let _ = underwriting_profit.checked_cmp(input.investment_income)?;

        let underwriting_outcome = if underwriting_profit.amount() > Decimal::ZERO {
            UnderwritingOutcome::Profit(
                NonNegativeMoney::try_from(underwriting_profit)
                    .unwrap_or_else(|_| NonNegativeMoney::zero(currency)),
            )
        } else if underwriting_profit.amount().is_zero() {
            UnderwritingOutcome::BreakEven
        } else {
            let loss = Money::zero(currency).checked_sub(underwriting_profit)?;
            UnderwritingOutcome::Loss(
                NonNegativeMoney::try_from(loss)
                    .unwrap_or_else(|_| NonNegativeMoney::zero(currency)),
            )
        };

        Ok(Self {
            currency,
            earned_premiums: input.earned_premiums,
            incurred_losses_and_lae: input.incurred_losses_and_lae,
            underwriting_expenses: input.underwriting_expenses,
            total_underwriting_outflow,
            unearned_premiums: input.unearned_premiums,
            loss_reserves: input.loss_reserves,
            policy_float,
            underwriting_profit,
            underwriting_outcome,
            prior_year_reserve_development: input.prior_year_reserve_development,
            investment_income: input.investment_income,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn earned_premiums(&self) -> NonNegativeMoney {
        self.earned_premiums
    }

    #[must_use]
    pub const fn incurred_losses_and_lae(&self) -> NonNegativeMoney {
        self.incurred_losses_and_lae
    }

    #[must_use]
    pub const fn underwriting_expenses(&self) -> NonNegativeMoney {
        self.underwriting_expenses
    }

    #[must_use]
    pub const fn unearned_premiums(&self) -> NonNegativeMoney {
        self.unearned_premiums
    }

    #[must_use]
    pub const fn loss_reserves(&self) -> NonNegativeMoney {
        self.loss_reserves
    }

    /// Exact combined-ratio numerator (`incurred_losses_and_lae + underwriting_expenses`).
    #[must_use]
    pub const fn total_underwriting_outflow(&self) -> NonNegativeMoney {
        self.total_underwriting_outflow
    }

    /// Exact underwriting profitability check (`total_underwriting_outflow < earned_premiums`).
    #[must_use]
    pub fn is_underwriting_profitable(&self) -> bool {
        matches!(self.underwriting_outcome, UnderwritingOutcome::Profit(_))
    }

    #[must_use]
    pub const fn policy_float(&self) -> NonNegativeMoney {
        self.policy_float
    }

    #[must_use]
    pub const fn underwriting_profit(&self) -> Money {
        self.underwriting_profit
    }

    #[must_use]
    pub const fn underwriting_outcome(&self) -> UnderwritingOutcome {
        self.underwriting_outcome
    }

    #[must_use]
    pub const fn prior_year_reserve_development(&self) -> Money {
        self.prior_year_reserve_development
    }

    #[must_use]
    pub const fn investment_income(&self) -> Money {
        self.investment_income
    }

    #[must_use]
    pub fn loss_ratio(&self) -> Option<Decimal> {
        if self.earned_premiums.amount().is_zero() {
            return None;
        }
        self.incurred_losses_and_lae
            .amount()
            .checked_div(self.earned_premiums.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn expense_ratio(&self) -> Option<Decimal> {
        if self.earned_premiums.amount().is_zero() {
            return None;
        }
        self.underwriting_expenses
            .amount()
            .checked_div(self.earned_premiums.amount())
            .map(|d| d.normalize())
    }

    /// Combined ratio (`total_underwriting_outflow / earned_premiums`) rounded
    /// at `Decimal` precision for reporting; use [`Self::total_underwriting_outflow`],
    /// [`Self::earned_premiums`], and [`Self::is_underwriting_profitable`] for
    /// exact unrounded comparisons.
    #[must_use]
    pub fn combined_ratio(&self) -> Option<Decimal> {
        if self.earned_premiums.amount().is_zero() {
            return None;
        }
        self.total_underwriting_outflow
            .amount()
            .checked_div(self.earned_premiums.amount())
            .map(|d| d.normalize())
    }

    /// Cost of insurance float (`-underwriting_profit / policy_float`).
    /// Negative values mean the insurer earns an underwriting profit while
    /// holding float.
    #[must_use]
    pub fn cost_of_float(&self) -> Option<Decimal> {
        if self.policy_float.amount().is_zero() {
            return None;
        }
        let neg_profit = -self.underwriting_profit.amount();
        neg_profit
            .checked_div(self.policy_float.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn reserve_development_to_loss_reserves(&self) -> Option<Decimal> {
        if self.loss_reserves.amount().is_zero() {
            return None;
        }
        self.prior_year_reserve_development
            .amount()
            .checked_div(self.loss_reserves.amount())
            .map(|d| d.normalize())
    }

    /// Current accident-year incurred losses excluding prior-year reserve
    /// development (`incurred_losses_and_lae - prior_year_reserve_development`).
    ///
    /// Strips out favorable prior-year reserve releases (negative development)
    /// that artificially depress calendar-year combined ratios, and adverse
    /// catch-up charges (positive development) that depress current-year optics.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact subtraction overflows.
    pub fn accident_year_incurred_losses(&self) -> Result<Money, MoneyError> {
        self.incurred_losses_and_lae
            .money()
            .checked_sub(self.prior_year_reserve_development)
    }

    /// Current accident-year underwriting profit excluding prior-year reserve
    /// development (`earned_premiums - accident_year_incurred_losses - underwriting_expenses`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn accident_year_underwriting_profit(&self) -> Result<Money, MoneyError> {
        Money::checked_sum(
            self.earned_premiums.money(),
            [
                -self.incurred_losses_and_lae.money(),
                self.prior_year_reserve_development,
                -self.underwriting_expenses.money(),
            ],
        )
    }

    /// Accident-year loss ratio (`accident_year_incurred_losses / earned_premiums`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn accident_year_loss_ratio(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.earned_premiums.amount().is_zero() {
            return Ok(None);
        }
        let ay_losses = self.accident_year_incurred_losses()?;
        let ratio =
            ExactRational::from_decimal_ratio(ay_losses.amount(), self.earned_premiums.amount())
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow {
                    currency: self.currency,
                })?;
        Ok(Some(ratio))
    }

    /// Accident-year combined ratio
    /// (`(accident_year_incurred_losses + underwriting_expenses) / earned_premiums`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn accident_year_combined_ratio(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.earned_premiums.amount().is_zero() {
            return Ok(None);
        }
        let ay_outflow = Money::checked_sum(
            self.incurred_losses_and_lae.money(),
            [
                -self.prior_year_reserve_development,
                self.underwriting_expenses.money(),
            ],
        )?;
        let ratio =
            ExactRational::from_decimal_ratio(ay_outflow.amount(), self.earned_premiums.amount())
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow {
                    currency: self.currency,
                })?;
        Ok(Some(ratio))
    }

    /// Accident-year economic cost of float
    /// (`-accident_year_underwriting_profit / policy_float`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn accident_year_cost_of_float(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.policy_float.amount().is_zero() {
            return Ok(None);
        }
        let ay_profit = self.accident_year_underwriting_profit()?;
        let ratio =
            ExactRational::from_decimal_ratio(-ay_profit.amount(), self.policy_float.amount())
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow {
                    currency: self.currency,
                })?;
        Ok(Some(ratio))
    }

    /// Policy float relative to annual earned premiums
    /// (`policy_float / earned_premiums`), gauging underwriting tail length
    /// (short-tail auto vs. long-tail casualty).
    ///
    /// Returns `Ok(None)` when `earned_premiums == 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn float_to_earned_premiums(&self) -> Result<Option<Decimal>, MoneyError> {
        if self.earned_premiums.amount().is_zero() {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(self.policy_float.amount(), self.earned_premiums.amount())
            .and_then(|r| r.to_rounded_decimal())
            .map(Some)
            .ok_or(MoneyError::Overflow {
                currency: self.currency,
            })
    }
}

/// Explicit underwriting and investment-yield assumptions for Geoff Gannon's
/// two-bucket insurer earning-power normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct InsurerTwoBucketSpec {
    #[serde(with = "rust_decimal::serde::str")]
    normalized_combined_ratio: Decimal,
    #[serde(with = "rust_decimal::serde::str")]
    normalized_investment_yield: Decimal,
}

impl InsurerTwoBucketSpec {
    /// Construct validated insurer normalization assumptions.
    ///
    /// # Errors
    /// Returns [`InvalidInsurerNormalizedEarningPower::NonPositiveCombinedRatio`]
    /// if `normalized_combined_ratio <= 0`.
    pub fn try_new(
        normalized_combined_ratio: Decimal,
        normalized_investment_yield: Decimal,
    ) -> Result<Self, InvalidInsurerNormalizedEarningPower> {
        if normalized_combined_ratio <= Decimal::ZERO {
            return Err(InvalidInsurerNormalizedEarningPower::NonPositiveCombinedRatio);
        }
        Ok(Self {
            normalized_combined_ratio: normalized_combined_ratio.normalize(),
            normalized_investment_yield: normalized_investment_yield.normalize(),
        })
    }

    #[must_use]
    pub const fn normalized_combined_ratio(self) -> Decimal {
        self.normalized_combined_ratio
    }

    #[must_use]
    pub const fn normalized_investment_yield(self) -> Decimal {
        self.normalized_investment_yield
    }
}

impl<'de> Deserialize<'de> for InsurerTwoBucketSpec {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawSpec {
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            normalized_combined_ratio: Decimal,
            #[serde(deserialize_with = "deserialize_exact_decimal")]
            normalized_investment_yield: Decimal,
        }
        let raw = RawSpec::deserialize(deserializer)?;
        Self::try_new(
            raw.normalized_combined_ratio,
            raw.normalized_investment_yield,
        )
        .map_err(D::Error::custom)
    }
}

/// Gannon's two-bucket normalized pre-tax insurer earning power separating
/// underwriting profit/loss from investment income earned on
/// `max(0, tangible_common_equity + policy_float)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct InsurerNormalizedEarningPower {
    currency: Currency,
    investable_float_and_equity: NonNegativeMoney,
    normalized_underwriting_profit: Money,
    normalized_investment_income: Money,
    normalized_pre_tax_earnings: Money,
    float_to_tangible_equity: Option<Decimal>,
    premiums_to_tangible_equity: Option<Decimal>,
    normalized_cost_of_float: Option<Decimal>,
}

impl InsurerNormalizedEarningPower {
    /// Derive two-bucket normalized pre-tax insurer earnings from `snapshot`,
    /// `tangible_common_equity`, and explicit `spec`.
    ///
    /// # Errors
    /// Returns [`InvalidInsurerNormalizedEarningPower`] on currency mismatch or
    /// arithmetic overflow.
    pub fn try_new(
        snapshot: &InsurerFundamentalSnapshot,
        tangible_common_equity: Money,
        spec: InsurerTwoBucketSpec,
    ) -> Result<Self, InvalidInsurerNormalizedEarningPower> {
        let currency = snapshot.currency();
        let _ = tangible_common_equity
            .checked_cmp(Money::zero(currency))
            .map_err(MoneyError::from)?;

        let raw_investable = tangible_common_equity.checked_add(snapshot.policy_float().money())?;
        let investable_float_and_equity = NonNegativeMoney::try_from(raw_investable)
            .unwrap_or_else(|_| NonNegativeMoney::zero(currency));

        let uw_margin_rat =
            ExactRational::one().sub(&ExactRational::from_decimal(spec.normalized_combined_ratio));
        let uw_profit_rat =
            ExactRational::from_decimal(snapshot.earned_premiums().amount()).mul(&uw_margin_rat);
        let inv_inc_rat = ExactRational::from_decimal(investable_float_and_equity.amount()).mul(
            &ExactRational::from_decimal(spec.normalized_investment_yield),
        );

        let normalized_underwriting_profit =
            Money::new(uw_profit_rat.to_exact_decimal(currency)?, currency);
        let normalized_investment_income =
            Money::new(inv_inc_rat.to_exact_decimal(currency)?, currency);
        let normalized_pre_tax_earnings =
            normalized_underwriting_profit.checked_add(normalized_investment_income)?;

        let (float_to_tangible_equity, premiums_to_tangible_equity) =
            if tangible_common_equity.amount() > Decimal::ZERO {
                let tce_rat = ExactRational::from_decimal(tangible_common_equity.amount());
                let fte = ExactRational::from_decimal(snapshot.policy_float().amount())
                    .div(&tce_rat)
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?;
                let pte = ExactRational::from_decimal(snapshot.earned_premiums().amount())
                    .div(&tce_rat)
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?;
                (Some(fte), Some(pte))
            } else {
                (None, None)
            };

        let normalized_cost_of_float = if snapshot.policy_float().amount().is_zero() {
            None
        } else {
            let neg_uw = ExactRational::zero().sub(&uw_profit_rat);
            Some(
                neg_uw
                    .div(&ExactRational::from_decimal(
                        snapshot.policy_float().amount(),
                    ))
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?,
            )
        };

        Ok(Self {
            currency,
            investable_float_and_equity,
            normalized_underwriting_profit,
            normalized_investment_income,
            normalized_pre_tax_earnings,
            float_to_tangible_equity,
            premiums_to_tangible_equity,
            normalized_cost_of_float,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn investable_float_and_equity(&self) -> NonNegativeMoney {
        self.investable_float_and_equity
    }

    #[must_use]
    pub const fn normalized_underwriting_profit(&self) -> Money {
        self.normalized_underwriting_profit
    }

    #[must_use]
    pub const fn normalized_investment_income(&self) -> Money {
        self.normalized_investment_income
    }

    #[must_use]
    pub const fn normalized_pre_tax_earnings(&self) -> Money {
        self.normalized_pre_tax_earnings
    }

    #[must_use]
    pub const fn float_to_tangible_equity(&self) -> Option<Decimal> {
        self.float_to_tangible_equity
    }

    #[must_use]
    pub const fn premiums_to_tangible_equity(&self) -> Option<Decimal> {
        self.premiums_to_tangible_equity
    }

    #[must_use]
    pub const fn normalized_cost_of_float(&self) -> Option<Decimal> {
        self.normalized_cost_of_float
    }
}

/// Why an [`InsurerTwoBucketSpec`] or [`InsurerNormalizedEarningPower`] was
/// rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidInsurerNormalizedEarningPower {
    #[error("normalized combined ratio must be strictly positive")]
    NonPositiveCombinedRatio,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}
